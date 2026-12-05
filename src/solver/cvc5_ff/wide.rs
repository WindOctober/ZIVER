//! Base-2 words. Kernels compute low `w` bits; callers prove that the shifted
//! result fits in `w` bits (or, for division, that equality there is injective).
use super::*;

impl Encoder<'_> {
    pub(super) fn bounded(&mut self, lo: BigInt, hi: &BigInt) -> Word {
        let span = hi - &lo;
        let bits: Bits = (0..span.bits())
            .map(|_| {
                let flag = format!("b{}", self.declarations.len());
                self.declarations
                    .push(format!("(declare-const {flag} Bool)\n"));
                self.define("F", format!("(ite {flag} {} {})", self.one, self.zero))
            })
            .collect();
        self.assert(self.bits_lt_constant(&bits, &(span + 1)));
        Word { offset: lo, bits }
    }

    pub(super) fn word_residue(&mut self, word: &Word) -> String {
        if word.bits.is_empty() {
            return self.literal(&word.offset);
        }
        let sum = self.bit_sum(&word.bits);
        let body = if word.offset.is_zero() {
            sum
        } else {
            format!("(ff.add {} {sum})", self.literal(&word.offset))
        };
        self.define("F", body)
    }

    pub(super) fn constant_bits(&self, n: &BigInt, w: usize) -> Bits {
        (0..w)
            .map(|i| {
                if n.bit(i as u64) {
                    self.one.clone()
                } else {
                    self.zero.clone()
                }
            })
            .collect()
    }

    pub(super) fn equal_bits(&self, a: &[String], b: &[String]) -> String {
        let comparisons = (0..a.len().max(b.len()))
            .filter_map(|i| {
                let x = a.get(i).unwrap_or(&self.zero);
                let y = b.get(i).unwrap_or(&self.zero);
                (x != y).then(|| format!("(= {x} {y})"))
            })
            .collect::<Vec<_>>();
        nary("and", &comparisons, "true")
    }

    fn add_low(&mut self, mut a: Bits, mut b: Bits, w: usize) -> Bits {
        a.resize(w, self.zero.clone());
        b.resize(w, self.zero.clone());
        let mut carry = self.zero.clone();
        let mut result = Vec::with_capacity(w);
        for (x, y) in a.into_iter().zip(b) {
            if x == y {
                result.push(carry);
                carry = x;
            } else if carry == self.zero && (x == self.zero || y == self.zero) {
                result.push(if x == self.zero { y } else { x });
            } else {
                let parity = self.define("Bool", format!("(distinct {x} {y})"));
                result.push(self.define(
                    "F",
                    format!(
                        "(ite (= {parity} (= {carry} {})) {} {})",
                        self.zero, self.one, self.zero
                    ),
                ));
                carry = self.define("F", format!("(ite {parity} {carry} {x})"));
            }
        }
        result
    }

    fn shifted_low(&mut self, bits: Bits, shift: &BigInt, w: usize) -> Bits {
        self.add_low(bits, self.constant_bits(shift, w), w)
    }

    fn low_bits(&mut self, t: &Term, shift: &BigInt, w: usize) -> Result<Bits, String> {
        let (lo, _) = self.interval(t)?;
        let bits = self.bits(t, &(-&lo))?;
        Ok(self.shifted_low(bits, &(lo + shift), w))
    }

    fn invert(&mut self, bits: Bits) -> Bits {
        bits.into_iter()
            .map(|b| {
                if b == self.one {
                    self.zero.clone()
                } else if b == self.zero {
                    self.one.clone()
                } else {
                    self.define(
                        "F",
                        format!("(ite (= {b} {}) {} {})", self.zero, self.one, self.zero),
                    )
                }
            })
            .collect()
    }

    fn mul_low(&mut self, a: &[String], b: &[String], w: usize) -> Bits {
        for (literal, other) in [(a, b), (b, a)] {
            if literal.iter().all(|s| s == &self.zero || s == &self.one) {
                let mut total = Vec::new();
                for (i, s) in literal.iter().take(w).enumerate() {
                    if s != &self.one {
                        continue;
                    }
                    let mut row = vec![self.zero.clone(); i];
                    row.extend_from_slice(other);
                    total = self.add_low(total, row, w);
                }
                total.resize(w, self.zero.clone());
                return total;
            }
        }
        // For machine-word products prefer a functional bit circuit; for wider
        // products pack radix-B columns whenever n*B*(B-1) < p (since incoming
        // carry <= n*(B-1), each schoolbook column is strictly below p).
        let mut k = if w <= 64 {
            0
        } else {
            ((self.modulus.bits() - 1) as usize / 2).min(w)
        };
        while k > 0 {
            let base = BigInt::one() << k;
            if w.div_ceil(k) * &base * (&base - 1) < *self.modulus {
                break;
            }
            k -= 1;
        }
        if k == 0 {
            let mut acc = Vec::new();
            for (i, y) in b.iter().take(w).enumerate() {
                if y == &self.zero {
                    continue;
                }
                let mut row = vec![self.zero.clone(); i];
                row.extend(a.iter().take(w - i).map(|x| {
                    if x == &self.zero {
                        self.zero.clone()
                    } else if x == &self.one {
                        y.clone()
                    } else if y == &self.one {
                        x.clone()
                    } else {
                        self.define(
                            "F",
                            format!("(ite (= {x} {}) {} {y})", self.zero, self.zero),
                        )
                    }
                }));
                acc = self.add_low(acc, row, w);
            }
            acc.resize(w, self.zero.clone());
            return acc;
        }
        let digits = |bits: &[String]| {
            bits.chunks(k)
                .map(|c| {
                    let max = c
                        .iter()
                        .enumerate()
                        .filter(|(_, s)| *s != &self.zero)
                        .fold(BigInt::zero(), |n, (i, _)| n + (BigInt::one() << i));
                    (self.bit_sum(c), max)
                })
                .collect::<Vec<_>>()
        };
        let (a, b) = (digits(a), digits(b));
        let mut carry = Vec::new();
        let mut carry_bound = BigInt::zero();
        let mut bits = Vec::new();
        for j in 0..w.div_ceil(k) {
            let mut col = Vec::new();
            let mut bound = carry_bound;
            for ((x, xmax), (y, ymax)) in a[..=j].iter().zip(b[..=j].iter().rev()) {
                if !xmax.is_zero() && !ymax.is_zero() {
                    col.push(format!("(ff.mul {x} {y})"));
                    bound += xmax * ymax;
                }
            }
            let mut digit = if col.is_empty() {
                carry
            } else {
                if !carry.is_empty() {
                    col.push(self.bit_sum(&carry));
                }
                self.decompose(&nary("ff.add", &col, &self.zero), &bound)
            };
            carry = digit.split_off(k.min(digit.len()));
            carry_bound = bound >> k;
            digit.resize(k, self.zero.clone());
            bits.extend(digit);
        }
        bits.truncate(w);
        bits
    }

    pub(super) fn pow_bits(&mut self, e: &Term, w: usize) -> Result<Bits, String> {
        let (lo, hi) = self.interval(e)?;
        let lo = lo.to_usize().ok_or("negative exponent")?;
        let hi = hi
            .to_usize()
            .filter(|i| *i <= 4096)
            .ok_or("exponent too large")?;
        let exp = self.bits(e, &BigInt::zero())?;
        Ok((0..w)
            .map(|i| {
                if (lo..=hi).contains(&i) {
                    let test = self.equal_bits(&exp, &self.constant_bits(&i.into(), exp.len()));
                    self.define("F", format!("(ite {test} {} {})", self.one, self.zero))
                } else {
                    self.zero.clone()
                }
            })
            .collect())
    }

    pub(super) fn wide_bits(&mut self, t: &Term, shift: &BigInt, w: usize) -> Result<Bits, String> {
        use SymExpr::*;
        let (lo, hi) = self.interval(t)?;
        if shift != &(-&lo) {
            return self.low_bits(t, shift, w);
        }
        let z = BigInt::zero();
        Ok(match &**t {
            Var(name, _) => {
                self.variable(t)?;
                let Value::Word(word) = &self.vars[name].value else {
                    unreachable!()
                };
                word.bits.clone()
            }
            Const(_) => unreachable!("singletons handled by bits"),
            Add(xs) | Mul(xs) => {
                let product = matches!(&**t, Mul(_));
                let mut acc = self.constant_bits(&BigInt::from(u8::from(product)), w);
                for x in xs {
                    let b = self.low_bits(x, &z, w)?;
                    acc = if product {
                        self.mul_low(&acc, &b, w)
                    } else {
                        self.add_low(acc, b, w)
                    };
                }
                self.shifted_low(acc, shift, w)
            }
            Neg(x) | Sub(_, x) => {
                let x = self.low_bits(x, &z, w)?;
                let flipped = self.invert(x);
                let mut result = self.shifted_low(flipped, &(shift + 1), w);
                if let Sub(y, _) = &**t {
                    let y = self.low_bits(y, &z, w)?;
                    result = self.add_low(result, y, w);
                }
                result
            }
            Ite(c, a, b) => {
                let c = self.encode_formula(c)?;
                let a = self.low_bits(a, shift, w)?;
                let b = self.low_bits(b, shift, w)?;
                a.iter()
                    .zip(b)
                    .map(|(a, b)| {
                        if a == &b {
                            b
                        } else {
                            self.define("F", format!("(ite {c} {a} {b})"))
                        }
                    })
                    .collect()
            }
            Bitwise(op, a, b) => {
                let bits = self.bitwise_bits(*op, a, b)?;
                self.shifted_low(bits, shift, w)
            }
            Pow2(e) => {
                let bits = self.pow_bits(e, hi.bits() as usize)?;
                self.shifted_low(bits, shift, w)
            }
            Div(a, d) | Mod(a, d) => {
                let (q, r) = self.wide_divide(a, d)?;
                let word = if matches!(&**t, Div(..)) { q } else { r };
                self.shifted_low(word.bits, &(word.offset + shift), w)
            }
        })
    }

    pub(super) fn wide_divide(&mut self, a: &Term, d: &Term) -> Result<(Word, Word), String> {
        let key = (Rc::as_ptr(a), Rc::as_ptr(d));
        if let Some(pair) = self.wide_divisions.get(&key) {
            return Ok(pair.clone());
        }
        let (al, ah) = self.interval(a)?;
        let (dl, dh) = self.interval(d)?;
        if dl <= BigInt::zero()
            && dh >= BigInt::zero()
            && !crate::symexec::range::nonzero_selector(d)
        {
            return Err("divisor interval includes zero".into());
        }
        let fixed = (dl == dh).then(|| euclidean(&al, &dl).unwrap());
        let pair = if let Some((q, r)) = &fixed
            && euclidean(&ah, &dl).unwrap().0 == *q
        {
            // Throughout a single quotient bucket the remainder is affine.
            (
                Word {
                    offset: q.clone(),
                    bits: vec![],
                },
                Word {
                    offset: r.clone(),
                    bits: self.bits(a, &(-&al))?,
                },
            )
        } else if dl == dh && is_power_of_two(&dl) {
            // Align the bias to the divisor, so the low bits are already
            // the Euclidean remainder even for a negative dividend.
            let q = euclidean(&al, &dl).unwrap().0;
            let mut low = self.bits(a, &(-&q * &dl))?;
            let high = low.split_off(low.len().min(dl.bits() as usize - 1));
            (
                Word {
                    offset: q,
                    bits: high,
                },
                Word {
                    offset: BigInt::zero(),
                    bits: low,
                },
            )
        } else {
            let (ql, qh) = self.interval(&div(a.clone(), d.clone()))?;
            let (_, rh) = self.interval(&modulo(a.clone(), d.clone()))?;
            let q = self.bounded(ql.clone(), &qh);
            let r = self.bounded(BigInt::zero(), &rh);
            // d*q+r-a is zero iff its low w bits are zero: its absolute
            // value is strictly less than 2^w throughout the witness boxes.
            let max = al.abs().max(ah.abs()) + dl.abs().max(dh.abs()) * ql.abs().max(qh.abs()) + rh;
            if max < *self.modulus {
                let a = self.encode_residue(a)?;
                let d = self.encode_residue(d)?;
                let q = self.word_residue(&q);
                let r = self.word_residue(&r);
                self.assert(format!("(= {a} (ff.add (ff.mul {d} {q}) {r}))"));
            } else {
                let w = max.bits() as usize;
                let qb = self.shifted_low(q.bits.clone(), &ql, w);
                let db = self.low_bits(d, &BigInt::zero(), w)?;
                let prod = self.mul_low(&db, &qb, w);
                let sum = self.add_low(prod, r.bits.clone(), w);
                let ab = self.low_bits(a, &BigInt::zero(), w)?;
                self.assert(self.equal_bits(&sum, &ab));
            }
            if dl != dh {
                let db = if dl.is_positive() {
                    self.bits(d, &BigInt::zero())?
                } else if dh.is_negative() {
                    self.bits(&neg(d.clone()), &BigInt::zero())?
                } else {
                    let abs = ite(lt(d.clone(), int(0)), neg(d.clone()), d.clone());
                    self.low_bits(
                        &abs,
                        &BigInt::zero(),
                        dl.abs().max(dh.abs()).bits() as usize,
                    )?
                };
                self.assert(self.compare_bits(&r.bits, &db, false));
            }
            (q, r)
        };
        self.wide_divisions.insert(key, pair.clone());
        Ok(pair)
    }
}
