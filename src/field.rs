//! Defines field moduli and validates custom field declarations.

use num_bigint::BigInt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldSpec {
    BabyBear,
    KoalaBear,
    M31,
    Goldilocks,
    BN254,
    Custom(BigInt),
}

impl FieldSpec {
    pub fn modulus(&self) -> BigInt {
        match self {
            Self::BabyBear => 2013265921u32.into(),
            Self::KoalaBear => 2130706433u32.into(),
            Self::M31 => 2147483647u32.into(),
            Self::Goldilocks => 18446744069414584321u64.into(),
            Self::BN254 => BigInt::parse_bytes(
                b"21888242871839275222246405745257275088548364400416034343698204186575808495617",
                10,
            )
            .expect("valid BN254 modulus"),
            Self::Custom(p) => p.clone(),
        }
    }

    pub fn name(&self) -> String {
        match self {
            Self::Custom(p) => format!("Custom({p})"),
            field => format!("{field:?}"),
        }
    }

    pub(crate) fn is_proven_prime(&self) -> bool {
        match self {
            // Sorenson–Webster's least strong pseudoprime to the first 13 prime bases (arXiv:1509.00864).
            Self::Custom(modulus) => {
                modulus < &BigInt::from(3_317_044_064_679_887_385_961_981u128)
                    && passes_prime_checks(modulus)
            }
            _ => true,
        }
    }
}

/// Rejects composite custom moduli via small-prime trial division and Miller-Rabin.
pub(crate) fn passes_prime_checks(p: &BigInt) -> bool {
    use num_traits::{One, Zero};
    if *p <= BigInt::one() {
        return false;
    }
    let bases = [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    for b in bases {
        if *p == b.into() {
            return true;
        }
        if (p % b).is_zero() {
            return false;
        }
    }
    let pm1 = p - BigInt::one();
    let s = pm1.trailing_zeros().expect("positive modulus minus one");
    let d = &pm1 >> s;
    bases.into_iter().all(|base| {
        let mut x = BigInt::from(base).modpow(&d, p);
        if x.is_one() || x == pm1 {
            return true;
        }
        for _ in 1..s {
            x = (&x * &x) % p;
            if x == pm1 {
                return true;
            }
            if x.is_one() {
                return false;
            }
        }
        false
    })
}
