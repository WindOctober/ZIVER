//! Defines the resolved program and symbolic expression IR.

pub mod expr;
pub mod program;
pub(crate) mod reduce;
pub mod resolve;
pub(crate) mod rewrite;
pub use expr::*;
pub use program::*;
pub use resolve::resolve;
