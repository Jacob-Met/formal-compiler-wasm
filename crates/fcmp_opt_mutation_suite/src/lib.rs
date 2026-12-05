//! Deliberate semantic mutations of the actual metered SSA executable.
//! Counterexamples are replayed against the independent bytecode VM; source
//! fuel barriers and native checked memory remain in force.
#![forbid(unsafe_code)]
pub mod audit;
pub mod catalog;
pub mod symbolic;
pub use audit::{audit, AuditReport, Observation, Witness};
pub use catalog::{catalog, Kind, Mutant};
