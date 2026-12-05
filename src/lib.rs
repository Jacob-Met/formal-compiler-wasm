//! Root workspace unification facade for `formal-compiler-wasm`.

pub use fcmp_abi;

pub fn workspace_abi_digest() -> u64 {
    fcmp_abi::fnv1a64(b"formal-compiler-wasm:v0.1.0")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_reexport_smoke() {
        assert_ne!(workspace_abi_digest(), 0);
    }
}
