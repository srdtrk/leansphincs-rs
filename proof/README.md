# Checking Rust against leanSPHINCS

[Equivalence.lean](Equivalence.lean) imports both [Generated.lean](Generated.lean), produced by
Aeneas from this crate with default features disabled, and Ethereum's
[Scheme.Spec](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean).
The Lake manifest pins the upstream revision used by the crate.

| Theorem | What Lean checks |
| --- | --- |
| `parameters` | `N`, layer heights, `K`, `A`, `V`, `W`, `T`, message length and every byte of the context frame agree. |
| `lengths` | The Rust public key and signature size expressions succeed and equal `2 * Spec.N` and `Spec.SIG`. |
| `position` | For every public parameter, machine-word index and valid layer, Rust preserves the parameter and layer and returns the tree and leaf from `Spec.position`. |
| `adrs` | For every input, including values that truncate, the 22 output bytes equal `Spec.adrs`. |

The Aeneas notation `f x ⦃ y => P y ⦄` requires successful termination with a result satisfying
`P`. We compare unsigned values as natural numbers and bytes as lists of Lean `UInt8`. The build
checks the four theorems for dependencies on axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. The connection to Rust relies on rustc, Charon, Aeneas and its standard library
models. The proofs do not cover compiled machine code or timing behavior.

## Reproduce

With Git and Elan installed, check the committed translation from the repository root.
The first build fetches dependencies. Getting the Mathlib cache saves substantial build time.

```sh
(cd proof && lake exe cache get && lake build)
```

To also check that the translation matches the Rust source, unpack the
[Aeneas nightly release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.12-b89ab1e)
for your platform and put the directory containing both `aeneas` and `charon` on `PATH`.
Keep the archive's directory structure intact. Charon uses rustup to provision its matching
Rust nightly on first use. From the repository root run

```sh
make proof
```

After changing Rust, run `./proof/extract.sh`, review the diff in `proof/Generated.lean`, update
the proofs as needed and rerun `make proof`. Source line numbers are part of the generated file.
The Rust helpers use fixed offsets and explicit slice copies because this Aeneas release leaves
iterator `sum` and `zip` calls unmodeled.

## What remains

The end-to-end verifier claim would compare the Rust acceptance result for every fixed-size
key, message and signature with `Spec.verify` evaluated using Keccak-f[1600], as in
[the upstream tests](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Tests/Spec.lean).
That includes rejection of invalid signatures and absence of panics.

A full verifier extraction currently hits early returns inside the `root_from_sig` loop and
iterator translation errors. The next steps are to isolate one layer, prove the digest, FORS,
WOTS+C and Merkle computations, and connect the Rust sponge and permutation to upstream Keccak.
Signing and key generation require additional work on the searches, SHAKE256, batched hashing
and parallel execution. These proofs alone do not transfer the upstream security theorem.
