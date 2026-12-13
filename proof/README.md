# Checking Rust against leanSPHINCS

[Equivalence.lean](Equivalence.lean) imports both [Generated.lean](Generated.lean), produced by
Aeneas from this crate with default features disabled, and Ethereum's
[Scheme.Spec](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean).
The Lake manifest pins the upstream revision used by the crate.

## Verifier theorem

For every 36-byte public key, 36-byte message and 5,646-byte signature,
`Equivalence.verifier` checks the composition of `VerifyingKey::from_bytes` and
`VerifyingKey::verify`. If upstream `Spec.verify` returns true the Rust result must be
`Ok(())`. Otherwise it must be `Err(InvalidSignature)`. No validity premise is imposed
on any of the bytes. The Rust API uses fixed-size arrays, so inputs of other lengths
are outside this statement.

The Aeneas notation `f x ⦃ y => P y ⦄` requires termination without a modeled panic and a
result satisfying `P`. The [bridge](Equivalence/Bridge.lean) converts Rust bytes to lists
of Lean `UInt8` and runs the upstream oracle program with the concrete Keccak-f[1600]
interpretation used by [upstream tests](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Tests/Spec.lean).
Verification uses only forward permutation queries.

| Proof | What Lean checks |
| --- | --- |
| [Verifier](Equivalence/Verifier.lean) | Public key decoding, signature slicing, all three layers, early rejection and final root comparison. |
| [Digest](Equivalence/Digest.lean) and [digits](Equivalence/Digits.lean) | Framing, FORS indices, tree and leaf indices, WOTS+C nibbles and the sum check. |
| [FORS](Equivalence/Fors.lean), [WOTS+C](Equivalence/Wots.lean) and [layer](Equivalence/Layer.lean) | Tree openings, hash chains, address construction and Merkle authentication paths. |
| [Sponge](Equivalence/Sponge.lean) and [permutation](Equivalence/Permutation.lean) | Absorption across slices, padding, little-endian lanes, all 24 Keccak-f rounds and digest truncation. |

`Equivalence.keccak256` discharges the hash premise used in intermediate lemmas.
The final verifier theorem has no hash or permutation hypotheses. The build inspects its
transitive axiom dependencies and allows only `propext`, `Classical.choice` and `Quot.sound`.

The connection to Rust relies on rustc, Charon, Aeneas and its standard library models.
The theorem applies to the extracted verifier with default features disabled. It does not
cover signing, key generation, other feature configurations, compiled machine code, timing,
or side channels. Functional equivalence alone does not transfer the upstream security theorem.

## Continuous integration

The [CI workflow](../.github/workflows/ci.yml) runs two checks on every push and pull request.

1. **Aeneas verifier model** regenerates the verifier from Rust and compares it byte for
   byte with `proof/Generated.lean`. A mismatch fails the job and prints the diff.
2. **Lean verifier equivalence** runs after the model matches. It rebuilds the model
   and proofs, including the axiom check. Only Lake dependencies are cached, keyed by
   the Lean toolchain, package configuration and manifest.

Updating the generated file can fix a stale model. A change in verifier behavior
must also satisfy the theorem. Changes outside the extracted code may leave the
model unchanged.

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
The extraction starts at the verifier module and omits the unrelated derived Rust
`Hash` trait implementation for `VerifyingKey`. The verifier uses explicit loops, slice
copies and option matching to keep iterator adapters and the `Try` trait out of the
translation. The three layers are explicit so that each may reject early.
