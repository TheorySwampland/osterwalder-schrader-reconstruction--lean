# Osterwalder–Schrader reconstruction

[Main.lean](OSReconstruction/Wightman/Reconstruction/Main.lean) proves three reconstruction theorems for a Hermitian scalar field in positive spatial dimension. [WickRotation.lean](verification/WickRotation.lean) gives proofs at the three statement types in the QFT comparator.

## Build

Run from the repository root with elan. The project pins Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and GaussianField `e28a381288f0c6cdd275f9fd84cfb1b20feea957`.

```sh
bash prepare.sh
lake build
```

[prepare.sh](prepare.sh) applies [GaussianField.patch](GaussianField.patch) to the local dependency under `.lake/packages`. Run it again after replacing that checkout. Lake may report local changes there. The patch supplies the identity ring homomorphism to two multilinear maps.

A matching shared Mathlib cache can be selected with `.lake/package-overrides.json`. For a fresh checkout without that cache, run `lake exe cache get` after preparation and before building.

## QFT comparator

Place `constructive-qft-comparator` beside this checkout. The reference revision for the statements is `f7e296b784750dc144cdd0a16651ebf77c945851`. Lake reads the sibling sources and builds the required modules in this project's `.lake`.

```sh
lake build WickRotation
```

The default build covers the production library and [Solution.lean](verification/Solution.lean). The additional target uses [WickRotationEquivalence.lean](verification/WickRotationEquivalence.lean) to transport those proofs to the comparator's types. Run `lake build +WickRotationEquivalence` to check the equivalences alone.

| Result | Proof in `OSReconstructionAudit` | Equivalence in `QFTInfra.WickRotationEquivalence` |
| --- | --- | --- |
| Existence from arity-linear Schwartz growth | `e_to_r` | `schwartz_iff` |
| Uniform output growth and uniqueness from the original OS II bound | `e_to_r_osii` | `uniqueness_and_growth_iff` |
| E0–E4 and Wick pairing for the specified reverse constructor | `r_to_e` | `reverse_iff` |

[Definitions.lean](verification/Definitions.lean) states the independent propositions using only Mathlib. The [Wightman](verification/WightmanBridge.lean), [OS](verification/OSBridge.lean) and [reverse](verification/ReverseBridge.lean) bridges connect them to the production records and constructor. The external Challenge contains placeholders and emits warnings when compiled. Only its statement types enter the comparison through `type_of%`. The reverse result makes no cross-order growth claim.

## Source

This local migration preserves the history of [xiyin137/OSreconstruction at cf0904e3](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697). The Lean project now lives at the repository root. See [LICENSE](LICENSE) and the copyright notices in the source files for attribution.
