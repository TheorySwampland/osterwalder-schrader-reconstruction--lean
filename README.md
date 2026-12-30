# Osterwalder–Schrader reconstruction

[Solution.lean](Solution.lean) proves existence, uniqueness with the OS II growth bound, and reverse Wick rotation with the specified Schwinger constructor. The [production theorems](OSReconstruction/Wightman/Reconstruction/Main.lean) connect directly to the QFT definitions through [Euclidean](OSReconstruction/Adapter/Euclidean.lean), [Wightman](OSReconstruction/Adapter/Wightman.lean) and [continuation](OSReconstruction/Adapter/Continuation.lean) lemmas.

## Build

Use elan with Lean `v4.37.0-rc1`. The [manifest](lake-manifest.json) pins Mathlib, GaussianField and the QFT comparator. If you have no shared Mathlib cache, run `lake exe cache get` first. The QFT comparator is a private repository, so a fresh clone builds only with access to it. The same sources are built from public dependencies in [three-dimensional-ising-model-lean](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/main/vendor/os-reconstruction).

```sh
lake build
```

The [separate continuity proof](OSReconstruction/Vendor/SeparatelyContMultilinear.lean) is vendored from [GaussianField](https://github.com/mrdouglasny/gaussian-field/blob/e28a381288f0c6cdd275f9fd84cfb1b20feea957/GeneralResults/SeparatelyContMultilinear.lean) with two `MultilinearMap` calls adapted to Lean 4.37.

## Verification

[Challenge.lean](Challenge.lean) is the unchanged [QFT challenge at 4bc5a05d](https://github.com/ACACIA0047/constructive-qft--comparator/blob/4bc5a05d6120160a4e9ecd4424a2bf5c6df6bc07/QFTInfra/WickRotationReconstruction/Challenge.lean). Only the challenge contains placeholders. The default build compiles the production library and Solution independently of Challenge.

After `lake build`, Lean itself checks the three theorems. The first command prints their types from Challenge and from Solution, and `diff` shows no difference. The second lists the axioms of each proof: `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build Challenge
types() {
  printf 'import %s\nopen QFTInfra.WickRotationReconstruction\n' "$1"
  printf '#check @%s\n' from_schwinger_to_wightman_uniqueness_and_growth from_schwinger_to_wightman_existence from_wightman_to_schwinger_by_analytic_continuation
}
diff <(types Challenge | lake env lean --stdin) <(types Solution | lake env lean --stdin)
{
  printf 'import Solution\nopen QFTInfra.WickRotationReconstruction\n'
  printf '#print axioms %s\n' from_schwinger_to_wightman_uniqueness_and_growth from_schwinger_to_wightman_existence from_wightman_to_schwinger_by_analytic_continuation
} | lake env lean --stdin
```

Based on [xiyin137/OSreconstruction at cf0904e3](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697). See [LICENSE](LICENSE) and the source notices for attribution.
