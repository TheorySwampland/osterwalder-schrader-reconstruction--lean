# Osterwalder–Schrader reconstruction

[Solution.lean](Solution.lean) proves existence, uniqueness with the OS II growth bound, and reverse Wick rotation with the specified Schwinger constructor. The [production theorems](OSReconstruction/Wightman/Reconstruction/Main.lean) connect directly to the QFT definitions through [Euclidean](OSReconstruction/WickRotation/Euclidean.lean), [Wightman](OSReconstruction/WickRotation/Wightman.lean) and [continuation](OSReconstruction/WickRotation/Continuation.lean) lemmas.

## Build

Use elan with Lean `v4.37.0-rc1`. The [manifest](lake-manifest.json) pins Mathlib, GaussianField and the QFT comparator.

```sh
bash prepare.sh
lake build
```

Run [prepare.sh](prepare.sh) once per checkout of GaussianField. It applies a [two-line API patch](GaussianField.patch) to that local dependency. Lake reports the resulting local changes. Without a shared Mathlib cache, run `lake exe cache get` before building.

## Comparator

[Challenge.lean](Challenge.lean) is the unchanged [QFT challenge at 4bc5a05d](https://github.com/ACACIA0047/constructive-qft-comparator/blob/4bc5a05d6120160a4e9ecd4424a2bf5c6df6bc07/QFTInfra/WickRotationReconstruction/Challenge.lean). Only the challenge contains placeholders. The default build compiles the production library and Solution independently of Challenge.

On Linux with Bubblewrap, `lake comparator` checks all three theorem names in [comparator.json](comparator.json). On macOS, `lake comparator --inadvisably-no-sandbox` is a development check for trusted local sources only.

Based on [xiyin137/OSreconstruction at cf0904e3](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697). See [LICENSE](LICENSE) and the source notices for attribution.
