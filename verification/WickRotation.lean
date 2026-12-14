import Solution
import WickRotationEquivalence

/-!
# Reconstruction at the three QFT comparator types

Each proof transports a theorem of `OSReconstructionAudit` along the corresponding
equivalence. The comparator declarations occur only under `type_of%`.
-/

namespace QFTInfra.WickRotationEquivalence

variable {d : ℕ} [NeZero d]

theorem from_schwinger_to_wightman_existence :
    type_of% (@WickRotationReconstruction.from_schwinger_to_wightman_existence d _) :=
  schwartz_iff.mpr OSReconstructionAudit.e_to_r

theorem from_schwinger_to_wightman_uniqueness_and_growth :
    type_of% (@WickRotationReconstruction.from_schwinger_to_wightman_uniqueness_and_growth d _) :=
  uniqueness_and_growth_iff.mpr OSReconstructionAudit.e_to_r_osii

theorem from_wightman_to_schwinger_by_analytic_continuation :
    type_of% (@WickRotationReconstruction.from_wightman_to_schwinger_by_analytic_continuation d _) :=
  reverse_iff.mpr OSReconstructionAudit.r_to_e

end QFTInfra.WickRotationEquivalence
