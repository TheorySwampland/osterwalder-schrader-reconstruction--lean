module

public import QFTInfra.WickRotationReconstruction.Definition
public import QFTInfra.OsterwalderSchraderAxiom.LinearGrowth
public import QFTInfra.WightmanAxiom.LinearGrowth

/-!
# Wick rotation for a Hermitian scalar

[Three independent statements](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L475-L495)
in d spatial dimensions and one time dimension.
-/

@[expose] public section
namespace QFTInfra.WickRotationReconstruction

open QFTInfra.Foundation (NPointFamily)
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- E′ → R′ (OS II). The original coordinate estimate yields a Wick partner
with a uniform growth bound. Every partner of these same Schwinger data has
the same n-point functionals, even without assuming the axioms on the rival. -/
theorem from_schwinger_to_wightman_uniqueness_and_growth
    {d : ℕ} [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz)
    (growth : OriginalGrowth E.S) :
    ∃ R : WightmanFamily d,
      IsWickPair E.S R.W ∧ WightmanAxiom.LinearGrowth R.W ∧
      ∀ V : NPointFamily d, IsWickPair E.S V → V = R.W := by
  sorry

/-- E′ → R. The arity-linear Schwartz estimate yields a Wick partner. -/
theorem from_schwinger_to_wightman_existence
    {d : ℕ} [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz)
    (growth : ArityLinearGrowth E.S) :
    ∃ R : WightmanFamily d, IsWickPair E.S R.W := by
  sorry

/-- R → E. The specified continuation gives E0–E4 and the Wick pairing.
No cross-order estimate is assumed on R or asserted for E. -/
theorem from_wightman_to_schwinger_by_analytic_continuation
    {d : ℕ} [NeZero d] (R : WightmanFamily d) :
    ∃ E : OS d E2.InteriorPositiveTime E4.Schwartz,
      E.S = constructSchwinger R ∧ IsWickPair E.S R.W := by
  sorry

end QFTInfra.WickRotationReconstruction
