import Definitions
import QFTInfra.WickRotationReconstruction.Challenge

/-!
# Wick rotation and the QFT comparator

The three equivalences use `type_of%` on the QFT comparator statements
at f7e296b and the OSreconstruction propositions in `comparator/Definitions.lean`
at cf0904e34a7c146a9f312f601e3707dca4a87697. The final axiom reports show
that no challenge placeholder enters these proofs.

From `os-reconstruction/` with the two local repositories side by side,
use the QFT comparator's Mathlib environment for both sides.

```sh
os="$PWD"
out="$os/.lake/qft-equivalence"
mkdir -p "$out"
cd ../../constructive-qft-comparator
lake build QFTInfra.WickRotationReconstruction.Challenge
lake env lean -R "$os/verification/comparator" -o "$out/Definitions.olean" "$os/verification/comparator/Definitions.lean"
LEAN_PATH="$out:$(lake env printenv LEAN_PATH)" lean "$os/verification/WickRotationEquivalence.lean"
```
-/

noncomputable section
open Matrix OSReconstructionAudit
open QFTInfra.Foundation (growthSeminorm ComplexConfig)
open QFTInfra.Foundation.Minkowski (square)
open QFTInfra.OsterwalderSchraderAxiom (OriginalGrowth)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (IsWickPair)
namespace QFTInfra.WickRotationEquivalence
variable {d n : ℕ}

/-! ## Interior-support positivity and Schwartz clustering -/

abbrev Euclidean (d : ℕ) [NeZero d] :=
  OsterwalderSchraderAxiom.OS d
    OsterwalderSchraderAxiom.E2.InteriorPositiveTime OsterwalderSchraderAxiom.E4.Schwartz

private theorem flat_eq (f : Test d n) :
    ZeroTest.ofClassical f = OsterwalderSchraderAxiom.flatOrZero f := by
  classical
  by_cases h : vanishesOnDiagonal f
  · have h' : OsterwalderSchraderAxiom.VanishesOnDiagonal f := h
    simp [ZeroTest.ofClassical, OsterwalderSchraderAxiom.flatOrZero, h, h']
    rfl
  · have h' : ¬OsterwalderSchraderAxiom.VanishesOnDiagonal f := h
    simp [ZeroTest.ofClassical, OsterwalderSchraderAxiom.flatOrZero, h, h']
    rfl

def toEuclidean [NeZero d] (A : OS d) : Euclidean d where
  S := A.S
  E0_tempered := A.E0_tempered
  E0_linear := A.E0_linear
  E0_reality := A.E0_reality
  E1_translation_invariant := A.E1_translation_invariant
  E1_rotation_invariant := A.E1_rotation_invariant
  E2_reflection_positive := by
    intro F h H hH
    have e := A.E2_reflection_positive ⟨F.funcs, F.bound, F.bound_spec⟩ h H hH
    simp only [osInnerProduct, flat_eq] at e
    exact e
  E3_symmetric := A.E3_symmetric
  E4_cluster := A.E4_cluster

def ofEuclidean [NeZero d] (E : Euclidean d) : OS d where
  S := E.S
  E0_tempered := E.E0_tempered
  E0_linear := E.E0_linear
  E0_reality := E.E0_reality
  E1_translation_invariant := E.E1_translation_invariant
  E1_rotation_invariant := E.E1_rotation_invariant
  E2_reflection_positive := by
    intro F h H hH
    have e := E.E2_reflection_positive ⟨F.funcs, F.bound, F.bound_spec⟩ h H hH
    simp only [osInnerProduct, flat_eq]
    exact e
  E3_symmetric := E.E3_symmetric
  E4_cluster := E.E4_cluster

/-! ## Metric and tubes -/

theorem square_eq (x : Point d) : square x = quadratic d x := by
  simp [square, Foundation.Minkowski.metric, quadratic, metricSign, mulVec, dotProduct,
    diagonal_apply, mul_comm]

theorem cone_eq : Foundation.Minkowski.closedFutureCone d = momentumCone d := by
  ext x
  simp only [Foundation.Minkowski.closedFutureCone, momentumCone, Set.mem_ofPred_eq, square_eq, and_comm]

theorem direction_eq : @Foundation.Tube.ForwardDirection d n = forwardDirections d n := by
  funext y
  simp only [Foundation.Tube.ForwardDirection, forwardDirections, Foundation.Minkowski.openFutureCone,
    openForwardCone, Set.mem_ofPred_eq, square_eq]
  rfl

theorem tube_eq : Foundation.Tube.forwardTube d n = forwardTube d n := by
  ext z
  simp only [Foundation.Tube.forwardTube, Set.mem_ofPred_eq, direction_eq, forwardDirections, forwardTube]
  apply forall_congr'
  intro k
  split <;> simp [Complex.sub_im]

/-! ## Wightman data -/

private theorem approach_one (x y : Config d n) :
    WightmanAxiom.approach x y 1 = fun k μ => (x k μ : ℂ) + (y k μ : ℂ) * Complex.I := by
  funext k μ
  simp [WightmanAxiom.approach]

theorem analytic_eq (W : Family d) : WightmanAxiom.ForwardAnalyticity W ↔ forwardAnalyticity d W := by
  simp only [WightmanAxiom.ForwardAnalyticity, forwardAnalyticity, WightmanAxiom.HasBoundaryValue,
    approach_one, tube_eq, direction_eq]
  rfl

theorem spectrum_eq (W : Family d) : WightmanAxiom.SpectralSupport W ↔ spectralSupport d W := by
  simp only [WightmanAxiom.SpectralSupport, spectralSupport, cone_eq]
  rfl

theorem locality_eq (W : Family d) : WightmanAxiom.AdjacentLocality W ↔ adjacentLocality d W := by
  simp only [WightmanAxiom.AdjacentLocality, adjacentLocality, Foundation.Minkowski.Spacelike,
    square_eq]
  rfl

def toRelativistic [NeZero d] (R : Wightman d) : WightmanFamily d where
  W := R.W
  axioms := {
    linear := R.linear
    tempered := R.tempered
    normalized := R.normalized
    hermitian := R.hermitian
    invariant := ⟨R.translation_invariant, fun m L h =>
      R.lorentz_covariant m ⟨L, h.1.1, h.1.2, h.2⟩⟩
    positive := fun F => R.positive_definite ⟨F.funcs, F.bound, F.bound_spec⟩
    locality := (locality_eq _).mpr R.locally_commutative
    cluster := R.cluster
    spectral := (spectrum_eq _).mpr R.spectral_support }
  analytic := (analytic_eq _).mpr R.spectrum_condition

def ofRelativistic [NeZero d] (R : WightmanFamily d) : Wightman d where
  W := R.W
  linear := R.axioms.linear
  tempered := R.axioms.tempered
  normalized := R.axioms.normalized
  hermitian := R.axioms.hermitian
  translation_invariant := R.axioms.invariant.1
  lorentz_covariant := fun m L =>
    R.axioms.invariant.2 m L.val ⟨⟨L.property.1, L.property.2.1⟩, L.property.2.2⟩
  positive_definite := fun F => R.axioms.positive ⟨F.funcs, F.bound, F.bound_spec⟩
  locally_commutative := (locality_eq _).mp R.axioms.locality
  cluster := R.axioms.cluster
  spectral_support := (spectrum_eq _).mp R.axioms.spectral
  spectrum_condition := (analytic_eq _).mp R.analytic

theorem pair_iff [NeZero d] (S : SchwingerFamily d) (W : Family d) :
    IsWickPair S W ↔ wickPair S W := by
  simp only [IsWickPair, wickPair, WightmanAxiom.HasBoundaryValue, tube_eq, direction_eq]
  rfl

/-! ## Complex Lorentz transformations and the two choices -/

private theorem entry (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (μ ν : Fin (d + 1)) :
    (Lᵀ * Foundation.Minkowski.metric ℂ d * L) μ ν =
      ∑ α, (metricSign d α : ℂ) * L α μ * L α ν := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro α _
  simp only [Foundation.Minkowski.metric, Matrix.mul_diagonal, Matrix.transpose_apply, metricSign]
  rw [mul_comm (L α μ)]
  split <;> simp

private theorem diagonal_entry (μ ν : Fin (d + 1)) :
    Foundation.Minkowski.metric ℂ d μ ν =
    if μ = ν then (metricSign d μ : ℂ) else 0 := by
  by_cases h : μ = 0 <;> simp [Foundation.Minkowski.metric, diagonal_apply, metricSign, h]

theorem pet_eq : Foundation.Tube.permutedExtendedTube d n = permutedExtendedTube d n := by
  ext z
  simp only [Foundation.Tube.permutedExtendedTube, permutedExtendedTube, Set.mem_iUnion,
    Set.mem_ofPred_eq, tube_eq]
  constructor
  · rintro ⟨π, L, w, ⟨hm, hd⟩, ht, rfl⟩
    refine ⟨π, ⟨L, ?_, hd⟩, w, ht, rfl⟩
    intro μ ν
    rw [← entry, hm, diagonal_entry]
  · rintro ⟨π, L, w, ht, rfl⟩
    refine ⟨π, L.val, w, ⟨?_, L.proper⟩, ht, rfl⟩
    exact Matrix.ext fun μ ν => by rw [entry, L.metric_preserving, diagonal_entry]

private theorem choose_eq {α : Type} {p q : α → Prop} (a : ∃ x, p x) (b : ∃ x, q x)
    (he : ∀ x, p x ↔ q x) : a.choose = b.choose := by
  have hpq : p = q := funext fun x => propext (he x)
  subst q
  rfl

theorem kernel_eq [NeZero d] (R : WightmanFamily d) (n : ℕ) :
    (R.analytic n).choose = ((ofRelativistic R).spectrum_condition n).choose := by
  apply choose_eq
  intro F
  simp only [WightmanAxiom.HasBoundaryValue, approach_one, tube_eq, direction_eq]
  rfl

theorem extension_eq [NeZero d] (R : WightmanFamily d) (n : ℕ) :
    WickRotationReconstruction.IsExtension R n = extensionProperty (ofRelativistic R) n := by
  funext F
  simp only [WickRotationReconstruction.IsExtension, extensionProperty, pet_eq, tube_eq, kernel_eq]

private def pick {α β : Type} [Zero β] (p : α → Prop) (g : α → β) : β :=
  open scoped Classical in
  if h : ∃ x, p x then g h.choose else 0

theorem extended_eq [NeZero d] (R : WightmanFamily d) (n : ℕ) :
    WickRotationReconstruction.extendedKernel R n = extendedKernel (ofRelativistic R) n := by
  exact congrArg (fun p => pick p id) (extension_eq R n)

theorem translated_eq [NeZero d] (R : WightmanFamily d) (z : ComplexConfig d n) :
    WickRotationReconstruction.translatedKernel R z = translatedKernel (ofRelativistic R) z := by
  let eval (U : Set (ComplexConfig d n)) (F : ComplexConfig d n → ℂ) :=
    pick (fun b : Fin (d + 1) → ℂ => (fun i => z i + b) ∈ U) (fun b => F (fun i => z i + b))
  exact congrArg₂ eval pet_eq (extended_eq R n)

theorem constructor_eq [NeZero d] (R : WightmanFamily d) :
    WickRotationReconstruction.constructSchwinger R = constructSchwinger (ofRelativistic R) := by
  funext m f
  simp only [WickRotationReconstruction.constructSchwinger, constructSchwinger, translated_eq]
  rfl

/-- C preserves the full reverse constructor, including both choices. -/
theorem reverse_iff [NeZero d] :
    (type_of% (@WickRotationReconstruction.from_wightman_to_schwinger_by_analytic_continuation d _))
    ↔ RToE d := by
  constructor
  · intro h R
    obtain ⟨E, hc, hw⟩ := h (toRelativistic R)
    exact ⟨ofEuclidean E, hc.trans (constructor_eq _), (pair_iff _ _).mp hw⟩
  · intro h R
    obtain ⟨A, hc, hw⟩ := h (ofRelativistic R)
    exact ⟨toEuclidean A, hc.trans (constructor_eq R).symm, (pair_iff _ _).mpr hw⟩

/-! ## The existence statement with the Schwartz bound -/

/-- B packages the same growth witnesses in a proposition. -/
theorem schwartz_iff [NeZero d] :
    (type_of% (@WickRotationReconstruction.from_schwinger_to_wightman_existence d _))
    ↔ EToR d := by
  constructor
  · intro h A b
    obtain ⟨R, hR⟩ := h (toEuclidean A)
      ⟨b.normalized_zero, b.sobolev_index, b.alpha, b.beta, b.gamma,
       b.alpha_pos, b.beta_pos, b.growth_estimate⟩
    exact ⟨ofRelativistic R, (pair_iff _ _).mp hR⟩
  · rintro h E ⟨hn, s, a, b, γ, ha, hb, hg⟩
    obtain ⟨R, hR⟩ := h (ofEuclidean E) ⟨hn, s, a, b, γ, ha, hb, hg⟩
    exact ⟨toRelativistic R, (pair_iff _ _).mpr hR⟩

/-! ## The coordinate seminorm under flattening -/

private theorem basis_eq (j : Fin (n * (d + 1))) :
    (flattenReal n (d + 1)).symm (Pi.single j 1) =
      Pi.single (finProdFinEquiv.symm j).1 (Pi.single (finProdFinEquiv.symm j).2 1) := by
  funext i μ
  change (Pi.single j (1 : ℝ) : Fin (n * (d + 1)) → ℝ) (finProdFinEquiv (i, μ)) = _
  simp only [Pi.single_apply, ← finProdFinEquiv.eq_symm_apply]
  generalize finProdFinEquiv.symm j = p
  obtain ⟨a, b⟩ := p
  by_cases e : i = a <;> simp [Pi.single_apply, e]

private theorem weight_eq (x : Fin (n * (d + 1)) → ℝ) :
    coordinateWeight x = Real.sqrt (1 + ∑ i, ∑ μ, (flattenReal n (d + 1)).symm x i μ ^ 2) := by
  unfold coordinateWeight
  rw [← Equiv.sum_comp (@finProdFinEquiv n (d + 1)), Fintype.sum_prod_type]
  rfl

private theorem jet_eq (f : Test d n) (r : ℕ) (x : Fin (n * (d + 1)) → ℝ) (b : ℕ)
    (c : Fin b → Fin (n * (d + 1))) :
    coordinateJet r (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flattenReal n (d + 1)).symm f) x b c =
    let y := (flattenReal n (d + 1)).symm x
    Real.sqrt (1 + ∑ i, ∑ μ, y i μ ^ 2) ^ r *
      ‖iteratedFDeriv ℝ b (f : Config d n → ℂ) y
        (fun i => Pi.single (finProdFinEquiv.symm (c i)).1
          (Pi.single (finProdFinEquiv.symm (c i)).2 1))‖ := by
  let T := (flattenReal n (d + 1)).symm.toContinuousLinearMap
  have h := T.iteratedFDeriv_comp_right (f.smooth b) x (i := b) (by exact le_rfl)
  unfold coordinateJet
  rw [weight_eq]
  change _ * ‖iteratedFDeriv ℝ b ((f : Config d n → ℂ) ∘ T) x (fun i => Pi.single (c i) 1)‖ = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [T, ContinuousLinearEquiv.coe_coe, basis_eq]

/-- Flattening is a bijection on configurations and on every list of derivative directions. -/
theorem seminorm_eq (r : ℕ) (f : Test d n) :
    originalSeminorm d n r f = growthSeminorm r f := by
  unfold originalSeminorm coordinateSeminorm growthSeminorm
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨x, b, hb, c, h⟩
    exact ⟨(flattenReal n (d + 1)).symm x, b, hb, finProdFinEquiv.symm ∘ c,
      h.trans (jet_eq f r x b c)⟩
  · rintro ⟨y, b, hb, c, h⟩
    refine ⟨flattenReal n (d + 1) y, b, hb, finProdFinEquiv ∘ c, ?_⟩
    rw [jet_eq]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h

theorem output_iff (W : Family d) : outputGrowth d W ↔ WightmanAxiom.LinearGrowth W := by
  simp only [outputGrowth, WightmanAxiom.LinearGrowth, seminorm_eq]

theorem input_iff [NeZero d] (A : OS d) : Nonempty (originalGrowth A) ↔ OriginalGrowth A.S := by
  constructor
  · rintro ⟨b⟩
    refine ⟨b.normalized_zero, b.sobolev_index, b.alpha, b.gamma,
      b.sobolev_index_pos, b.alpha_pos, ?_⟩
    intro m hm f
    rw [← seminorm_eq]
    exact b.growth_estimate m hm f
  · rintro ⟨hn, s, a, γ, hs, ha, hg⟩
    refine ⟨⟨hn, s, hs, a, γ, ha, ?_⟩⟩
    intro m hm f
    rw [seminorm_eq]
    exact hg m hm f

/-- A preserves the uniform output estimate and uniqueness among all Wick partners. -/
theorem uniqueness_and_growth_iff [NeZero d] :
    (type_of% (@WickRotationReconstruction.from_schwinger_to_wightman_uniqueness_and_growth d _))
    ↔ EToROSII d := by
  constructor
  · intro h A b
    obtain ⟨R, hR, hg, hu⟩ := h (toEuclidean A) ((input_iff A).mp ⟨b⟩)
    exact ⟨ofRelativistic R, (pair_iff _ _).mp hR, (output_iff _).mpr hg,
      fun V hv => hu V ((pair_iff _ _).mpr hv)⟩
  · intro h E b
    obtain ⟨g⟩ := (input_iff (ofEuclidean E)).mpr b
    obtain ⟨R, hR, hg, hu⟩ := h (ofEuclidean E) g
    exact ⟨toRelativistic R, (pair_iff _ _).mpr hR, (output_iff _).mp hg,
      fun V hv => hu V ((pair_iff _ _).mp hv)⟩

#print axioms uniqueness_and_growth_iff
#print axioms schwartz_iff
#print axioms reverse_iff

end QFTInfra.WickRotationEquivalence
end
