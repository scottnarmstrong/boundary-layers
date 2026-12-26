/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Differentiated lifting and undifferentiated source, PROOF §5.3.
The product terms are those of KLS L589–604, L614–629 and L695–732.
The smoothing discrepancy uses the scale of SLN L2146–2179. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private abbrev Grad (d m : ℕ) := Vec (Fin d × Fin m)
private abbrev Columns (d m : ℕ) (E : Type) := Fin d × Fin m → E
private abbrev Entries (d m : ℕ) := Columns d m (Columns d m ℝ)

private abbrev GradDerivative (d m : ℕ) := Point d →L[ℝ] Grad d m

private theorem lpb_restrict {E : Type*} [NormedAddCommGroup E] {Ω : Domain d}
    {v : Point d → E} {b : ℝ} (hv : LpBound 2 volume v b) : LpBound 2 (bulk Ω) v b := by
  refine ⟨hv.1.mono_measure Measure.restrict_le_self, ?_⟩
  apply le_trans _ hv.2
  simp only [normLp, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.1.eLpNorm_ne_top
    (eLpNorm_mono_measure v Measure.restrict_le_self)

private theorem lpb_majorant {X E Z : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure X} {v : X → E} {z : X → Z} {b c : ℝ}
    (hv : AEStronglyMeasurable v μ) (hz : LpBound 2 μ z b) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ c * ‖z x‖) : LpBound 2 μ v (c * b) := by
  refine ⟨hz.1.of_le_mul hv h, ?_⟩
  have hh : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖(c • z) x‖ :=
    h.mono fun x hx => by simpa [norm_smul, Real.norm_of_nonneg hc] using hx
  have hnorm : normLp 2 μ v ≤ normLp 2 μ (c • z) := by
    simp only [normLp, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hz.1.const_smul c).eLpNorm_ne_top (eLpNorm_mono_ae hv hh)
  exact hnorm.trans (by
    simpa [normLp, lpNorm_const_smul, Real.norm_of_nonneg hc] using mul_le_mul_of_nonneg_left hz.2 hc)

private theorem lpb_sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {v z : X → E} {b c : ℝ}
    (hv : LpBound 2 μ v b) (hz : LpBound 2 μ z c) : LpBound 2 μ (v - z) (b + c) :=
  ⟨hv.1.sub hz.1, (lpNorm_sub_le hv.1 (by norm_num [exponent])).trans (add_le_add hv.2 hz.2)⟩

private theorem lpb_sum_majorant {X E Z W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {μ : Measure X} {v : X → E} {z : X → Z} {w : X → W} {b c a₁ a₂ : ℝ}
    (hv : AEStronglyMeasurable v μ) (hz : LpBound 2 μ z b) (hw : LpBound 2 μ w c)
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ a₁ * ‖z x‖ + a₂ * ‖w x‖) :
    LpBound 2 μ v (a₁ * b + a₂ * c) := by
  let v₁ : X → ℝ := a₁ • (fun x => ‖z x‖)
  let v₂ : X → ℝ := a₂ • (fun x => ‖w x‖)
  have hv₁ : MemLp v₁ (exponent 2) μ := hz.1.norm.const_smul a₁
  have hv₂ : MemLp v₂ (exponent 2) μ := hw.1.norm.const_smul a₂
  have hb₁ : normLp 2 μ v₁ ≤ a₁ * b := by
    simpa [v₁, normLp, lpNorm_const_smul, lpNorm_norm hz.1.aestronglyMeasurable,
      Real.norm_of_nonneg h₁] using mul_le_mul_of_nonneg_left hz.2 h₁
  have hb₂ : normLp 2 μ v₂ ≤ a₂ * c := by
    simpa [v₂, normLp, lpNorm_const_smul, lpNorm_norm hw.1.aestronglyMeasurable,
      Real.norm_of_nonneg h₂] using mul_le_mul_of_nonneg_left hw.2 h₂
  have hb : LpBound 2 μ (v₁ + v₂) (a₁ * b + a₂ * c) :=
    ⟨hv₁.add hv₂, (lpNorm_add_le hv₁ (by norm_num [exponent])).trans (add_le_add hb₁ hb₂)⟩
  simpa only [one_mul] using lpb_majorant hv hb zero_le_one (h.mono fun x hx => by
    rw [one_mul]
    change ‖v x‖ ≤ ‖a₁ * ‖z x‖ + a₂ * ‖w x‖‖
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ a₁ * ‖z x‖ + a₂ * ‖w x‖)] using hx)

private theorem measurable_on_bulk {E : Type*} [NormedAddCommGroup E] {Ω : Domain d}
    {S : Set (Point d)} {g : Point d → E} (hS : IsOpen S) (hΩ : Ω.interior ⊆ S)
    (hg : ContinuousOn g S) : AEStronglyMeasurable g (bulk Ω) :=
  (hg.aestronglyMeasurable hS.measurableSet).mono_measure (Measure.restrict_mono hΩ le_rfl)

private theorem bulkAE (Ω : Domain d) : ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior := by
  obtain ⟨ρ, hρ, h, _⟩ := Ω.definingFunction
  have hΩ : IsOpen Ω.interior := h ▸ isOpen_lt hρ.continuous continuous_const
  exact ae_restrict_mem hΩ.measurableSet

private def bilinearNorm {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] Z →L[ℝ] W) : ℝ := ‖L‖

private theorem bilinearNorm_nonneg {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] Z →L[ℝ] W) :
    0 ≤ bilinearNorm L := norm_nonneg L

private theorem bilinear_smooth {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] Z →L[ℝ] W)
    {S : Set (Point d)} {a : Point d → E} {z : Point d → Z}
    (ha : ContDiffOn ℝ ∞ a S) (hz : ContDiffOn ℝ ∞ z S) :
    ContDiffOn ℝ ∞ (fun x => L (a x) (z x)) S :=
  (L.contDiff.comp_contDiffOn ha).clm_apply hz

private theorem bilinear_value {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] Z →L[ℝ] W)
    {Ω : Domain d} {S : Set (Point d)} (hS : IsOpen S) (hΩ : Ω.interior ⊆ S)
    {a : Point d → E} {z : Point d → Z} {b c : ℝ}
    (ha : ContinuousOn a S) (hz : ContinuousOn z S)
    (hb : LpBound 2 (bulk Ω) z b) (hc : 0 ≤ c)
    (h : ∀ x ∈ Ω.interior, ‖a x‖ ≤ c) :
    LpBound 2 (bulk Ω) (fun x => L (a x) (z x)) (‖L‖ * c * b) := by
  apply lpb_majorant (measurable_on_bulk hS hΩ (L.continuous.comp_continuousOn ha |>.clm_apply hz))
    hb (mul_nonneg (norm_nonneg L) hc)
  filter_upwards [bulkAE Ω] with x hx
  exact ((L (a x)).le_opNorm (z x)).trans
    (mul_le_mul_of_nonneg_right ((L.le_opNorm (a x)).trans
      (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))) (norm_nonneg _))

private theorem bilinear_deriv {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] Z →L[ℝ] W)
    {Ω : Domain d} {S : Set (Point d)} (hS : IsOpen S) (hΩ : Ω.interior ⊆ S)
    {a : Point d → E} {z : Point d → Z} {b b' c c' : ℝ}
    (ha : ContDiffOn ℝ ∞ a S) (hz : ContDiffOn ℝ ∞ z S)
    (hb : LpBound 2 (bulk Ω) z b) (hb' : LpBound 2 (bulk Ω) (fderiv ℝ z) b')
    (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : ∀ x ∈ Ω.interior, ‖a x‖ ≤ c) (h' : ∀ x ∈ Ω.interior, ‖fderiv ℝ a x‖ ≤ c') :
    LpBound 2 (bulk Ω) (fderiv ℝ (fun x => L (a x) (z x))) (‖L‖ * c * b' + ‖L‖ * c' * b) := by
  have hs : ContDiffOn ℝ ∞ (fun x => L (a x) (z x)) S :=
    (L.contDiff.comp_contDiffOn ha).clm_apply hz
  apply lpb_sum_majorant (measurable_on_bulk hS hΩ (hs.fderiv_of_isOpen hS (m := ∞) (by simp)).continuousOn) hb' hb
    (mul_nonneg (norm_nonneg L) hc) (mul_nonneg (norm_nonneg L) hc')
  filter_upwards [bulkAE Ω] with x hx
  have hxa := (ha.contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp)
  have hxz := (hz.contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp)
  rw [L.fderiv_of_bilinear hxa hxz]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((L (a x)).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((L.le_opNorm (a x)).trans
        (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))) (norm_nonneg _))
  · have he : L.precompL (Point d) (fderiv ℝ a x) (z x) =
        (L.flip (z x)).comp (fderiv ℝ a x) := rfl
    rw [he]
    calc
      _ ≤ ‖L.flip (z x)‖ * ‖fderiv ℝ a x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ * ‖z x‖ * c' := by
        apply mul_le_mul _ (h' x hx) (norm_nonneg _) (by positivity)
        simpa using L.flip.le_opNorm (z x)
      _ = _ := by ring

private def continuousBilinear {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →ₗ[ℝ] Z →ₗ[ℝ] W) :
    E →L[ℝ] Z →L[ℝ] W :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

private def tensorProduct (d m : ℕ) : Entries d m →L[ℝ] Grad d m →L[ℝ] Grad d m :=
  continuousBilinear <| LinearMap.mk₂ ℝ
    (fun A (v : Grad d m) => vec fun (i, α) => ∑ j, ∑ β, A (i, α) (j, β) * v (j, β))
    (by intro; intros; ext ⟨i, α⟩; simp [vec, add_mul, Finset.sum_add_distrib])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, Finset.mul_sum, mul_assoc])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, mul_add, Finset.sum_add_distrib])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, Finset.mul_sum, mul_left_comm])

private def shiftProduct (d m : ℕ) :
    Columns d m (Value m) →L[ℝ] GradDerivative d m →L[ℝ] Grad d m :=
  continuousBilinear <| LinearMap.mk₂ ℝ
    (fun K (D : Point d →L[ℝ] Grad d m) => vec fun (i, α) =>
      ∑ k, ∑ β, D (basis i) (k, β) * K (k, β) α)
    (by intro; intros; ext ⟨i, α⟩; simp [vec, mul_add, Finset.sum_add_distrib])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, Finset.mul_sum, mul_left_comm])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, add_mul, Finset.sum_add_distrib])
    (by intro; intros; ext ⟨i, α⟩; simp [vec, Finset.mul_sum, mul_assoc])

private def sourceProduct (d m : ℕ) :
    Columns d m (Grad d m) →L[ℝ] GradDerivative d m →L[ℝ] Value m :=
  continuousBilinear <| LinearMap.mk₂ ℝ
    (fun B (D : Point d →L[ℝ] Grad d m) => vec fun α =>
      ∑ k, ∑ β, ∑ i, D (basis i) (k, β) * B (k, β) (i, α))
    (by intro; intros; ext α; simp [vec, mul_add, Finset.sum_add_distrib])
    (by intro; intros; ext α; simp [vec, Finset.mul_sum, mul_left_comm])
    (by intro; intros; ext α; simp [vec, add_mul, Finset.sum_add_distrib])
    (by intro; intros; ext α; simp [vec, Finset.mul_sum, mul_assoc])

private def gradStack (d m : ℕ) : (Point d →L[ℝ] Value m) →L[ℝ] Grad d m :=
  ({ toFun := fun L => vec fun (i, α) => L (basis i) α
     map_add' _ _ := by ext ⟨i, α⟩; rfl
     map_smul' _ _ := by ext ⟨i, α⟩; rfl } :
      (Point d →L[ℝ] Value m) →ₗ[ℝ] Grad d m).toContinuousLinearMap

private theorem stack_lower (L : Point d →L[ℝ] Value m) :
    ‖L‖ ≤ (d : ℝ) * ‖gradStack d m L‖ := by
  refine L.opNorm_le_bound (by positivity) fun z => ?_
  have hz : (∑ i, z i • basis i) = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  have hcol (i : Fin d) : ‖L (basis i)‖ ≤ ‖gradStack d m L‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun j : Fin d => ∑ α : Fin m, ‖L (basis j) α‖ ^ 2)
      (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖L z‖ = ‖∑ i, z i • L (basis i)‖ := by
      have he := congrArg L hz
      simp only [map_sum, map_smul] at he
      rw [he]
    _ ≤ ∑ i, ‖z i • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖z‖ * ‖gradStack d m L‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le (p := 2) z i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_comm, mul_left_comm]

private theorem periodic_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Point d → E} (hs : ContDiff ℝ ∞ p) (hp : Periodic p) :
    ∃ C > 0, ∀ x, ‖p x‖ ≤ C ∧ ‖fderiv ℝ p x‖ ≤ C := by
  let J := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let S : Set (Point d) := J ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)
  have hcube : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hS : IsCompact S := J.isClosedEmbedding.isCompact_preimage hcube
  obtain ⟨C₀, hC₀⟩ := hS.bddAbove_image hs.continuous.norm.continuousOn
  obtain ⟨C₁, hC₁⟩ := hS.bddAbove_image (hs.fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn
  refine ⟨max 1 (max C₀ C₁), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  have hyS : y ∈ S := fun i _ => ⟨(hy i).1, (hy i).2.le⟩
  have he : (fun t => p (t + lattice z)) = p := funext fun t => hp t z
  have hD : fderiv ℝ p (y + lattice z) = fderiv ℝ p y := by
    rw [← fderiv_comp_add_right, he]
  rw [hp y z, hD]
  exact ⟨(hC₀ (mem_image_of_mem _ hyS)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC₁ (mem_image_of_mem _ hyS)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem rescale_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Point d → E} (hp : Differentiable ℝ p) {ε C : ℝ} (hε : 0 < ε)
    (hb : ∀ x, ‖p x‖ ≤ C ∧ ‖fderiv ℝ p x‖ ≤ C) (x : Point d) :
    ‖p (ε⁻¹ • x)‖ ≤ C ∧ ‖fderiv ℝ (fun y => p (ε⁻¹ • y)) x‖ ≤ ε⁻¹ * C := by
  refine ⟨(hb _).1, ?_⟩
  have hL : HasFDerivAt (fun y => ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).fun_const_smul ε⁻¹
  have hd : HasFDerivAt (fun y => p (ε⁻¹ • y))
      ((fderiv ℝ p (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d))) x :=
    (hp (ε⁻¹ • x)).hasFDerivAt.comp x hL
  rw [hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by
      have hh : ‖ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)‖ ≤ ε⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hε.le) ContinuousLinearMap.norm_id_le
      have hC : 0 ≤ C := (norm_nonneg (p x)).trans (hb x).1
      exact (mul_le_mul (hb (ε⁻¹ • x)).2 hh (norm_nonneg _) hC).trans_eq (mul_comm _ _))

private theorem aff_smooth (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affine k β) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const

private theorem aff_deriv (k : Fin d) (β : Fin m) (x : Point d) :
    ‖fderiv ℝ (affine k β) x‖ ≤ 1 := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  change ‖fderiv ℝ L x‖ ≤ 1
  rw [L.fderiv]
  apply L.opNorm_le_bound zero_le_one
  intro y
  change ‖y k • basis β‖ ≤ _
  simpa [norm_smul, basis] using PiLp.norm_apply_le (p := 2) y k

private theorem log_ge_one {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : 1 ≤ bdryLog ε := by
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  calc
    1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    _ ≤ bdryLog ε := Real.log_le_log (by norm_num) (by linarith)

private theorem cont_pi {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (Point d)} {g : Point d → I → E}
    (h : ∀ i, ContDiffOn ℝ ∞ (fun x => g x i) S) : ContDiffOn ℝ ∞ g S :=
  contDiffOn_pi.mpr h

private theorem bound_pi_deriv {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Point d → I → E}
    {x : Point d} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, DifferentiableAt ℝ (fun y => g y i) x)
    (hb : ∀ i, ‖fderiv ℝ (fun y => g y i) x‖ ≤ c) :
    ‖fderiv ℝ g x‖ ≤ c := by
  have he : fderiv ℝ g x = ContinuousLinearMap.pi
      (fun i => fderiv ℝ (fun y => g y i) x) := fderiv_pi hd
  rw [he]
  refine (ContinuousLinearMap.pi (fun i => fderiv ℝ (fun y => g y i) x)).opNorm_le_bound hc ?_
  intro y
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg y))).mpr
  intro i
  change ‖fderiv ℝ (fun z => g z i) x y‖ ≤ c * ‖y‖
  exact ((fderiv ℝ (fun z => g z i) x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))

private theorem constant_scales (H : Tensor d m) :
    ∃ C ≥ 0, ScaledCoeffBound 1 1 (univ : Set (Point d)) C (fun _ => H) := by
  let p : Entries d m := fun i j => H i.1 j.1 i.2 j.2
  refine ⟨‖p‖, norm_nonneg _, fun i j α β k hk x _ => ?_⟩
  have hp : ‖H i j α β‖ ≤ ‖p‖ :=
    (norm_le_pi_norm (p (i, α)) (j, β)).trans (norm_le_pi_norm p (i, α))
  interval_cases k
  · simpa using hp
  · simp

private theorem fixed_class (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem lpb_smooth {E : Type*} [NormedAddCommGroup E] {Ω : Domain d}
    {g : Point d → E} (hg : ContinuousOn g (closure Ω.interior)) : MemLp g 2 (bulk Ω) := by
  have hK : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨b, hb⟩ := hK.bddAbove_image hg.norm
  exact (MemLp.of_bound (p := 2) (hg.aestronglyMeasurable isClosed_closure.measurableSet) b
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      hb (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono subset_closure le_rfl)


private theorem lpb_congr {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {u v : X → E} {b : ℝ} (h : u =ᵐ[μ] v)
    (hu : LpBound 2 μ u b) : LpBound 2 μ v b :=
  by
    have hm : MemLp u (exponent 2) μ := hu.1
    refine ⟨hm.ae_eq h, ?_⟩
    have he : normLp 2 μ v = normLp 2 μ u := by
      simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae h.symm]
    exact he.trans_le hu.2

private theorem lpb_weaken {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {v : X → E} {b c : ℝ} (hv : LpBound 2 μ v b) (h : b ≤ c) :
    LpBound 2 μ v c :=
  ⟨hv.1, hv.2.trans h⟩

private theorem lpb_dsub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {S : Set (Point d)} {u v : Point d → E} {b c : ℝ}
    (hS : IsOpen S) (hΩ : Ω.interior ⊆ S) (hsu : ContDiffOn ℝ ∞ u S)
    (hsv : ContDiffOn ℝ ∞ v S) (hu : LpBound 2 (bulk Ω) (fderiv ℝ u) b)
    (hv : LpBound 2 (bulk Ω) (fderiv ℝ v) c) :
    LpBound 2 (bulk Ω) (fderiv ℝ (u - v)) (b + c) := by
  apply lpb_congr _ (lpb_sub hu hv)
  filter_upwards [bulkAE Ω] with x hx
  exact (fderiv_sub ((hsu.contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp))
    ((hsv.contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp))).symm

private theorem lpb_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {S : Set (Point d)} {u : Point d → E} {b : ℝ}
    (hS : IsOpen S) (hΩ : Ω.interior ⊆ S) (hu : ContDiffOn ℝ ∞ u S)
    (hb : LpBound 2 (bulk Ω) (iteratedFDeriv ℝ 2 u) b) :
    LpBound 2 (bulk Ω) (fderiv ℝ (fderiv ℝ u)) b := by
  have hm := measurable_on_bulk hS hΩ
    ((hu.fderiv_of_isOpen hS (m := ∞) (by simp)).fderiv_of_isOpen hS (m := ∞) (by simp)).continuousOn
  have hn (x : Point d) : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
    simpa only [norm_iteratedFDeriv_one] using
      (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := u) (x := x))
  simpa only [one_mul] using lpb_majorant hm hb zero_le_one
    (Eventually.of_forall fun x => by rw [hn, one_mul])

private theorem zero_normal {Ω : Domain d} (x : Point d) :
    normalFlux Ω.normal (0 : FluxField d m) x = 0 := by
  ext α
  simp [normalFlux, fluxRow, vec, WithLp.ofLp_sum, Finset.sum_apply]

private theorem homogenized_grad_bound (hH2 : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (H : Tensor d m) (ell₀ : ℝ) (hd : 2 ≤ d)
    (hE : Elliptic ell₀ (fun _ => H)) :
    ∃ C ≥ 0, ∀ (bc : BoundaryCondition) (F u : Field d m) (M : ℝ),
      SmoothNear (closure Ω.interior) F → BdryTestSolution Ω bc (fun _ => H) F u →
      LpBound 2 (bulk Ω) (gradVec u) (2 * M) →
      LpBound 2 (bulk Ω) (fderiv ℝ (gradVec u)) (C * (M + normLp 2 (bulk Ω) F)) := by
  obtain ⟨K, hK, hb⟩ := constant_scales (d := d) (m := m) H
  obtain ⟨C, hC, h⟩ := hH2 (m := m) Ω ell₀ K hd hE.1 hK
  refine ⟨‖gradStack d m‖ * (2 * C), by positivity, ?_⟩
  intro bc F u M hF hu hgrad
  have hc : SmoothCoeffNear (closure Ω.interior) (fun _ => H) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hz : SmoothNear (closure Ω.interior) (0 : FluxField d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hFmem : MemLp F 2 (bulk Ω) := by
    obtain ⟨S, _, hS, hs⟩ := hF
    exact lpb_smooth (hs.continuousOn.mono hS)
  have hz' : fderiv ℝ (0 : FluxField d m) = 0 := fderiv_const (0 : Grad d m)
  have hgMem : MemLp (gradVec u) 2 (bulk Ω) := by simpa [exponent] using hgrad.1
  have hzero : MemLp (0 : FluxField d m) 2 (bulk Ω) := MemLp.zero ..
  have hzero' : MemLp (fderiv ℝ (0 : FluxField d m)) 2 (bulk Ω) := by
    rw [hz']
    exact MemLp.zero (α := Point d) (ε := Point d →L[ℝ] Grad d m)
  have hscaled : ScaledCoeffBound 1 1 (closure Ω.interior) K (fun _ => H) :=
    fun i j α β k hk x _ => hb i j α β k hk x (mem_univ x)
  have hess := h Ω.interior Ω.normal (fixed_class Ω) bc 1 (fun _ => H) F u 0
    zero_lt_one le_rfl hE hc hscaled hu.1 hF hz hu.2.1
    (by
      cases bc with
      | dirichlet => exact hu.2.2.1
      | conormal =>
        intro x hx
        exact (hu.2.2.1 x hx).trans (zero_normal x).symm)
    hFmem hzero hzero' hgMem
  have hessB : LpBound 2 (bulk Ω) (iteratedFDeriv ℝ 2 u) (2 * C * (M + normLp 2 (bulk Ω) F)) := by
    apply lpb_weaken hess
    have hFpos : 0 ≤ normLp 2 (bulk Ω) F := lpNorm_nonneg
    have hC₀ : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
    have ha := mul_le_mul_of_nonneg_left hgrad.2 hC₀
    change (C : ℝ) * (normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) (fderiv ℝ (0 : FluxField d m)) +
      (1 : ℝ)⁻¹ * (normLp 2 (bulk Ω) (0 : FluxField d m) + normLp 2 (bulk Ω) (gradVec u))) ≤ _
    simp only [hz', normLp, lpNorm_zero, inv_one, zero_add, add_zero, one_mul] at ha hFpos ⊢
    linarith [mul_nonneg hC₀ hFpos]
  obtain ⟨S, hS, hΩ, hs⟩ := hu.1
  have hsub : Ω.interior ⊆ S := subset_closure.trans hΩ
  have hds := hs.fderiv_of_isOpen hS (m := ∞) (by simp)
  have hG : ContDiffOn ℝ ∞ (gradVec u) S := (gradStack d m).contDiff.comp_contDiffOn hds
  have hm := measurable_on_bulk hS hsub (hG.fderiv_of_isOpen hS (m := ∞) (by simp)).continuousOn
  have hs₂ := lpb_second hS hsub hs hessB
  have hbd : ∀ᵐ x ∂bulk Ω, ‖fderiv ℝ (gradVec u) x‖ ≤
      ‖gradStack d m‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
    filter_upwards [bulkAE Ω] with x hx
    have hd' := (hds.contDiffAt (hS.mem_nhds (hsub hx))).differentiableAt (by simp)
    change ‖fderiv ℝ ((gradStack d m) ∘ fderiv ℝ u) x‖ ≤ _
    rw [((gradStack d m).hasFDerivAt.comp x hd'.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  simpa only [mul_assoc] using lpb_majorant hm hs₂ (norm_nonneg (gradStack d m)) hbd


private theorem residual_arithmetic {ε ℓ M W a CA CE k CK CH b CB : ℝ}
    (hε : 0 < ε) (hℓ : 1 ≤ ℓ) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (ha : 0 ≤ a) (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hk : 0 ≤ k)
    (hCK : 0 ≤ CK) (hCH : 0 ≤ CH) (hb : 0 ≤ b) (hCB : 0 ≤ CB) :
    let c₁ := a * CE
    let c₂ := a * CA
    let c₃ := k * CK
    let C := 1 + c₁ * (CH + 1) + c₂ + 3 * c₂ * c₃ + b * CB
    c₁ * (ε * M) + c₂ * (k * (CK * ε * ℓ) * M) ≤ ε * (C * ℓ * (M + W)) ∧
      c₁ * (CH * (M + W) + M) + a * (ε⁻¹ * CA) * (ε * M) +
        (c₂ * (k * (CK * ε * ℓ) * (ε⁻¹ * M) + k * CK * M) +
          a * (ε⁻¹ * CA) * (k * (CK * ε * ℓ) * M)) ≤ C * ℓ * (M + W) ∧
      b * CB * M ≤ C * ℓ * (M + W) := by
  intro c₁ c₂ c₃ C
  have hc₁ : 0 ≤ c₁ := mul_nonneg ha hCE
  have hc₂ : 0 ≤ c₂ := mul_nonneg ha hCA
  have hc₃ : 0 ≤ c₃ := mul_nonneg hk hCK
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hMT : M ≤ M + W := le_add_of_nonneg_right hW
  have hTL : M + W ≤ ℓ * (M + W) := le_mul_of_one_le_left (by positivity) hℓ
  have hML : M ≤ ℓ * (M + W) := hMT.trans hTL
  have hLM : ℓ * M ≤ ℓ * (M + W) := mul_le_mul_of_nonneg_left hMT hℓ₀
  have hT : 0 ≤ ℓ * (M + W) := by positivity
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ε * (c₁ * M + c₂ * c₃ * (ℓ * M)) := by dsimp [c₃]; ring
      _ ≤ ε * (c₁ * (ℓ * (M + W)) + c₂ * c₃ * (ℓ * (M + W))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hML hc₁)
          (mul_le_mul_of_nonneg_left hLM (mul_nonneg hc₂ hc₃))) hε.le
      _ ≤ _ := by
        have hC' : c₁ + c₂ * c₃ ≤ C := by
          dsimp only [C]
          nlinarith [mul_nonneg hc₁ hCH, mul_nonneg hc₂ hc₃, mul_nonneg hb hCB]
        rw [← add_mul, mul_assoc C]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' hT) hε.le
  · calc
      _ = c₁ * CH * (M + W) + (c₁ + c₂ + c₂ * c₃) * M + 2 * c₂ * c₃ * (ℓ * M) := by
        dsimp [c₂, c₃]
        linear_combination (a * CA * M + 2 * a * CA * k * CK * ℓ * M) * hinv
      _ ≤ c₁ * CH * (ℓ * (M + W)) + (c₁ + c₂ + c₂ * c₃) * (ℓ * (M + W)) +
          2 * c₂ * c₃ * (ℓ * (M + W)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTL (mul_nonneg hc₁ hCH))
          (mul_le_mul_of_nonneg_left hML (by positivity)))
            (mul_le_mul_of_nonneg_left hLM (by positivity))
      _ ≤ _ := by
        have hC' : c₁ * CH + (c₁ + c₂ + c₂ * c₃) + 2 * c₂ * c₃ ≤ C := by
          dsimp only [C]
          nlinarith [mul_nonneg hb hCB]
        rw [← add_mul, ← add_mul, mul_assoc C]
        exact mul_le_mul_of_nonneg_right hC' hT
  · have hC' : b * CB ≤ C := by
      dsimp only [C]
      nlinarith [mul_nonneg hc₁ (show 0 ≤ CH + 1 by positivity), mul_nonneg hc₂ hc₃]
    rw [mul_assoc C]
    exact mul_le_mul hC' hML hM (hC'.trans' (mul_nonneg hb hCB))

/-- The scale, first derivative and strong source bounds of PROOF §5.3.
KLS L589–604 and L695–732, with the smoothing discrepancy at scale ε. -/
public theorem BdryResidualBounds.of_inputs (hDir : BdryDirichletRemainder.Stmt)
    (hNeu : BdryNeumannRemainder.Stmt) (hH2 : GlobalSmoothH2.Stmt) : BdryResidualBounds.Stmt := by
  classical
  intro d m Ω A ell ell₀ χ H Φ hd hE hE₀ hA hχ hΦ
  let entries (A₀ : Tensor d m) : Entries d m := fun i j => A₀ i.1 j.1 i.2 j.2
  let ac := fun x => entries (A x)
  let hc := entries H
  let cellχ : Point d → Columns d m (Value m) := fun x p => χ p.1 p.2 x
  have hac : ContDiff ℝ ∞ ac := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    hA.2 i.1 j.1 i.2 j.2
  have hcellχ : ContDiff ℝ ∞ cellχ := contDiff_pi.mpr fun p => (hχ p.1 p.2).1
  obtain ⟨CA, hCA, hAb⟩ := periodic_bounds hac (fun x z => congrArg entries (hA.1 x z))
  obtain ⟨CX, hCX, hXb⟩ := periodic_bounds hcellχ (fun x z => funext fun p => (hχ p.1 p.2).2.1 x z)
  obtain ⟨CD, hCD, hD⟩ := hDir Ω A ell χ H hd hE hA hχ
  obtain ⟨CN, hCN, hN⟩ := hNeu Ω A ell χ H Φ hd hE hA hχ hΦ
  obtain ⟨CH, hCH, hH⟩ := homogenized_grad_bound hH2 Ω H ell₀ hd hE₀
  let CR := CD + CN
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  let CK := CR + (d : ℝ) * CR + CX
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  let LA := tensorProduct d m
  let LK := shiftProduct d m
  let LB := sourceProduct d m
  let nK := bilinearNorm (E := Columns d m (Value m)) (Z := GradDerivative d m) (W := Grad d m) LK
  let nB := bilinearNorm (E := Columns d m (Grad d m)) (Z := GradDerivative d m) (W := Value m) LB
  have hnK : 0 ≤ nK := bilinearNorm_nonneg (E := Columns d m (Value m)) (Z := GradDerivative d m)
    (W := Grad d m) LK
  have hnB : 0 ≤ nB := bilinearNorm_nonneg (E := Columns d m (Grad d m)) (Z := GradDerivative d m)
    (W := Value m) LB
  let CE := ‖hc‖ + CA
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  let CF := ∑ p : Fin d × Fin m, ‖affineFlux H p.1 p.2 (0 : Point d)‖
  have hCF : 0 ≤ CF := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let CB := ‖LA‖ * CA * (‖gradStack d m‖ * (CK + 1)) + CF
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  let c₁ := ‖LA‖ * CE
  let c₂ := ‖LA‖ * CA
  let c₃ := nK * CK
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; positivity
  let C := 1 + c₁ * (CH + 1) + c₂ + 3 * c₂ * c₃ + nB * CB
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε M bc U F u u₀ f hp hsm
  obtain ⟨hε, hε₁, hF, _hu, hu₀, hU⟩ := hp
  obtain ⟨hf, hfg, hf₀, hf₁, hf₂⟩ := hsm
  have hM : 0 ≤ M := lpNorm_nonneg.trans hf₀.2
  let ℓ := bdryLog ε
  have hℓ : 1 ≤ ℓ := log_ge_one hε hε₁
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  let g := gradVec u₀
  let z := fderiv ℝ f
  let k : Point d → Columns d m (Value m) := fun x p => bdryShift U p.1 p.2 x
  let b : Point d → Columns d m (Grad d m) := fun x p => bdryFluxDefect A H U ε p.1 p.2 x
  let a := fun x => ac (ε⁻¹ • x)
  let e : Point d → Entries d m := fun x => hc - a x
  obtain ⟨T₀, hT₀, hΩ₀, hs₀⟩ := hu₀.1
  choose T hT hΩT hsT using fun (p : Fin d × Fin m) => (hU p.1 p.2).1
  let S := T₀ ∩ ⋂ p, T p
  have hS : IsOpen S := hT₀.inter (isOpen_iInter_of_finite hT)
  have hΩS : closure Ω.interior ⊆ S := fun x hx =>
    ⟨hΩ₀ hx, mem_iInter.mpr (fun p => hΩT p hx)⟩
  have hΩ : Ω.interior ⊆ S := subset_closure.trans hΩS
  have hsU (p : Fin d × Fin m) : ContDiffOn ℝ ∞ (U p.1 p.2) S :=
    (hsT p).mono fun _ hx => mem_iInter.mp hx.2 p
  have ha : ContDiff ℝ ∞ a := hac.comp (contDiff_id.const_smul ε⁻¹)
  have he : ContDiffOn ℝ ∞ e S := contDiffOn_const.sub ha.contDiffOn
  have hsk (p : Fin d × Fin m) : ContDiffOn ℝ ∞ (fun x => k x p) S :=
    (hsU p).sub (aff_smooth p.1 p.2).contDiffOn
  have hk : ContDiffOn ℝ ∞ k S := cont_pi hsk
  have hg : ContDiffOn ℝ ∞ g S := (gradStack d m).contDiff.comp_contDiffOn
    ((hs₀.mono inter_subset_left).fderiv_of_isOpen hS (m := ∞) (by simp))
  have hz : ContDiffOn ℝ ∞ z S := (hf.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hb (p : Fin d × Fin m) : ContDiffOn ℝ ∞ (fun x => b x p) S := by
    change ContDiffOn ℝ ∞ (fun x =>
      LA (a x) (gradStack d m (fderiv ℝ (U p.1 p.2) x)) - affineFlux H p.1 p.2 x) S
    exact ((LA.contDiff.comp_contDiffOn ha.contDiffOn).clm_apply
      ((gradStack d m).contDiff.comp_contDiffOn ((hsU p).fderiv_of_isOpen hS (m := ∞) (by simp)))).sub
        contDiffOn_const
  have haB (x : Point d) : ‖a x‖ ≤ CA ∧ ‖fderiv ℝ a x‖ ≤ ε⁻¹ * CA :=
    rescale_bounds (hac.differentiable (by simp)) hε hAb x
  have heB (x : Point d) : ‖e x‖ ≤ CE ∧ ‖fderiv ℝ e x‖ ≤ ε⁻¹ * CA := by
    refine ⟨(norm_sub_le _ _).trans (add_le_add_right (haB x).1 _), ?_⟩
    change ‖fderiv ℝ (fun y => hc - a y) x‖ ≤ _
    rw [fderiv_const_sub, norm_neg]
    exact (haB x).2
  have hrem (p : Fin d × Fin m) (x : Point d) (hx : x ∈ Ω.interior) :
      ‖bdryRemainder χ U ε p.1 p.2 x‖ ≤ CR * ε * ℓ ∧
      ‖gradVec (bdryRemainder χ U ε p.1 p.2) x‖ ≤ CR := by
    cases bc with
    | dirichlet =>
      have hdB := hD ε U hε hε₁ hU p.1 p.2 x (subset_closure hx)
      have hh : CD * ε ≤ CR * ε := mul_le_mul_of_nonneg_right (by dsimp [CR]; linarith) hε.le
      exact ⟨hdB.1.trans (hh.trans (le_mul_of_one_le_right (by positivity) hℓ)),
        hdB.2.1.trans (by dsimp [CR]; linarith)⟩
    | conormal =>
      have hnB := hN ε U hε hε₁ hU p.1 p.2 x (subset_closure hx)
      exact ⟨hnB.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [CR]; linarith) hε.le) hℓ₀),
        hnB.2.1.trans (by dsimp [CR]; linarith)⟩
  let xc := fun y : Point d => cellχ (ε⁻¹ • y)
  have hxcs : ContDiff ℝ ∞ xc := hcellχ.comp (contDiff_id.const_smul ε⁻¹)
  have hxc (p : Fin d × Fin m) (x : Point d) :
      ‖ε • xc x p‖ ≤ ε * CX ∧
      ‖fderiv ℝ (fun y => ε • xc y p) x‖ ≤ CX := by
    have hbound := rescale_bounds (hcellχ.differentiable (by simp)) hε hXb x
    have hpc (y : Point d) : ‖xc y p‖ ≤ ‖xc y‖ := norm_le_pi_norm _ p
    refine ⟨by rw [norm_smul, Real.norm_of_nonneg hε.le]; gcongr; exact (hpc x).trans hbound.1, ?_⟩
    have hxcd := hxcs.differentiable (by simp) x
    have hpD : ‖fderiv ℝ (fun y => xc y p) x‖ ≤ ε⁻¹ * CX := by
      rw [fderiv_apply hxcd p]
      refine ((ContinuousLinearMap.proj (R := ℝ) p).comp (fderiv ℝ xc x)).opNorm_le_bound
        (mul_nonneg hi hCX.le) fun v => ?_
      change ‖(fderiv ℝ xc x v) p‖ ≤ _
      exact (norm_le_pi_norm _ p).trans (((fderiv ℝ xc x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hbound.2 (norm_nonneg _)))
    have hpd : DifferentiableAt ℝ (fun y => xc y p) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d × Fin m => Value m)
        p).hasFDerivAt.comp x hxcd.hasFDerivAt).differentiableAt
    rw [fderiv_fun_const_smul hpd ε, norm_smul, Real.norm_of_nonneg hε.le]
    have heq := mul_le_mul_of_nonneg_left hpD hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at heq
  have hKcol (p : Fin d × Fin m) (x : Point d) (hx : x ∈ Ω.interior) :
      ‖k x p‖ ≤ CK * ε * ℓ ∧ ‖fderiv ℝ (fun y => k y p) x‖ ≤ CK := by
    let r := bdryRemainder χ U ε p.1 p.2
    have hsX : ContDiff ℝ ∞ (fun y => ε • xc y p) :=
      (contDiff_pi.mp hxcs p).const_smul ε
    have hsr : ContDiffOn ℝ ∞ r S :=
      (hsU p).sub ((aff_smooth p.1 p.2).contDiffOn.add hsX.contDiffOn)
    have hsum : (fun y => k y p) = r + fun y => ε • xc y p := by
      funext y
      change U p.1 p.2 y - affine p.1 p.2 y =
        U p.1 p.2 y - (affine p.1 p.2 y + ε • xc y p) + ε • xc y p
      abel
    have hrem₀ := hrem p x hx
    have hxc₀ := hxc p x
    have hRder : ‖fderiv ℝ r x‖ ≤ (d : ℝ) * CR :=
      (stack_lower (fderiv ℝ r x)).trans (mul_le_mul_of_nonneg_left hrem₀.2 (by positivity))
    change ‖(fun y => k y p) x‖ ≤ _ ∧ _
    rw [hsum]
    refine ⟨(norm_add_le (r x) (ε • xc x p)).trans ((add_le_add hrem₀.1 hxc₀.1).trans ?_), ?_⟩
    · have h := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hε.le hCX.le)
      have h' : 0 ≤ (d : ℝ) * CR * ε * ℓ := by positivity
      dsimp [CK]
      nlinarith
    · rw [fderiv_add ((hsr.contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp))
        (hsX.differentiable (by simp) x)]
      exact (norm_add_le _ _).trans ((add_le_add hRder hxc₀.2).trans (by dsimp [CK]; linarith))
  have hkB (x : Point d) (hx : x ∈ Ω.interior) :
      ‖k x‖ ≤ CK * ε * ℓ ∧ ‖fderiv ℝ k x‖ ≤ CK := by
    exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun p => (hKcol p x hx).1),
      bound_pi_deriv hCK
        (fun p => ((hsk p).contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp))
        (fun p => (hKcol p x hx).2)⟩
  have hbB (x : Point d) (hx : x ∈ Ω.interior) : ‖b x‖ ≤ CB := by
    apply (pi_norm_le_iff_of_nonneg hCB).mpr
    intro p
    have hsplit : U p.1 p.2 = (fun y => k y p) + affine p.1 p.2 := by
      funext y
      exact (sub_add_cancel _ _).symm
    have hder : ‖fderiv ℝ (U p.1 p.2) x‖ ≤ CK + 1 := by
      rw [hsplit, fderiv_add
        (((hsk p).contDiffAt (hS.mem_nhds (hΩ hx))).differentiableAt (by simp))
        ((aff_smooth p.1 p.2).differentiable (by simp) x)]
      exact (norm_add_le _ _).trans (add_le_add (hKcol p x hx).2 (aff_deriv p.1 p.2 x))
    have hflux : ‖affineFlux H p.1 p.2 x‖ ≤ CF :=
      Finset.single_le_sum (fun i _ => norm_nonneg (affineFlux H i.1 i.2 (0 : Point d))) (Finset.mem_univ p)
    change ‖LA (a x) (gradStack d m (fderiv ℝ (U p.1 p.2) x)) - affineFlux H p.1 p.2 x‖ ≤ CB
    apply (norm_sub_le _ _).trans
    apply add_le_add _ hflux
    calc
      _ ≤ ‖LA (a x)‖ * ‖gradStack d m (fderiv ℝ (U p.1 p.2) x)‖ := (LA (a x)).le_opNorm _
      _ ≤ ‖LA‖ * CA * (‖gradStack d m‖ * (CK + 1)) :=
        mul_le_mul ((LA.le_opNorm _).trans (mul_le_mul_of_nonneg_left (haB x).1 (norm_nonneg _)))
          (((gradStack d m).le_opNorm _).trans (mul_le_mul_of_nonneg_left hder (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
  have hfg' : LpBound 2 (bulk Ω) (g - f) (ε * M) := by
    have hfg0 : LpBound 2 (bulk Ω) (f - g) (ε * M) := hfg
    exact ⟨(neg_sub f g) ▸ hfg0.1.neg,
      (lpNorm_sub_comm g f _ _).trans_le hfg0.2⟩
  have hgB : LpBound 2 (bulk Ω) g (2 * M) := by
    have h : g = f - (f - g) := by abel
    rw [h]
    refine lpb_weaken (lpb_sub (lpb_restrict hf₀) hfg) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hε₁) hM]
  let W := normLp 2 (bulk Ω) F
  have hW : 0 ≤ W := lpNorm_nonneg
  have hDg := hH bc F u₀ M hF hu₀ hgB
  have hDz : LpBound 2 (bulk Ω) (fderiv ℝ z) (ε⁻¹ * M) :=
    lpb_second hS hΩ hf.contDiffOn (lpb_restrict hf₂)
  have hzB : LpBound 2 (bulk Ω) z M := lpb_restrict hf₁
  have hDfg := lpb_dsub hS hΩ hg hf.contDiffOn hDg hzB
  let G₁ := fun x => LA (e x) ((g - f) x)
  let q := fun x => LK (k x) (z x)
  let G₂ := fun x => LA (a x) (q x)
  have hG₁ : ContDiffOn ℝ ∞ G₁ S :=
    (LA.contDiff.comp_contDiffOn he).clm_apply (hg.sub hf.contDiffOn)
  have hq : ContDiffOn ℝ ∞ q S :=
    bilinear_smooth (E := Columns d m (Value m)) (Z := GradDerivative d m) (W := Grad d m) LK hk hz
  have hG₂ : ContDiffOn ℝ ∞ G₂ S :=
    (LA.contDiff.comp_contDiffOn ha.contDiffOn).clm_apply hq
  have hqB := bilinear_value LK hS hΩ hk.continuousOn hz.continuousOn hzB
    (show 0 ≤ CK * ε * ℓ by positivity) (fun x hx => (hkB x hx).1)
  have hqD := bilinear_deriv LK hS hΩ hk hz hzB hDz (show 0 ≤ CK * ε * ℓ by positivity)
    hCK (fun x hx => (hkB x hx).1) (fun x hx => (hkB x hx).2)
  have hG₁B := bilinear_value LA hS hΩ he.continuousOn (hg.sub hf.contDiffOn).continuousOn
    hfg' hCE (fun x _ => (heB x).1)
  have hG₁D := bilinear_deriv LA hS hΩ he (hg.sub hf.contDiffOn)
    hfg' hDfg hCE (show 0 ≤ ε⁻¹ * CA by positivity) (fun x _ => (heB x).1) (fun x _ => (heB x).2)
  have hG₂B := bilinear_value LA hS hΩ ha.continuous.continuousOn hq.continuousOn
    hqB hCA.le (fun x _ => (haB x).1)
  have hG₂D := bilinear_deriv LA hS hΩ ha.contDiffOn hq hqB hqD hCA.le
    (show 0 ≤ ε⁻¹ * CA by positivity) (fun x _ => (haB x).1) (fun x _ => (haB x).2)
  have hsB := bilinear_value LB hS hΩ (cont_pi hb).continuousOn hz.continuousOn hzB hCB hbB
  have hG : bdryResidual A H ε U u₀ f = G₁ - G₂ := rfl
  have hsource : bdryResidualSource A H ε U f = fun x => LB (b x) (z x) := by
    funext x
    ext α
    change (∑ k, ∑ β, ∑ i, derivCoord i f x (k, β) • fluxRow (bdryFluxDefect A H U ε k β) i x) α = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have ⟨hsize, hder, hsourceB⟩ :=
    residual_arithmetic hε hℓ hM hW (norm_nonneg LA) hCA.le hCE hnK hCK hCH hnB hCB
  dsimp only
  rw [hG, hsource]
  exact ⟨lpb_weaken (lpb_sub hG₁B hG₂B) hsize,
    lpb_weaken (lpb_dsub hS hΩ hG₁ hG₂ hG₁D hG₂D) hder, lpb_weaken hsB hsourceB⟩

end BoundaryLayers
