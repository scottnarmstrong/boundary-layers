/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import BoundaryLayers.Proofs.Expansion.Parameters.Periodic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Facts which follow from the recursion alone: smoothness and periodicity of the functions in the domain, the
formula for the flux `F_j`, and differentiation of averages over the cell. Expansion paper, Section 2.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Stages

variable {d m : ℕ}

/-! ## Smoothness near a set -/

public theorem smoothNear_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set E} {u v : E → F} (hu : SmoothNear S u) (hv : SmoothNear S v) :
    SmoothNear S fun z => u z + v z := by
  obtain ⟨U, hU, hSU, h1⟩ := hu
  obtain ⟨V, hV, hSV, h2⟩ := hv
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV, (h1.mono inter_subset_left).add (h2.mono inter_subset_right)⟩

public theorem smoothNear_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set E} {u : E → F} (hu : ContDiff ℝ ∞ u) : SmoothNear S u :=
  ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩

public theorem smoothNear_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set E} {u : E → F} (hu : SmoothNear S u) {z : E} (hz : z ∈ S) : ContDiffAt ℝ ∞ u z := by
  obtain ⟨U, hU, hSU, h⟩ := hu
  exact h.contDiffAt (hU.mem_nhds (hSU hz))

public theorem smoothNear_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {A : E → Tensor d m}
    {G : Fin d → E → Value m} (hA : ∀ i j α β, SmoothNear S fun z => A z i j α β) (hG : ∀ j, SmoothNear S (G j))
    (i : Fin d) : SmoothNear S fun z => act (A z) (fun j => G j z) i := by
  have he : (fun z => act (A z) (fun j => G j z) i) =
      fun z => ∑ α, (∑ j, ∑ β, A z i j α β * G j z β) • (PiLp.basisFun 2 ℝ (Fin m)) α := by
    funext z
    ext γ
    simp [act, vec, Pi.single_apply]
  rw [he]
  refine SmoothNear.finset_sum _ fun α _ => ?_
  have hs : SmoothNear S fun z => ∑ j, ∑ β, A z i j α β * G j z β := by
    refine SmoothNear.finset_sum _ fun j _ => SmoothNear.finset_sum _ fun β _ => ?_
    exact (hA i j α β).bilinear ((hG j).clm_comp (PiLp.proj 2 (fun _ : Fin m => ℝ) β)) (ContinuousLinearMap.mul ℝ ℝ)
  exact hs.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight ((PiLp.basisFun 2 ℝ (Fin m)) α))

/-! ## Averages over the cell -/

public theorem isFiniteMeasure_torus : IsFiniteMeasure (torus d) := by
  have h : torus d ≤ volume.restrict {y : Point d | ∀ i, y i ∈ Icc (0 : ℝ) 1} :=
    Measure.restrict_mono (fun y (hy : y ∈ cell d) i => Ico_subset_Icc_self (hy i)) le_rfl
  have : IsFiniteMeasure (volume.restrict {y : Point d | ∀ i, y i ∈ Icc (0 : ℝ) 1}) :=
    ⟨by simpa using (Parameters.isCompact_unitBox d).measure_lt_top⟩
  exact isFiniteMeasure_of_le _ h

public theorem integrable_torus {F : Type*} [NormedAddCommGroup F] {f : Point d → F} (hf : Continuous f) :
    Integrable f (torus d) := by
  have h := hf.continuousOn.integrableOn_compact (μ := volume) (Parameters.isCompact_unitBox d)
  exact h.mono_set fun y hy i => Ico_subset_Icc_self (hy i)

private theorem measurableSet_cell : MeasurableSet (cell d) := by
  have : cell d = ⋂ i : Fin d, (fun y : Point d => y i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext y
    simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Differentiation of the average with respect to the slow variable. -/
public theorem hasFDerivAt_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {x : Point d} (hx : ∀ y, (x, y) ∈ U) :
    Integrable (fun y => (fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))) (torus d) ∧
    HasFDerivAt (fun x => average fun y => h (x, y))
      (∫ y, (fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d)) ∂torus d) x := by
  have := isFiniteMeasure_torus (d := d)
  set B : Set (Point d) := {y : Point d | ∀ i, y i ∈ Icc (0 : ℝ) 1} with hB
  have hBc : IsCompact B := Parameters.isCompact_unitBox d
  have hK : IsCompact ({x} ×ˢ B) := isCompact_singleton.prod hBc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU (by
    rintro ⟨a, y⟩ ⟨ha, -⟩
    have ha' : a = x := ha
    rw [ha']
    exact hx y)
  have hmem : ∀ x' ∈ ball x δ, ∀ y ∈ B, (x', y) ∈ cthickening δ ({x} ×ˢ B) := by
    intro x' hx' y hy
    refine mem_cthickening_of_dist_le (x', y) (x, y) δ _ ⟨rfl, hy⟩ ?_
    rw [Prod.dist_eq, _root_.dist_self, max_le_iff]
    exact ⟨(mem_ball.1 hx').le, hδ.le⟩
  have hdc : ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨M, hM⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn (hdc.mono hsub)
  have hae : ∀ᵐ y ∂torus d, y ∈ B := by
    refine (ae_restrict_iff' measurableSet_cell).2 (Eventually.of_forall fun y hy i => ?_)
    exact Ico_subset_Icc_self (hy i)
  have hres : (torus d).restrict B = torus d := Measure.restrict_eq_self_of_ae_mem hae
  have hmeas : ∀ {G : Type _} [NormedAddCommGroup G] {g : Point d → G}, ContinuousOn g B →
      AEStronglyMeasurable g (torus d) := by
    intro G _ g hg
    rw [← hres]
    exact hg.aestronglyMeasurable_of_isCompact hBc hBc.measurableSet
  have hsl : ∀ x' ∈ ball x δ, ContinuousOn (fun y => h (x', y)) B := by
    intro x' hx'
    exact hh.continuousOn.comp (by fun_prop) fun y hy => hsub (hmem x' hx' y hy)
  have hsd : ∀ x' ∈ ball x δ,
      ContinuousOn (fun y => (fderiv ℝ h (x', y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))) B := by
    intro x' hx'
    refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact hdc.comp (by fun_prop) fun y hy => hsub (hmem x' hx' y hy)
  have hint : Integrable (fun y => h (x, y)) (torus d) := by
    obtain ⟨M', hM'⟩ := hBc.exists_bound_of_continuousOn (hsl x (mem_ball_self hδ))
    exact Integrable.of_bound (hmeas (hsl x (mem_ball_self hδ))) M' (hae.mono fun y hy => hM' y hy)
  have hbd : ∀ᵐ y ∂torus d, ∀ x' ∈ ball x δ,
      ‖(fderiv ℝ h (x', y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))‖ ≤ M := by
    refine hae.mono fun y hy x' hx' => ?_
    have h1 := hM _ (hmem x' hx' y hy)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)).trans h1
  constructor
  · exact Integrable.of_bound (hmeas (hsd x (mem_ball_self hδ))) M
      (hbd.mono fun y hy => hy x (mem_ball_self hδ))
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x δ) (bound := fun _ => M)
      (F := fun x y => h (x, y))
      (F' := fun x y => (fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d)))
      (ball_mem_nhds x hδ) ?_ hint (hmeas (hsd x (mem_ball_self hδ))) hbd (integrable_const _) ?_
    · filter_upwards [ball_mem_nhds x hδ] with x' hx'
      exact hmeas (hsl x' hx')
    · refine hae.mono fun y hy x' hx' => ?_
      have hd : DifferentiableAt ℝ h (x', y) :=
        (hh.contDiffAt (hU.mem_nhds (hsub (hmem x' hx' y hy)))).differentiableAt (by simp)
      exact hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_left (𝕜 := ℝ) x' y)

public theorem continuousAt_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {x : Point d} (hx : ∀ y, (x, y) ∈ U) : ContinuousAt (fun x => average fun y => h (x, y)) x :=
  (hasFDerivAt_average hU hh hx).2.continuousAt

/-- The derivative of the average is the average of the slow derivative. -/
public theorem derivCoord_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {x : Point d} (hx : ∀ y, (x, y) ∈ U) (i : Fin d) :
    derivCoord i (fun x => average fun y => h (x, y)) x = average fun y => fderiv ℝ h (x, y) (basis i, 0) := by
  obtain ⟨hi, hd⟩ := hasFDerivAt_average hU hh hx
  rw [derivCoord, hd.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

/-! ## Periodicity of derivatives -/

/-- Derivatives of a function which is periodic in the phase near `x` are periodic in the phase. -/
public theorem periodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (Point d)}
    (hO : IsOpen O) {h : Point d × Point d → F} (hp : ∀ x ∈ O, Periodic fun y => h (x, y)) (v : Point d × Point d)
    {x : Point d} (hx : x ∈ O) : Periodic fun y => fderiv ℝ h (x, y) v := by
  intro y c
  have he : (fun z => h (z + (0, lattice c))) =ᶠ[𝓝 (x, y)] h := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hO.mem_nhds hx)] with z hz
    have := hp z.1 hz z.2 c
    simpa [Prod.add_def] using this
  have h1 := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h1
  have h2 := congrArg (fun L => L v) h1
  simpa [Prod.add_def] using h2

/-! ## The recursion -/

variable {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m}
  {ε : ℝ} {J : ℕ} {P : Patches d} {E : Fields d m P}

/-- The closed domain times all phases. -/
@[expose] public def closedSet (Ω : SmoothDomain d) : Set (Point d × Point d) := closure Ω.interior ×ˢ univ

public theorem smoothNear_coeff (hA : SmoothCoefficients A) (S : Set (Point d × Point d)) (i j : Fin d)
    (α β : Fin m) : SmoothNear S fun z => A z.2 i j α β :=
  smoothNear_of_contDiff ((hA.2 i j α β).comp contDiff_snd)

public theorem smoothNear_firstCell (hχ : IsCorrector A χ) {v : Field d m} (hv : SmoothNear (closure Ω.interior) v) :
    SmoothNear (closedSet Ω) (firstCell χ v) := by
  unfold firstCell
  refine SmoothNear.finset_sum _ fun k _ => SmoothNear.finset_sum _ fun β _ => ?_
  have h1 : SmoothNear (closure Ω.interior) fun x => derivCoord k v x β :=
    (hv.fderiv_apply (basis k)).clm_comp (PiLp.proj 2 (fun _ : Fin m => ℝ) β)
  have h2 : SmoothNear (closedSet Ω) fun z : Point d × Point d => derivCoord k v z.1 β :=
    h1.comp_mapsTo (smoothNear_of_contDiff contDiff_fst) fun z hz => hz.1
  have h3 : SmoothNear (closedSet Ω) fun z : Point d × Point d => χ k β z.2 :=
    smoothNear_of_contDiff ((hχ k β).1.comp contDiff_snd)
  exact h2.bilinear h3 (ContinuousLinearMap.lsmul ℝ ℝ)

public theorem smoothNear_K (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E) {n : ℕ} (hn : n ≤ J + 1) :
    SmoothNear (closedSet Ω) (E.K n) := by
  cases n with
  | zero => rw [hE.cell_start]; exact smoothNear_of_contDiff contDiff_const
  | succ j =>
    have hj : j ≤ J := by omega
    rw [show E.K (j + 1) = fun z => ε • (E.c j z + firstCell χ (E.v j) z) from funext (hE.next_cell j hj)]
    exact (smoothNear_add (hE.cell_smooth j hj).1 (smoothNear_firstCell hχ (hE.bulk_smooth j hj))).clm_comp
      (ε • ContinuousLinearMap.id ℝ (Value m))

public theorem smoothNear_Pc (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E)
    {j : ℕ} (hj : j ≤ J) (i : Fin d) : SmoothNear (closedSet Ω) (E.Pc j i) := by
  rw [show E.Pc j i = fun z => act (A z.2) (fun k => slowD k (E.K j) z + fastD k (E.c j) z) i from
    funext fun z => hE.cell_flux j hj z i]
  exact smoothNear_act (smoothNear_coeff hA _) (fun k =>
    smoothNear_add ((smoothNear_K hχ hE (by omega)).fderiv_apply (basis k, 0))
      ((hE.cell_smooth j hj).1.fderiv_apply (0, basis k))) i

public theorem smoothNear_F (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E)
    {j : ℕ} (hj : j ≤ J) (i : Fin d) : SmoothNear (closedSet Ω) (E.F j i) := by
  rw [show E.F j i = fun z => E.Pc j i z +
      act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i from
    funext fun z => hE.next_flux j hj z i]
  refine smoothNear_add (smoothNear_Pc hA hχ hE hj i) (smoothNear_act (smoothNear_coeff hA _) (fun k => ?_) i)
  refine smoothNear_add ?_ ((smoothNear_firstCell hχ (hE.bulk_smooth j hj)).fderiv_apply (0, basis k))
  exact ((hE.bulk_smooth j hj).fderiv_apply (basis k)).comp_mapsTo (smoothNear_of_contDiff contDiff_fst)
    fun z hz => hz.1

public theorem periodic_firstCell (hχ : IsCorrector A χ) (v : Field d m) (x : Point d) :
    Periodic fun y => firstCell χ v (x, y) := by
  intro y c
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ =>
    congrArg (derivCoord k v x β • ·) ((hχ k β).2.1 y c)

public theorem periodic_K (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E) {n : ℕ} (hn : n ≤ J + 1) :
    ∀ x ∈ Ω.interior, Periodic fun y => E.K n (x, y) := by
  intro x hx y c
  cases n with
  | zero => rw [hE.cell_start]; rfl
  | succ j =>
    have hj : j ≤ J := by omega
    change E.K (j + 1) (x, y + lattice c) = E.K (j + 1) (x, y)
    have h1 : firstCell χ (E.v j) (x, y + lattice c) = firstCell χ (E.v j) (x, y) :=
      periodic_firstCell hχ (E.v j) x y c
    have h2 : E.c j (x, y + lattice c) = E.c j (x, y) := ((hE.cell_smooth j hj).2 x (subset_closure hx)).1 y c
    rw [hE.next_cell j hj, hE.next_cell j hj, h1, h2]

public theorem periodic_Pc (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E)
    {j : ℕ} (hj : j ≤ J) (i : Fin d) : ∀ x ∈ Ω.interior, Periodic fun y => E.Pc j i (x, y) := by
  intro x hx y c
  have h1 : ∀ k, slowD k (E.K j) (x, y + lattice c) = slowD k (E.K j) (x, y) := fun k =>
    periodic_fderiv (Collar.isOpen_domain Ω) (periodic_K hχ hE (by omega)) (basis k, 0) hx y c
  have h2 : ∀ k, fastD k (E.c j) (x, y + lattice c) = fastD k (E.c j) (x, y) := fun k =>
    periodic_fderiv (Collar.isOpen_domain Ω) (fun x hx => ((hE.cell_smooth j hj).2 x (subset_closure hx)).1)
      (0, basis k) hx y c
  change E.Pc j i (x, y + lattice c) = E.Pc j i (x, y)
  rw [hE.cell_flux j hj, hE.cell_flux j hj]
  simp only [h1, h2, hA.1 y c]

public theorem periodic_F (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E)
    {j : ℕ} (hj : j ≤ J) (i : Fin d) : ∀ x ∈ Ω.interior, Periodic fun y => E.F j i (x, y) := by
  intro x hx y c
  have h2 : ∀ k, fastD k (firstCell χ (E.v j)) (x, y + lattice c) = fastD k (firstCell χ (E.v j)) (x, y) := fun k =>
    periodic_fderiv (Collar.isOpen_domain Ω) (fun x _ => periodic_firstCell hχ (E.v j) x) (0, basis k) hx y c
  change E.F j i (x, y + lattice c) = E.F j i (x, y)
  have h1 : E.Pc j i (x, y + lattice c) = E.Pc j i (x, y) := periodic_Pc hA hχ hE hj i x hx y c
  rw [hE.next_flux j hj, hE.next_flux j hj, h1]
  simp only [h2, hA.1 y c]

end BoundaryLayers.Stages
