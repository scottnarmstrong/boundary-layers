/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Slice
public import BoundaryLayers.Proofs.Regularity.Cone.Derivatives
public import BoundaryLayers.Proofs.Regularity.Series.CapInverse
public import BoundaryLayers.Defs.Regularity.Sphere

import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! Bounds for one cone of the series, as a function of the normal and of the phase. -/

open Set Filter
open scoped ContDiff Nat RealInnerProductSpace Topology

namespace BoundaryLayers.KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The tangential coordinates of a normal. -/
@[expose] public noncomputable def tang (e : Point D →ₗᵢ[ℝ] Point (D + 1)) : Point (D + 1) →L[ℝ] Point D :=
  e.toContinuousLinearMap.adjoint

public theorem norm_tang (e : Point D →ₗᵢ[ℝ] Point (D + 1)) : ‖tang e‖ ≤ 1 := by
  rw [tang, ContinuousLinearMap.adjoint.norm_map]
  exact e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => by
    rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]

/-- The cone as a function of the normal and of the phase. -/
@[expose] public noncomputable def term (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    (b : (ℝ × Point D) × Point (D + 1) → W) (z : Point (D + 1) × Point (D + 1)) : W :=
  capCone ν e (fun w => b (w, z.2)) z.1

/-- The set where the cone is smooth: away from its ray, in a neighborhood of the sphere. -/
@[expose] public def good (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) :
    Set (Point (D + 1) × Point (D + 1)) :=
  {z | 5 / 8 < ‖z.1‖ ∧ ‖z.1‖ < 3 / 2 ∧ (⟪ν, z.1⟫ < ‖z.1‖ / 2 ∨ tang e z.1 ≠ 0)}

variable {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
  {b : (ℝ × Point D) × Point (D + 1) → W} {β : ℕ → ℝ}

/-- What is used of one profile. -/
public structure Profile (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ b (polarDomain (Point D) ×ˢ univ)
  bound : ∀ j, ∀ z ∈ polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1))),
    ‖iteratedFDeriv ℝ j b z‖ ≤ β j
  support : ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → ∀ y, b (z, y) = 0

public theorem Profile.nonneg (hb : Profile b β) (hD : 0 < D) (k : ℕ) : 0 ≤ β k := by
  have hmem : (((1 : ℝ), EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)), (0 : Point (D + 1))) ∈
      polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1))) := by
    refine ⟨⟨show (0 : ℝ) < 1 by norm_num, ?_⟩, mem_univ _⟩
    simp only [mem_ofPred_eq, PiLp.norm_single, norm_one]
    norm_num
  exact (norm_nonneg _).trans (hb.bound k _ hmem)

public theorem isOpen_good : IsOpen (good ν e) := by
  have hn : Continuous fun z : Point (D + 1) × Point (D + 1) => ‖z.1‖ := by fun_prop
  refine (isOpen_lt continuous_const hn).inter ((isOpen_lt hn continuous_const).inter ?_)
  refine IsOpen.union (isOpen_lt (by fun_prop) (hn.div_const 2)) ?_
  exact isOpen_ne_fun (by fun_prop) continuous_const

public theorem isOpen_profileDomain :
    IsOpen (polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1)))) :=
  (isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))).prod isOpen_univ

private theorem coords_mem {u : Point D} (hu : u ≠ 0) :
    (‖u‖, ‖u‖⁻¹ • u) ∈ polarDomain (Point D) := by
  have h := Cone.polar_mem (E := Point D) one_pos hu
  simpa [Cone.polar] using h

/-- The squares of the two coordinates of a normal add up. -/
public theorem norm_sq_coords (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (n : Point (D + 1)) :
    ‖n‖ ^ 2 = ⟪ν, n⟫ ^ 2 + ‖tang e n‖ ^ 2 := by
  have h := Series.cap_coordinates hν he n
  have ho : ⟪⟪ν, n⟫ • ν, e (tang e n)⟫ = 0 := by rw [real_inner_smul_left, he, mul_zero]
  have h' := norm_add_sq_real (⟪ν, n⟫ • ν) (e (tang e n))
  rw [ho, mul_zero, add_zero, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs, e.norm_map] at h'
  rw [← h']
  exact congrArg (fun v => ‖v‖ ^ 2) h.symm

private noncomputable def base (b : (ℝ × Point D) × Point (D + 1) → W) (w : Point D × Point (D + 1)) : W :=
  ‖w.1‖ • b ((‖w.1‖, ‖w.1‖⁻¹ • w.1), w.2)

private theorem base_zero (hb : Profile b β) {w : Point D × Point (D + 1)} (hw : 1 / 2 ≤ ‖w.1‖) :
    base b w = 0 := by
  have h0 : w.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [base, hb.support _ (coords_mem h0) hw, smul_zero]

private theorem term_formula (z : Point (D + 1) × Point (D + 1)) (h : 0 < ⟪ν, z.1⟫) :
    term ν e b z = base b (tang e z.1, z.2) := by
  rw [term, capCone, ite_eq_left h]
  simp only [cone, sub_zero, base, tang]

private theorem term_zero (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (hb : Profile b β)
    {z : Point (D + 1) × Point (D + 1)} (h1 : 5 / 8 < ‖z.1‖) (h2 : ⟪ν, z.1⟫ < ‖z.1‖ / 2) :
    term ν e b z = 0 := by
  by_cases h : 0 < ⟪ν, z.1⟫
  · rw [term_formula z h]
    refine base_zero hb ?_
    change 1 / 2 ≤ ‖tang e z.1‖
    have hs := norm_sq_coords hν he z.1
    have h3 : ⟪ν, z.1⟫ ^ 2 ≤ (‖z.1‖ / 2) ^ 2 := pow_le_pow_left₀ h.le h2.le 2
    have h4 : (5 / 8 : ℝ) ^ 2 ≤ ‖z.1‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1.le 2
    have h5 : (1 / 2 : ℝ) ^ 2 ≤ ‖tang e z.1‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h5
  · rw [term, capCone, ite_eq_right h]

private theorem term_cases (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (hb : Profile b β)
    {z : Point (D + 1) × Point (D + 1)} (hz : z ∈ good ν e) :
    term ν e b =ᶠ[𝓝 z] (fun _ => 0) ∨
      (0 < ⟪ν, z.1⟫ ∧ tang e z.1 ≠ 0 ∧
        term ν e b =ᶠ[𝓝 z] fun x => base b (tang e x.1, x.2)) := by
  obtain ⟨h1, _, h3⟩ := hz
  have hn : Continuous fun x : Point (D + 1) × Point (D + 1) => ‖x.1‖ := by fun_prop
  by_cases h : ⟪ν, z.1⟫ < ‖z.1‖ / 2
  · left
    have ho : IsOpen {x : Point (D + 1) × Point (D + 1) | 5 / 8 < ‖x.1‖ ∧ ⟪ν, x.1⟫ < ‖x.1‖ / 2} :=
      (isOpen_lt continuous_const hn).inter (isOpen_lt (by fun_prop) (hn.div_const 2))
    filter_upwards [ho.mem_nhds ⟨h1, h⟩] with x hx
    exact term_zero hν he hb hx.1 hx.2
  · right
    have hpos : 0 < ⟪ν, z.1⟫ := by
      have := not_lt.mp h
      linarith
    refine ⟨hpos, h3.resolve_left h, ?_⟩
    have ho : IsOpen {x : Point (D + 1) × Point (D + 1) | 0 < ⟪ν, x.1⟫} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hpos] with x hx
    exact term_formula x hx

private noncomputable def coords (w : Point D × Point (D + 1)) : (ℝ × Point D) × Point (D + 1) :=
  (Cone.polar 1 w.1, w.2)

private noncomputable def radial (b : (ℝ × Point D) × Point (D + 1) → W) (z : (ℝ × Point D) × Point (D + 1)) : W :=
  z.1.1 • b z

private theorem base_eq (b : (ℝ × Point D) × Point (D + 1) → W) : base b = radial b ∘ coords := by
  funext w
  simp [base, radial, coords, Cone.polar]

private theorem isOpen_offAxis : IsOpen {w : Point D × Point (D + 1) | w.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

private theorem coords_smooth :
    ContDiffOn ℝ ∞ (coords (D := D)) {w | w.1 ≠ 0} :=
  ((Cone.polar_smooth (E := Point D) 1).comp contDiff_fst.contDiffOn
    fun _ h => h).prodMk contDiff_snd.contDiffOn

private theorem coords_maps :
    MapsTo (coords (D := D)) {w | w.1 ≠ 0} (polarDomain (Point D) ×ˢ univ) :=
  fun _ h => ⟨Cone.polar_mem one_pos h, mem_univ _⟩

private theorem base_smooth (hb : Profile b β) : ContDiffOn ℝ ∞ (base b) {w | w.1 ≠ 0} := by
  rw [base_eq]
  have h : ContDiffOn ℝ ∞ (radial b) (polarDomain (Point D) ×ˢ univ) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.smul hb.smooth
  exact h.comp coords_smooth coords_maps

/-- The cone is smooth off its ray. -/
public theorem term_smooth (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (hb : Profile b β) :
    ContDiffOn ℝ ∞ (term ν e b) (good ν e) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases term_cases hν he hb hz with h | ⟨_, h0, h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · refine ContDiffAt.congr_of_eventuallyEq ?_ h
    have hP : ContDiff ℝ ∞ fun x : Point (D + 1) × Point (D + 1) => (tang e x.1, x.2) := by fun_prop
    exact ((base_smooth hb).contDiffAt (isOpen_offAxis.mem_nhds h0)).comp z hP.contDiffAt

private theorem polar_bound (m : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ u : Point D, u ≠ 0 → ‖u‖ ≤ 1 →
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (Cone.polar 1) u‖ ≤ M * (‖u‖⁻¹) ^ i := by
  obtain ⟨M, hM, h⟩ := Cone.unit_bounds D m
  refine ⟨M, hM, fun u hu hu1 i hi => ?_⟩
  have ht : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let L : Point D →L[ℝ] Point D := ‖u‖⁻¹ • ContinuousLinearMap.id ℝ (Point D)
  have hxL : L u ∈ Cone.punctured (Point D) := smul_ne_zero (inv_ne_zero ht.ne') hu
  have hunit : ‖L u‖ = 1 := by
    change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
  have hL : ‖L‖ ≤ ‖u‖⁻¹ := by
    rw [show L = ‖u‖⁻¹ • ContinuousLinearMap.id ℝ (Point D) from rfl, norm_smul, norm_inv, norm_norm]
    exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le) ContinuousLinearMap.norm_id_le
  have he : (Cone.polar 1 : Point D → ℝ × Point D) = Cone.polar ‖u‖ ∘ L := by
    funext v
    change (1 * ‖v‖, ‖v‖⁻¹ • v) = (‖u‖ * ‖‖u‖⁻¹ • v‖, ‖‖u‖⁻¹ • v‖⁻¹ • ‖u‖⁻¹ • v)
    rw [norm_smul, norm_inv, norm_norm, one_mul, mul_inv_cancel_left₀ ht.ne', mul_inv, inv_inv,
      smul_smul, mul_right_comm, mul_inv_cancel₀ ht.ne', one_mul]
  rw [he]
  refine (Cone.norm_comp_linear L Cone.isOpen_punctured (Cone.polar_smooth ‖u‖) hxL i).trans ?_
  refine mul_le_mul ((Cone.radial_deriv_le ‖u‖ ⟨ht, hu1⟩ i hxL).trans (h _ hunit i hi))
    (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (by linarith)

private theorem snd_bound (i : ℕ) (hi : 1 ≤ i) (w : Point D × Point (D + 1)) :
    ‖iteratedFDeriv ℝ i (Prod.snd : Point D × Point (D + 1) → Point (D + 1)) w‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (Prod.snd : Point D × Point (D + 1) → Point (D + 1)) =
      fun _ => ContinuousLinearMap.snd ℝ (Point D) (Point (D + 1)) := funext fun _ => fderiv_snd
  rw [h]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_snd_le ℝ (Point D) (Point (D + 1))
  | succ j => rw [iteratedFDeriv_succ_const]; simp

private theorem coords_bound (m : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ w : Point D × Point (D + 1),
    w.1 ≠ 0 → ‖w.1‖ ≤ 1 → ∀ i, 1 ≤ i → i ≤ m →
      ‖iteratedFDeriv ℝ i coords w‖ ≤ (M * ‖w.1‖⁻¹) ^ i := by
  obtain ⟨M, hM, h⟩ := polar_bound (D := D) m
  refine ⟨M + 1, by linarith, fun w hw hw1 i hi him => ?_⟩
  have ht : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
  have hinv : 1 ≤ ‖w.1‖⁻¹ := (one_le_inv₀ ht).2 hw1
  let I₁ := ContinuousLinearMap.inl ℝ (ℝ × Point D) (Point (D + 1))
  let I₂ := ContinuousLinearMap.inr ℝ (ℝ × Point D) (Point (D + 1))
  let p : Point D × Point (D + 1) → ℝ × Point D := Cone.polar 1 ∘ ContinuousLinearMap.fst ℝ _ _
  have hp : ContDiffAt ℝ ∞ p w :=
    ((Cone.polar_smooth (E := Point D) 1).contDiffAt (Cone.isOpen_punctured.mem_nhds hw)).comp w
      contDiff_fst.contDiffAt
  have hs : ContDiffAt ℝ ∞ (Prod.snd : Point D × Point (D + 1) → Point (D + 1)) w :=
    contDiff_snd.contDiffAt
  have he : coords = fun x : Point D × Point (D + 1) => I₁ (p x) + I₂ x.2 := by
    funext x
    simp [coords, p, I₁, I₂]
  have h1 : ContDiffAt ℝ ∞ (fun x => I₁ (p x)) w := I₁.contDiff.contDiffAt.comp w hp
  have h2 : ContDiffAt ℝ ∞ (fun x : Point D × Point (D + 1) => I₂ x.2) w :=
    I₂.contDiff.contDiffAt.comp w hs
  rw [he, fun_iteratedFDeriv_add_apply (h1.of_le (mod_cast le_top)) (h2.of_le (mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖iteratedFDeriv ℝ i (fun x => I₁ (p x)) w‖ ≤ M * (‖w.1‖⁻¹) ^ i := by
    refine (I₁.norm_iteratedFDeriv_comp_left hp (mod_cast le_top)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ _ _)).trans ?_
    refine (Cone.norm_comp_linear _ Cone.isOpen_punctured (Cone.polar_smooth 1) hw i).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))).trans ?_
    exact h w.1 hw hw1 i him
  have b2 : ‖iteratedFDeriv ℝ i (fun x : Point D × Point (D + 1) => I₂ x.2) w‖ ≤ 1 := by
    refine (I₂.norm_iteratedFDeriv_comp_left hs (mod_cast le_top)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans (snd_bound i hi w)
  have h3 : 1 ≤ (‖w.1‖⁻¹) ^ i := one_le_pow₀ hinv
  calc
    _ ≤ (M + 1) * (‖w.1‖⁻¹) ^ i := by linarith
    _ ≤ (M + 1) ^ i * (‖w.1‖⁻¹) ^ i := by
      gcongr
      exact le_self_pow₀ (by linarith) (by omega)
    _ = _ := (mul_pow _ _ _).symm

private theorem radial_bound (hb : Profile b β) (m i : ℕ) (hi : i ≤ m)
    (z : (ℝ × Point D) × Point (D + 1)) (hz : z ∈ polarDomain (Point D) ×ˢ univ) (hz1 : |z.1.1| ≤ 1) :
    ‖iteratedFDeriv ℝ i (radial b) z‖ ≤ 2 ^ m * ∑ k ∈ Finset.range (m + 1), β k := by
  let p : (ℝ × Point D) × Point (D + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Point D)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hp : ‖p‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ _ _) (ContinuousLinearMap.norm_fst_le ℝ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hpk : ∀ k, ‖iteratedFDeriv ℝ k p z‖ ≤ 1 := by
    intro k
    match k with
    | 0 => simpa [p] using hz1
    | 1 =>
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, p.fderiv]
      exact hp
    | k + 2 =>
      rw [← norm_iteratedFDeriv_fderiv]
      have h : fderiv ℝ p = fun _ => p := funext fun _ => p.fderiv
      rw [h, iteratedFDeriv_succ_const]
      simp
  have hβ : ∀ k, 0 ≤ β k := fun k => (norm_nonneg _).trans (hb.bound k z hz)
  have h := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (f := p) (g := b)
    (s := polarDomain (Point D) ×ˢ univ) (n := i) (N := ∞) p.contDiff.contDiffOn hb.smooth
    isOpen_profileDomain.uniqueDiffOn hz (mod_cast le_top)
  have e1 : (fun y => p y • b y) = radial b := rfl
  rw [e1, iteratedFDerivWithin_of_isOpen i isOpen_profileDomain hz] at h
  refine h.trans ?_
  have hsum : 0 ≤ ∑ k ∈ Finset.range (m + 1), β k := Finset.sum_nonneg fun k _ => hβ k
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ∑ k ∈ Finset.range (m + 1), β k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [iteratedFDerivWithin_of_isOpen k isOpen_profileDomain hz,
        iteratedFDerivWithin_of_isOpen (i - k) isOpen_profileDomain hz]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · exact mul_le_of_le_one_right (by positivity) (hpk k)
      · exact (hb.bound _ z hz).trans (Finset.single_le_sum (fun k _ => hβ k)
          (Finset.mem_range.mpr (by omega)))
    _ = 2 ^ i * ∑ k ∈ Finset.range (m + 1), β k := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      gcongr
      norm_num

/-- All derivatives of the cone, in the normal and the phase, at a point whose tangential part has
size at least `τ` on the side of the cone. -/
public theorem term_bound (D m : ℕ) (hD : 0 < D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℝ W] (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 → (∀ y, ⟪ν, e y⟫ = 0) →
    Profile b β → ∀ z ∈ good ν e, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → (0 < ⟪ν, z.1⟫ → τ ≤ ‖tang e z.1‖) →
    ‖iteratedFDeriv ℝ m (term ν e b) z‖ ≤
      C * (∑ k ∈ Finset.range (m + 1), β k) * (τ⁻¹) ^ m := by
  obtain ⟨M, hM, hco⟩ := coords_bound (D := D) m
  refine ⟨m ! * 2 ^ m * M ^ m, by positivity, ?_⟩
  intro W _ _ ν e b β hν he hb z hz τ hτ hτ1 hfar
  have hβ := hb.nonneg hD
  have hsum : 0 ≤ ∑ k ∈ Finset.range (m + 1), β k := Finset.sum_nonneg fun k _ => hβ k
  have hright : 0 ≤ (m ! * 2 ^ m * M ^ m : ℝ) * (∑ k ∈ Finset.range (m + 1), β k) * (τ⁻¹) ^ m :=
    mul_nonneg (mul_nonneg (by positivity) hsum) (pow_nonneg (inv_nonneg.mpr hτ.le) _)
  have hzero : ∀ f : Point (D + 1) × Point (D + 1) → W, f =ᶠ[𝓝 z] (fun _ => 0) →
      iteratedFDeriv ℝ m f z = 0 := by
    intro f hf
    rw [(hf.iteratedFDeriv ℝ m).eq_of_nhds]
    cases m with
    | zero => ext; simp
    | succ m => rw [iteratedFDeriv_succ_const]; rfl
  rcases term_cases hν he hb hz with h | ⟨hpos, h0, h⟩
  · rwa [hzero _ h, norm_zero]
  let P : Point (D + 1) × Point (D + 1) →L[ℝ] Point D × Point (D + 1) :=
    (tang e).prodMap (ContinuousLinearMap.id ℝ (Point (D + 1)))
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    change ‖(tang e x.1, x.2)‖ ≤ ‖x‖
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le_max ?_ le_rfl
    exact ((tang e).le_of_opNorm_le (norm_tang e) x.1).trans_eq (one_mul _)
  have hfun : (fun x : Point (D + 1) × Point (D + 1) => base b (tang e x.1, x.2)) = base b ∘ P := rfl
  rw [hfun] at h
  have ht := hfar hpos
  have htpos : 0 < ‖tang e z.1‖ := norm_pos_iff.mpr h0
  by_cases hbig : 1 / 2 < ‖tang e z.1‖
  · have hev : term ν e b =ᶠ[𝓝 z] fun _ => 0 := by
      refine h.trans ?_
      have ho : IsOpen {x : Point (D + 1) × Point (D + 1) | 1 / 2 < ‖tang e x.1‖} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds hbig] with x hx
      exact base_zero hb (le_of_lt hx)
    rwa [hzero _ hev, norm_zero]
  have ht1 : ‖tang e z.1‖ ≤ 1 := by linarith
  have hPz : (P z).1 ≠ 0 := h0
  rw [(h.iteratedFDeriv ℝ m).eq_of_nhds]
  have hcomp := Cone.norm_comp_linear P isOpen_offAxis (base_smooth hb) (x := z) hPz m
  refine hcomp.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hP)).trans ?_)
  have hmem := coords_maps (D := D) hPz
  have hg : ContDiffOn ℝ ∞ (radial b) (polarDomain (Point D) ×ˢ univ) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.smul hb.smooth
  have hc := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := radial b) (f := coords (D := D))
    (s := {w | w.1 ≠ 0}) (t := polarDomain (Point D) ×ˢ univ) (n := m) (N := ∞) (x := P z)
    (C := 2 ^ m * ∑ k ∈ Finset.range (m + 1), β k) (D := M * ‖(P z).1‖⁻¹)
    hg coords_smooth (mod_cast le_top) isOpen_profileDomain.uniqueDiffOn
    isOpen_offAxis.uniqueDiffOn coords_maps hPz
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_profileDomain hmem]
      refine radial_bound hb m i hi _ hmem ?_
      change |1 * ‖tang e z.1‖| ≤ 1
      rw [one_mul, abs_norm]
      exact ht1)
    (fun i hi him => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_offAxis hPz]
      exact hco (P z) hPz ht1 i hi him)
  rw [iteratedFDerivWithin_of_isOpen m isOpen_offAxis hPz, ← base_eq] at hc
  refine hc.trans ?_
  have hinv : ‖(P z).1‖⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ ht
  have h0inv : 0 ≤ ‖(P z).1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  calc
    _ ≤ (m ! : ℝ) * (2 ^ m * ∑ k ∈ Finset.range (m + 1), β k) * (M * τ⁻¹) ^ m := by
      have h2 : 0 ≤ (m ! : ℝ) * (2 ^ m * ∑ k ∈ Finset.range (m + 1), β k) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) hsum)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by linarith) h0inv)
        (mul_le_mul_of_nonneg_left hinv (by linarith)) m) h2
    _ = _ := by rw [mul_pow]; ring

/-- At a fixed phase the profile is a cone profile. -/
public theorem Profile.coneProfile (hb : Profile b β) (y : Point (D + 1)) :
    ConeProfile β (fun w => b (w, y)) := by
  have ho : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hmaps : MapsTo (fun w : ℝ × Point D => (w, y)) (polarDomain (Point D))
      (polarDomain (Point D) ×ˢ univ) := fun w hw => ⟨hw, mem_univ _⟩
  refine ⟨hb.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps, fun j w hw => ?_,
    fun w hw h1 => hb.support w hw (by linarith) y⟩
  let L := ContinuousLinearMap.inl ℝ (ℝ × Point D) (Point (D + 1))
  let b' : (ℝ × Point D) × Point (D + 1) → W := fun x => b ((0, y) + x)
  let Ω' : Set ((ℝ × Point D) × Point (D + 1)) :=
    (fun x => (0, y) + x) ⁻¹' (polarDomain (Point D) ×ˢ univ)
  have hΩ' : IsOpen Ω' := isOpen_profileDomain.preimage (by fun_prop)
  have hb' : ContDiffOn ℝ ∞ b' Ω' :=
    hb.smooth.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hL : IsOpen (L ⁻¹' Ω') := hΩ'.preimage L.continuous
  have he : (0, y) + L w = (w, y) := by simp [L]
  have htm : L w ∈ Ω' := by
    change (0, y) + L w ∈ polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1)))
    rw [he]
    exact hmaps hw
  have h := L.iteratedFDerivWithin_comp_right (f := b') (s := Ω') hb' hΩ'.uniqueDiffOn
    hL.uniqueDiffOn (x := w) htm (i := j) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hL (show w ∈ L ⁻¹' Ω' from htm),
    iteratedFDerivWithin_of_isOpen j hΩ' htm] at h
  have hc : (fun x => b (x, y)) = b' ∘ L := by
    funext x
    simp [b', L]
  rw [hc, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : (∏ _ : Fin j, ‖L‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ _ _)
  refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
  rw [show b' = fun x => b ((0, y) + x) from rfl, iteratedFDeriv_comp_add_left, he]
  exact hb.bound j _ (hmaps hw)

/-- The derivatives in the normal at a fixed phase, with the sharp power of the distance. -/
public theorem term_normal_bound (D m : ℕ) (hD : 0 < D) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (ν : Point (D + 1))
    (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 →
    (∀ y, ⟪ν, e y⟫ = 0) → Profile b β → ∀ n y : Point (D + 1), (n, y) ∈ good ν e → ∀ τ : ℝ, 0 < τ →
    (0 < ⟪ν, n⟫ → τ ≤ ‖tang e n‖) →
    ‖iteratedFDeriv ℝ m (fun x => term ν e b (x, y)) n‖ ≤
      C * (∑ k ∈ Finset.range (m + 1), β k) * (τ ^ (m - 1))⁻¹ := by
  obtain ⟨C, hC, h⟩ := RegConeDerivatives.proof D m hD
  refine ⟨C, hC.le, ?_⟩
  intro W _ _ ν e b β hν he hb n y hz τ hτ hfar
  have hsum : 0 ≤ ∑ k ∈ Finset.range (m + 1), β k := Finset.sum_nonneg fun k _ => hb.nonneg hD k
  have hcont : Tendsto (fun x : Point (D + 1) => (x, y)) (𝓝 n) (𝓝 (n, y)) :=
    (continuous_id.prodMk continuous_const).tendsto n
  rcases term_cases hν he hb hz with h0 | ⟨hpos, h0, _⟩
  · have hev : (fun x => term ν e b (x, y)) =ᶠ[𝓝 n] fun _ => 0 := h0.comp_tendsto hcont
    have hz0 : iteratedFDeriv ℝ m (fun x => term ν e b (x, y)) n = 0 := by
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [iteratedFDeriv_succ_const]
      rfl
    rw [hz0, norm_zero]
    exact mul_nonneg (mul_nonneg hC.le hsum) (inv_nonneg.mpr (pow_nonneg hτ.le _))
  · have hev : (fun x => term ν e b (x, y)) =ᶠ[𝓝 n] (cone 0 (fun w => b (w, y))) ∘ tang e := by
      have ho : IsOpen {x : Point (D + 1) | 0 < ⟪ν, x⟫} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds hpos] with x hx
      rw [term_formula (x, y) hx]
      simp [base, cone]
    obtain ⟨hs, hbound, _⟩ := h W 0 β (fun w => b (w, y)) (hb.coneProfile y)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    have hmem : tang e n ∈ ({0}ᶜ : Set (Point D)) := h0
    refine (Cone.norm_comp_linear (tang e) isOpen_compl_singleton hs (x := n) hmem m).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_tang e))).trans ?_
    refine (hbound _ h0).trans ?_
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hsum)
    have h1 : (1 : ℤ) - (m : ℤ) = -((m - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hτ _) (pow_le_pow_left₀ hτ.le (hfar hpos) _)

/-- One cone is Lipschitz on the sphere. -/
public theorem term_lipschitz (D : ℕ) (hD : 0 < D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (ν : Point (D + 1))
    (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 →
    (∀ y, ⟪ν, e y⟫ = 0) → Profile b β → ∀ n n' y : Point (D + 1), ‖n‖ = 1 → ‖n'‖ = 1 →
    ‖term ν e b (n, y) - term ν e b (n', y)‖ ≤ C * (β 0 + β 1) * ‖n - n'‖ := by
  obtain ⟨C, hC, h⟩ := RegConeDerivatives.proof D 1 hD
  refine ⟨C + 2, by linarith, ?_⟩
  intro W _ _ ν e b β hν he hb n n' y hn hn'
  have h0 := hb.nonneg hD 0
  have h1 := hb.nonneg hD 1
  obtain ⟨_, _, hlip⟩ := h W 0 β (fun w => b (w, y)) (hb.coneProfile y)
  have hform : ∀ x : Point (D + 1), 0 < ⟪ν, x⟫ →
      term ν e b (x, y) = cone 0 (fun w => b (w, y)) (tang e x) := fun x hx => by
    rw [term_formula (x, y) hx]
    simp [base, cone]
  have hoff : ∀ x : Point (D + 1), ¬ 0 < ⟪ν, x⟫ → term ν e b (x, y) = 0 := fun x hx => by
    rw [term, capCone, ite_eq_right hx]
  have hcross : ∀ x x' : Point (D + 1), ‖x‖ = 1 → 0 < ⟪ν, x⟫ → ¬ 0 < ⟪ν, x'⟫ →
      ‖term ν e b (x, y)‖ ≤ β 0 * ‖x - x'‖ := by
    intro x x' hx hpos hneg
    by_cases hbig : 1 / 2 ≤ ‖tang e x‖
    · rw [term_formula (x, y) hpos, base_zero hb (w := (tang e x, y)) hbig, norm_zero]
      positivity
    have hs := norm_sq_coords hν he x
    rw [hx, one_pow] at hs
    have h2 : 1 / 2 ≤ ⟪ν, x⟫ := by
      have h3 : ‖tang e x‖ ^ 2 ≤ (1 / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (not_le.mp hbig).le 2
      have h4 : (1 / 2 : ℝ) ^ 2 ≤ ⟪ν, x⟫ ^ 2 := by nlinarith
      exact (sq_le_sq₀ (by norm_num) hpos.le).mp h4
    have h5 : ⟪ν, x⟫ - ⟪ν, x'⟫ ≤ ‖x - x'‖ := by
      rw [← inner_sub_right]
      have := real_inner_le_norm ν (x - x')
      rwa [hν, one_mul] at this
    have h6 : 1 / 2 ≤ ‖x - x'‖ := by linarith [not_lt.mp hneg]
    have h7 : ‖term ν e b (x, y)‖ ≤ β 0 * ‖tang e x‖ := by
      rw [hform x hpos]
      have := Cone.cone_norm_le 0 (tang e x) (hb.coneProfile y)
      rwa [sub_zero] at this
    exact h7.trans (mul_le_mul_of_nonneg_left (by linarith [not_le.mp hbig]) h0)
  have hβ : β 0 * ‖n - n'‖ ≤ (C + 2) * (β 0 + β 1) * ‖n - n'‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [mul_nonneg hC.le (add_nonneg h0 h1)]
  by_cases hp : 0 < ⟪ν, n⟫
  · by_cases hp' : 0 < ⟪ν, n'⟫
    · rw [hform n hp, hform n' hp']
      refine (hlip _ _).trans ?_
      have h2 : ‖tang e n - tang e n'‖ ≤ ‖n - n'‖ := by
        rw [← map_sub]
        exact ((tang e).le_of_opNorm_le (norm_tang e) _).trans_eq (one_mul _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg h0 h1)) h2
        (norm_nonneg _) (mul_nonneg (by linarith) (add_nonneg h0 h1))
    · rw [hoff n' hp', sub_zero]
      exact (hcross n n' hn hp hp').trans hβ
  · rw [hoff n hp, zero_sub, norm_neg]
    by_cases hp' : 0 < ⟪ν, n'⟫
    · refine (hcross n' n hn' hp' hp).trans ?_
      rwa [norm_sub_rev]
    · rw [hoff n' hp', norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (add_nonneg h0 h1)) (norm_nonneg _)

end BoundaryLayers.KernelExpansion
