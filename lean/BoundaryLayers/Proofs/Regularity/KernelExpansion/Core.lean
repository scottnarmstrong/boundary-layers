/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
public import BoundaryLayers.Defs.Regularity.Kernel
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
public import BoundaryLayers.Proofs.Regularity.Series.SmoothSum
public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! The sum of the cones which stay away from a normal has a Taylor expansion there. -/

open Set Filter
open scoped ContDiff Nat RealInnerProductSpace Topology

namespace BoundaryLayers.KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One term of the series: a Taylor bound with the distance `ρ` to its singularity. -/
private theorem one_term {Φ : Point (D + 1) → W} {Ω : Set (Point (D + 1))} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (n₀ n : Point (D + 1)) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hball : ∀ x, ‖x - n₀‖ ≤ ρ / 4 → x ∈ Ω) (l : ℕ)
    (h1 : ∀ x, ‖x - n₀‖ ≤ ρ / 4 → ‖iteratedFDeriv ℝ (l + 1) Φ x‖ ≤ M * (ρ ^ l)⁻¹)
    (h2 : ∀ i ≤ l, ‖iteratedFDeriv ℝ i Φ n₀‖ ≤ M * (ρ ^ (i - 1))⁻¹)
    (h3 : ‖Φ n - Φ n₀‖ ≤ M * ‖n - n₀‖) :
    ‖Φ n - ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i Φ n₀ (fun _ => n - n₀)‖ ≤
      (l + 1) * 4 ^ l * M * (ρ ^ l)⁻¹ * ‖n - n₀‖ ^ (l + 1) := by
  have h4 : (1 : ℝ) ≤ (l + 1) * 4 ^ l :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg l))
      (one_le_pow₀ (by norm_num))
  have hrl : 0 ≤ (ρ ^ l)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le _)
  by_cases hr : ‖n - n₀‖ ≤ ρ / 4
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖n₀ + t • (n - n₀) - n₀‖ ≤ ρ / 4 := by
      intro t ht
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hr
    have h := taylor_segment hΩ hΦ n₀ (n - n₀) (fun t ht => hball _ (hseg t ht)) l
      (M := M * (ρ ^ l)⁻¹) (fun t ht => h1 _ (hseg t ht))
    rw [add_sub_cancel] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _))
    rw [mul_assoc (_ * _) M]
    exact le_mul_of_one_le_left (mul_nonneg hM hrl) h4
  · set r := ‖n - n₀‖ with hrdef
    have hr0 : 0 ≤ r := norm_nonneg _
    have hq : 1 ≤ 4 * r / ρ := by
      rw [one_le_div hρ]
      linarith [not_le.mp hr]
    set E := M * r * (4 * r / ρ) ^ l with hE
    have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg hM hr0) (pow_nonneg (by linarith) _)
    have hfirst : ‖Φ n - Φ n₀‖ ≤ E :=
      h3.trans (le_mul_of_one_le_right (mul_nonneg hM hr0) (one_le_pow₀ hq))
    have hterm : ∀ i ∈ Finset.range l,
        ‖((i + 1) ! : ℝ)⁻¹ • iteratedFDeriv ℝ (i + 1) Φ n₀ (fun _ => n - n₀)‖ ≤ E := by
      intro i hi
      have hil : i < l := Finset.mem_range.mp hi
      have hf : ‖(((i + 1) ! : ℝ))⁻¹‖ ≤ 1 := by
        rw [norm_inv, Real.norm_natCast]
        exact inv_le_one_of_one_le₀ (mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hf).trans ?_
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin, ← hrdef]
      have h := h2 (i + 1) hil
      rw [Nat.add_sub_cancel] at h
      refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr0 _)).trans ?_
      have e1 : M * (ρ ^ i)⁻¹ * r ^ (i + 1) = M * r * (r / ρ) ^ i := by
        rw [div_pow, pow_succ]
        ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hr0)
      refine (pow_le_pow_left₀ (div_nonneg hr0 hρ.le) ?_ i).trans (pow_le_pow_right₀ hq hil.le)
      exact div_le_div_of_nonneg_right (by linarith) hρ.le
    have hsplit : Φ n - ∑ i ∈ Finset.range (l + 1),
          (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i Φ n₀ (fun _ => n - n₀) =
        (Φ n - Φ n₀) - ∑ i ∈ Finset.range l,
          ((i + 1) ! : ℝ)⁻¹ • iteratedFDeriv ℝ (i + 1) Φ n₀ (fun _ => n - n₀) := by
      rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedFDeriv_zero_apply]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add hfirst (norm_sum_le_of_le _ hterm)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_of_eq ?_
    rw [hE, div_pow, mul_pow, pow_succ]
    ring

/-- Points near a unit normal at distance `ρ` from the ray of a cone. -/
private theorem near_good {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) {n₀ n y : Point (D + 1)} (hn₀ : ‖n₀‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hfar : ρ ≤ ‖n₀ - ν‖) (hn : ‖n - n₀‖ ≤ ρ / 4) :
    (n, y) ∈ good ν e ∧ (0 < ⟪ν, n⟫ → ρ / 4 ≤ ‖tang e n‖) := by
  have hnorm := abs_norm_sub_norm_le n n₀
  rw [hn₀] at hnorm
  have h1 := (abs_le.mp hnorm).1
  have h2 := (abs_le.mp hnorm).2
  have h34 : 3 / 4 ≤ ‖n‖ := by linarith
  have h54 : ‖n‖ ≤ 5 / 4 := by linarith
  have key : 0 < ⟪ν, n⟫ → ρ / 4 ≤ ‖tang e n‖ := by
    intro hpos
    have hdist : ρ / 2 ≤ ‖n - ‖n‖ • ν‖ := by
      have h3 : ‖‖n‖ • ν - ν‖ ≤ ρ / 4 := by
        have h4 : ‖n‖ • ν - ν = (‖n‖ - 1) • ν := by rw [sub_smul, one_smul]
        rw [h4, norm_smul, hν, mul_one, Real.norm_eq_abs]
        exact hnorm.trans hn
      have h5 : n₀ - ν = (n₀ - n) + (n - ‖n‖ • ν) + (‖n‖ • ν - ν) := by abel
      have h6 := norm_add₃_le (a := n₀ - n) (b := n - ‖n‖ • ν) (c := ‖n‖ • ν - ν)
      rw [← h5, norm_sub_rev n₀ n] at h6
      linarith
    have hsq : ‖n - ‖n‖ • ν‖ ^ 2 = 2 * ‖n‖ * (‖n‖ - ⟪ν, n⟫) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hν,
        real_inner_smul_right, real_inner_comm]
      ring
    have hs := norm_sq_coords hν he n
    have hle : ⟪ν, n⟫ ≤ ‖n‖ := by
      have := real_inner_le_norm ν n
      rwa [hν, one_mul] at this
    have h7 : (ρ / 2) ^ 2 ≤ ‖n - ‖n‖ • ν‖ ^ 2 := pow_le_pow_left₀ (by linarith) hdist 2
    have h8 : (ρ / 4) ^ 2 ≤ ‖tang e n‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hpos.le]
    exact (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp h8
  refine ⟨⟨by change 5 / 8 < ‖n‖; linarith, by change ‖n‖ < 3 / 2; linarith, ?_⟩, key⟩
  change ⟪ν, n⟫ < ‖n‖ / 2 ∨ tang e n ≠ 0
  by_cases h : ⟪ν, n⟫ < ‖n‖ / 2
  · exact Or.inl h
  · refine Or.inr (norm_pos_iff.mp ?_)
    have hpos : 0 < ⟪ν, n⟫ := by linarith [not_lt.mp h]
    exact lt_of_lt_of_le (by linarith) (key hpos)

/-- The derivatives in the normal of a function of both variables with bounded derivatives. -/
private theorem slice_norm {F : Point (D + 1) × Point (D + 1) → W}
    {Ω : Set (Point (D + 1) × Point (D + 1))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (x y : Point (D + 1)) (h : (x, y) ∈ Ω) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => F (z, y)) x‖ ≤ ‖iteratedFDeriv ℝ i F (x, y)‖ := by
  rw [slice_eq hΩ hF x y h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ _ _)

/-- The primitive directions which satisfy `P`. -/
public abbrev Index (D : ℕ) (P : (Fin (D + 1) → ℤ) → Prop) :=
  {μ : Fin (D + 1) → ℤ // PrimitiveVector μ ∧ P μ}

/-- The inverse power of the height used for all sums. -/
private noncomputable def major (D : ℕ) (μ : Fin (D + 1) → ℤ) : ℝ := (‖lattice μ‖ ^ (D + 1 + 2))⁻¹

private theorem major_nonneg (μ : Fin (D + 1) → ℤ) : 0 ≤ major D μ :=
  inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)

private theorem major_summable_all (D : ℕ) :
    Summable (fun μ : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} => major D μ.1) := by
  unfold major
  exact LocalForm.summable_height (D + 1)

private theorem summable_sub {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {p q : ι → Prop}
    (w : ι → E) (hqp : ∀ i, q i → p i) (h : Summable fun i : {i // p i} => w i.1) :
    Summable (fun i : {i // q i} => w i.1) := by
  let f : {i // q i} → {i // p i} := fun i => ⟨i.1, hqp _ i.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun z : {i // p i} => z.1) hab)
  exact h.comp_injective hf

private theorem summable_restrict {ι : Type*} {p q : ι → Prop} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hqp : ∀ i, q i → p i) (h : Summable fun i : {i // p i} => w i.1) :
    Summable (fun i : {i // q i} => w i.1) ∧
      ∑' i : {i // q i}, w i.1 ≤ ∑' i : {i // p i}, w i.1 := by
  let f : {i // q i} → {i // p i} := fun i => ⟨i.1, hqp _ i.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun z : {i // p i} => z.1) hab)
  have h' : Summable (fun i : {i // q i} => w i.1) := h.comp_injective hf
  exact ⟨h', Summable.tsum_le_tsum_of_inj f hf (fun c _ => hw _) (fun _ => le_rfl) h' h⟩

private theorem major_summable (P : (Fin (D + 1) → ℤ) → Prop) :
    Summable (fun μ : Index D P => major D μ.1) ∧
      ∑' μ : Index D P, major D μ.1 ≤
        ∑' μ : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ}, major D μ.1 :=
  summable_restrict (p := PrimitiveVector) (q := fun μ => PrimitiveVector μ ∧ P μ) (major D)
    major_nonneg (fun _ h => h.1) (major_summable_all D)

/-- The Taylor expansion of the sum of the smooth part and of the cones whose direction is at distance
at least `d N^(-s)` from the normal `n₀`. -/
public theorem core (D : ℕ) (C : ℕ → ℕ → ℝ) (hD : 1 ≤ D) (s : ℕ) : ∃ A : ℕ → ℝ, (∀ l, 0 ≤ A l) ∧
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) × Point (D + 1) → W)
    (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W) (K : Point (D + 1) → Point (D + 1) → W),
    IsFrame e → KernelSeries C e K₀ B K → ∀ (n₀ : Point (D + 1)) (d : ℝ)
    (P : (Fin (D + 1) → ℤ) → Prop), ‖n₀‖ = 1 → 0 < d → d ≤ 1 →
    (∀ μ, PrimitiveVector μ → P μ → d * (‖lattice μ‖ ^ s)⁻¹ ≤ ‖n₀ - direction μ‖) →
    ∃ T : (i : ℕ) → Point (D + 1) → Point (D + 1) [×i]→L[ℝ] W,
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, Periodic (T i)) ∧
      (∀ i l, i ≤ l → ∀ y, ‖T i y‖ ≤ A l / d ^ l) ∧
      (∀ n y, ‖n‖ = 1 → Summable fun μ : Index D P => term (direction μ.1) (e μ.1) (B μ.1) (n, y)) ∧
      ∀ l n y, ‖n‖ = 1 →
        ‖(K₀ (n, y) + ∑' μ : Index D P, term (direction μ.1) (e μ.1) (B μ.1) (n, y)) -
            ∑ i ∈ Finset.range (l + 1), T i y (fun _ => n - n₀)‖ ≤
          A l / d ^ l * ‖n - n₀‖ ^ (l + 1) := by
  have hD0 : 0 < D := hD
  obtain ⟨Cj, hCj0, hCj⟩ :
      ∃ Cj : ℕ → ℝ, (∀ m, 0 ≤ Cj m) ∧ ∀ m, ∀ (W : Type) [NormedAddCommGroup W]
        [NormedSpace ℝ W] (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
        (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 → (∀ y, ⟪ν, e y⟫ = 0) →
        Profile b β → ∀ z ∈ good ν e, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → (0 < ⟪ν, z.1⟫ → τ ≤ ‖tang e z.1‖) →
        ‖iteratedFDeriv ℝ m (term ν e b) z‖ ≤
          Cj m * (∑ k ∈ Finset.range (m + 1), β k) * (τ⁻¹) ^ m := by
    choose f hf using fun m => term_bound D m hD0
    exact ⟨f, fun m => (hf m).1, fun m => (hf m).2⟩
  obtain ⟨Cn, hCn0, hCn⟩ :
      ∃ Cn : ℕ → ℝ, (∀ m, 0 ≤ Cn m) ∧ ∀ m, 1 ≤ m → ∀ (W : Type) [NormedAddCommGroup W]
        [NormedSpace ℝ W] (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
        (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 → (∀ y, ⟪ν, e y⟫ = 0) →
        Profile b β → ∀ n y : Point (D + 1), (n, y) ∈ good ν e → ∀ τ : ℝ, 0 < τ →
        (0 < ⟪ν, n⟫ → τ ≤ ‖tang e n‖) →
        ‖iteratedFDeriv ℝ m (fun x => term ν e b (x, y)) n‖ ≤
          Cn m * (∑ k ∈ Finset.range (m + 1), β k) * (τ ^ (m - 1))⁻¹ := by
    choose f hf using fun m => term_normal_bound D (m + 1) hD0 (Nat.le_add_left 1 m)
    refine ⟨fun m => f (m - 1), fun m => (hf _).1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact (hf k).2
  obtain ⟨CL, hCL0, hCL⟩ := term_lipschitz D hD0
  let N : ℕ → ℕ := fun m => s * m + (D + 1 + 2)
  let b : ℕ → ℕ → ℝ := fun m p => ∑ k ∈ Finset.range (p + 1), |C k (N m)|
  have hb0 : ∀ m p, 0 ≤ b m p := fun m p => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q : ℕ → ℝ := fun l => CL + Cj 0 + ∑ i ∈ Finset.range (l + 2), Cn i * 4 ^ i
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => add_nonneg (add_nonneg hCL0 (hCj0 0))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hCn0 i) (by positivity))
  let S : ℝ := ∑' μ : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ}, major D μ.1
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => major_nonneg _
  let Z : ℕ → ℝ := fun l => 8 * |C 0 0| + ∑ i ∈ Finset.range (l + 2), |C i 0|
  have hZ0 : ∀ l, 0 ≤ Z l := fun l => add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let A : ℕ → ℝ := fun l => (l + 1) * 4 ^ l * (Z l + Q l * b l (l + 1) * S)
  have hA0 : ∀ l, 0 ≤ A l := fun l => mul_nonneg (by positivity)
    (add_nonneg (hZ0 l) (mul_nonneg (mul_nonneg (hQ0 l) (hb0 _ _)) hS0))
  refine ⟨A, hA0, ?_⟩
  intro W _ _ _ e K₀ B K hfr hK n₀ d P hn₀ hd hd1 hsep
  have hN : ∀ μ : Index D P, 1 ≤ ‖lattice μ.1‖ := fun μ => Interpolation.one_le_norm_lattice μ.2.1.1
  have hν : ∀ μ : Index D P, ‖direction μ.1‖ = 1 := fun μ => Series.norm_direction μ.2.1
  let ρ : Index D P → ℝ := fun μ => d * (‖lattice μ.1‖ ^ s)⁻¹
  have hρ : ∀ μ, 0 < ρ μ := fun μ =>
    mul_pos hd (inv_pos.mpr (pow_pos (by linarith [hN μ]) _))
  have hρ1 : ∀ μ, ρ μ ≤ 1 := fun μ =>
    (mul_le_of_le_one_right hd.le (inv_le_one_of_one_le₀ (one_le_pow₀ (hN μ)))).trans hd1
  have hfar : ∀ μ : Index D P, ρ μ ≤ ‖n₀ - direction μ.1‖ := fun μ => hsep μ.1 μ.2.1 μ.2.2
  let β : ℕ → Index D P → ℕ → ℝ := fun m μ k => |C k (N m)| * (‖lattice μ.1‖ ^ N m)⁻¹
  have hprof : ∀ m μ, Profile (B μ.1) (β m μ) := fun m μ =>
    ⟨hK.profile _ μ.2.1, fun j z hz => (hK.profile_bound _ μ.2.1 j (N m) z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _)
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))), hK.support _ μ.2.1⟩
  have hβ : ∀ m μ p, ∑ k ∈ Finset.range (p + 1), β m μ k = b m p * (‖lattice μ.1‖ ^ N m)⁻¹ :=
    fun m μ p => by rw [Finset.sum_mul]
  have hcancel : ∀ (m p : ℕ) (μ : Index D P), p ≤ m →
      (‖lattice μ.1‖ ^ N m)⁻¹ * (ρ μ ^ p)⁻¹ ≤ major D μ.1 * (d ^ p)⁻¹ := by
    intro m p μ hp
    have h0 : 0 < ‖lattice μ.1‖ := by linarith [hN μ]
    have h1 : (ρ μ ^ p)⁻¹ = ‖lattice μ.1‖ ^ (s * p) * (d ^ p)⁻¹ := by
      simp only [ρ, mul_pow, mul_inv, inv_pow, inv_inv, ← pow_mul]
      ring
    have h2 : (‖lattice μ.1‖ ^ N m)⁻¹ * ‖lattice μ.1‖ ^ (s * p) ≤ major D μ.1 := by
      have h3 : ‖lattice μ.1‖ ^ (s * p) ≤ ‖lattice μ.1‖ ^ (s * m) :=
        pow_le_pow_right₀ (hN μ) (Nat.mul_le_mul_left _ hp)
      refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (pow_nonneg h0.le _))).trans_eq ?_
      simp only [N, major, pow_add, mul_inv]
      rw [mul_comm (‖lattice μ.1‖ ^ (s * m))⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0.ne'),
        mul_one]
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (pow_nonneg hd.le _))
  -- the cones
  let tm : Index D P → Point (D + 1) × Point (D + 1) → W := fun μ =>
    term (direction μ.1) (e μ.1) (B μ.1)
  have hgood : ∀ (μ : Index D P) (x y : Point (D + 1)), ‖x - n₀‖ ≤ ρ μ / 4 →
      (x, y) ∈ good (direction μ.1) (e μ.1) ∧
        (0 < ⟪direction μ.1, x⟫ → ρ μ / 4 ≤ ‖tang (e μ.1) x‖) := fun μ x y hx =>
    near_good (hν μ) (hfr μ.1) hn₀ (hρ μ) (hρ1 μ) (hfar μ) hx
  have hgood0 : ∀ (μ : Index D P) (y : Point (D + 1)), (n₀, y) ∈ good (direction μ.1) (e μ.1) :=
    fun μ y => (hgood μ n₀ y (by rw [sub_self, norm_zero]; linarith [hρ μ])).1
  have hsm : ∀ (μ : Index D P), ContDiffOn ℝ ∞ (tm μ) (good (direction μ.1) (e μ.1)) := fun μ =>
    term_smooth (hν μ) (hfr μ.1) (hprof 0 μ)
  -- derivatives in the normal
  have hder : ∀ (l i : ℕ), i ≤ l + 1 → ∀ (μ : Index D P) (x y : Point (D + 1)),
      ‖x - n₀‖ ≤ ρ μ / 4 → ‖iteratedFDeriv ℝ i (fun z => tm μ (z, y)) x‖ ≤
        Q l * b l (l + 1) * (‖lattice μ.1‖ ^ N l)⁻¹ * (ρ μ ^ (i - 1))⁻¹ := by
    intro l i hi μ x y hx
    have hg := hgood μ x y hx
    have hw : 0 ≤ (‖lattice μ.1‖ ^ N l)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
    have hbi : b l i ≤ b l (l + 1) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
    have hρi : 0 ≤ (ρ μ ^ (i - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (hρ μ).le _)
    have hsum : 0 ≤ ∑ i ∈ Finset.range (l + 2), Cn i * 4 ^ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hCn0 i) (by positivity)
    by_cases h0 : i = 0
    · subst h0
      have h := hCj 0 W (direction μ.1) (e μ.1) (B μ.1) (β l μ) (hν μ) (hfr μ.1) (hprof l μ)
        (x, y) hg.1 (ρ μ / 4) (by linarith [hρ μ]) (by linarith [hρ1 μ]) hg.2
      rw [norm_iteratedFDeriv_zero] at h ⊢
      rw [hβ, pow_zero, mul_one] at h
      rw [Nat.zero_sub, pow_zero, inv_one, mul_one]
      refine h.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hbi (hb0 _ _) (hQ0 l)) hw
      simp only [Q]
      linarith
    · have h := hCn i (Nat.one_le_iff_ne_zero.2 h0) W (direction μ.1) (e μ.1) (B μ.1) (β l μ) (hν μ)
        (hfr μ.1) (hprof l μ) x y hg.1 (ρ μ / 4) (by linarith [hρ μ]) hg.2
      rw [hβ] at h
      refine h.trans ?_
      have h4 : ((ρ μ / 4) ^ (i - 1))⁻¹ = 4 ^ (i - 1) * (ρ μ ^ (i - 1))⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv]
      have hQ : Cn i * 4 ^ (i - 1) ≤ Q l := by
        have h5 : Cn i * 4 ^ (i - 1) ≤ Cn i * 4 ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (hCn0 i)
        have h6 : Cn i * 4 ^ i ≤ ∑ i ∈ Finset.range (l + 2), Cn i * 4 ^ i :=
          Finset.single_le_sum (f := fun i => Cn i * 4 ^ i)
            (fun i _ => mul_nonneg (hCn0 i) (by positivity)) (Finset.mem_range.mpr (by omega))
        refine h5.trans (h6.trans ?_)
        simp only [Q]
        linarith [hCj0 0]
      rw [h4]
      calc
        _ = (Cn i * 4 ^ (i - 1)) * b l i * (‖lattice μ.1‖ ^ N l)⁻¹ * (ρ μ ^ (i - 1))⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hQ hbi (hb0 _ _) (hQ0 l)) hw) hρi
  -- the smooth part
  have hshell : IsOpen (shell (D + 1) ×ˢ (univ : Set (Point (D + 1)))) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_univ
  have hmem : ∀ x : Point (D + 1), ‖x - n₀‖ ≤ 1 / 4 → x ∈ shell (D + 1) := by
    intro x hx
    have h := abs_norm_sub_norm_le x n₀
    rw [hn₀] at h
    have h' := abs_le.mp (h.trans hx)
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hunit : ∀ x : Point (D + 1), ‖x‖ = 1 → x ∈ shell (D + 1) := fun x hx =>
    ⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩
  have hshellsm : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h₀sm : ∀ y : Point (D + 1), ContDiffOn ℝ ∞ (fun z => K₀ (z, y)) (shell (D + 1)) := fun y =>
    hK.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz => ⟨hz, mem_univ _⟩
  have h₀der : ∀ i x (y : Point (D + 1)), x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ i (fun z => K₀ (z, y)) x‖ ≤ |C i 0| := fun i x y hx =>
    (slice_norm hshell hK.smooth x y ⟨hx, mem_univ _⟩ i).trans
      ((hK.bound i (x, y) ⟨hx, mem_univ _⟩).trans (le_abs_self _))
  have h₀Z : ∀ l i x (y : Point (D + 1)), i ≤ l + 1 → x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ i (fun z => K₀ (z, y)) x‖ ≤ Z l := by
    intro l i x y hi hx
    refine (h₀der i x y hx).trans ?_
    have h := Finset.single_le_sum (f := fun i => |C i 0|) (s := Finset.range (l + 2))
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : i < l + 2))
    simp only [Z]
    linarith [abs_nonneg (C 0 0)]
  have h₀lip : ∀ l n (y : Point (D + 1)), ‖n‖ = 1 → ‖K₀ (n, y) - K₀ (n₀, y)‖ ≤ Z l * ‖n - n₀‖ := by
    intro l n y hn
    have hC : |C 1 0| + 8 * |C 0 0| ≤ Z l := by
      have h := Finset.single_le_sum (f := fun i => |C i 0|) (s := Finset.range (l + 2))
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : 1 < l + 2))
      simp only [Z]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    by_cases hr : ‖n - n₀‖ ≤ 1 / 4
    · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, n₀ + t • (n - n₀) ∈ shell (D + 1) := by
        intro t ht
        refine hmem _ ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hr
      have h := taylor_segment hshellsm (h₀sm y) n₀ (n - n₀) hseg 0 (M := |C 1 0|)
        (fun t ht => h₀der 1 _ y (hseg t ht))
      simp only [zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedFDeriv_zero_apply, pow_one, add_sub_cancel] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [abs_nonneg (C 0 0)]
    · have h1 := h₀der 0 n y (hunit n hn)
      have h2 := h₀der 0 n₀ y (hunit n₀ hn₀)
      rw [norm_iteratedFDeriv_zero] at h1 h2
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have h3 := mul_le_mul_of_nonneg_left (not_le.mp hr).le (abs_nonneg (C 0 0))
      have h4 := mul_nonneg (abs_nonneg (C 1 0)) (norm_nonneg (n - n₀))
      linarith
  -- the coefficients
  let t₀ : (i : ℕ) → Point (D + 1) → Point (D + 1) [×i]→L[ℝ] W := fun i y =>
    iteratedFDeriv ℝ i (fun z => K₀ (z, y)) n₀
  let t : (i : ℕ) → Index D P → Point (D + 1) → Point (D + 1) [×i]→L[ℝ] W := fun i μ y =>
    iteratedFDeriv ℝ i (fun z => tm μ (z, y)) n₀
  have hn₀ball : ∀ μ, ‖n₀ - n₀‖ ≤ ρ μ / 4 := fun μ => by
    rw [sub_self, norm_zero]; linarith [hρ μ]
  have htb : ∀ i l, i ≤ l → ∀ μ y, ‖t i μ y‖ ≤ Q l * b l (l + 1) / d ^ l * major D μ.1 := by
    intro i l hi μ y
    refine (hder l i (by omega) μ n₀ y (hn₀ball μ)).trans ?_
    have h := hcancel l (i - 1) μ (by omega)
    have hdd : (d ^ (i - 1))⁻¹ ≤ (d ^ l)⁻¹ :=
      inv_anti₀ (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
    have hQb : 0 ≤ Q l * b l (l + 1) := mul_nonneg (hQ0 l) (hb0 _ _)
    rw [mul_assoc, div_eq_mul_inv, mul_assoc (Q l * b l (l + 1)) (d ^ l)⁻¹]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hQb
    rw [mul_comm (d ^ l)⁻¹]
    exact mul_le_mul_of_nonneg_left hdd (major_nonneg _)
  have hmaj := major_summable (D := D) P
  have htsum : ∀ i y, Summable fun μ => t i μ y := fun i y =>
    (hmaj.1.mul_left (Q i * b i (i + 1) / d ^ i)).of_norm_bounded fun μ => htb i i le_rfl μ y
  -- smoothness in the phase
  have htsm : ∀ i, ContDiff ℝ ∞ fun y => ∑' μ, t i μ y := by
    intro i
    rw [← contDiffOn_univ]
    have hs : ∀ μ, ContDiffOn ℝ ∞ (t i μ) univ ∧ ∀ j, ∀ y ∈ (univ : Set (Point (D + 1))),
        ‖iteratedFDeriv ℝ j (t i μ) y‖ ≤
          ((D + 1 : ℕ) : ℝ) ^ i * ‖iteratedFDeriv ℝ (i + j) (tm μ) (n₀, y)‖ := fun μ =>
      slice_bound isOpen_good (hsm μ) n₀ isOpen_univ (fun y _ => hgood0 μ y) i
    let M : ℕ → Index D P → ℝ := fun j μ =>
      ((D + 1 : ℕ) : ℝ) ^ i * (Cj (i + j) * b (i + j) (i + j) * (4 / d) ^ (i + j)) * major D μ.1
    refine (Series.smooth_sum_on isOpen_univ (f := t i) (M := M) (fun μ => (hs μ).1)
      (fun j => hmaj.1.mul_left _) (fun j μ y _ => ?_)).1
    refine ((hs μ).2 j y (mem_univ _)).trans ?_
    simp only [M]
    rw [mul_assoc (((D + 1 : ℕ) : ℝ) ^ i)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := hCj (i + j) W (direction μ.1) (e μ.1) (B μ.1) (β (i + j) μ) (hν μ) (hfr μ.1)
      (hprof _ μ) (n₀, y) (hgood0 μ y) (ρ μ / 4) (by linarith [hρ μ]) (by linarith [hρ1 μ])
      (hgood μ n₀ y (hn₀ball μ)).2
    rw [hβ] at h
    refine h.trans ?_
    have h1 : ((ρ μ / 4)⁻¹) ^ (i + j) = 4 ^ (i + j) * (ρ μ ^ (i + j))⁻¹ := by
      rw [inv_div, div_pow, div_eq_mul_inv]
    have h2 := hcancel (i + j) (i + j) μ le_rfl
    have h3 : 0 ≤ Cj (i + j) * b (i + j) (i + j) * 4 ^ (i + j) :=
      mul_nonneg (mul_nonneg (hCj0 _) (hb0 _ _)) (by positivity)
    rw [h1]
    calc
      _ = (Cj (i + j) * b (i + j) (i + j) * 4 ^ (i + j)) *
          ((‖lattice μ.1‖ ^ N (i + j))⁻¹ * (ρ μ ^ (i + j))⁻¹) := by ring
      _ ≤ (Cj (i + j) * b (i + j) (i + j) * 4 ^ (i + j)) * (major D μ.1 * (d ^ (i + j))⁻¹) :=
        mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by rw [div_pow]; ring
  let T : (i : ℕ) → Point (D + 1) → Point (D + 1) [×i]→L[ℝ] W := fun i y =>
    (i ! : ℝ)⁻¹ • (t₀ i y + ∑' μ, t i μ y)
  have hcone : ∀ n y : Point (D + 1), ‖n‖ = 1 → Summable fun μ => tm μ (n, y) := by
    intro n y hn
    exact summable_sub (p := PrimitiveVector) (q := fun μ => PrimitiveVector μ ∧ P μ)
      (fun μ => term (direction μ) (e μ) (B μ) (n, y)) (fun _ h => h.1)
      (hK.hasSum n hn y).summable
  refine ⟨T, ?_, ?_, ?_, hcone, ?_⟩
  · intro i
    have h0 : ContDiff ℝ ∞ (t₀ i) := by
      rw [← contDiffOn_univ]
      exact (slice_bound hshell hK.smooth n₀ isOpen_univ
        (fun y _ => ⟨hunit n₀ hn₀, mem_univ _⟩) i).1
    exact (h0.add (htsm i)).const_smul _
  · intro i y z
    have h0 : ∀ x, K₀ (x, y + lattice z) = K₀ (x, y) := fun x => hK.periodic x y z
    have h1 : ∀ (μ : Index D P) x, tm μ (x, y + lattice z) = tm μ (x, y) := by
      intro μ x
      have h2 : (fun w => B μ.1 (w, y + lattice z)) = fun w => B μ.1 (w, y) :=
        funext fun w => hK.profile_periodic μ.1 w y z
      simp only [tm, term, h2]
    simp only [T, t₀, t, h0, h1]
  · intro i l hi y
    have hf : ‖((i ! : ℝ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Real.norm_natCast]
      exact inv_le_one_of_one_le₀ (mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    have h1 : ‖t₀ i y‖ ≤ Z l / d ^ l :=
      (h₀Z l i n₀ y (by omega) (hunit n₀ hn₀)).trans
        (le_div_self (hZ0 l) (pow_pos hd _) (pow_le_one₀ hd.le hd1))
    have h2 : ‖∑' μ, t i μ y‖ ≤ Q l * b l (l + 1) / d ^ l * S := by
      refine (tsum_of_norm_bounded (hmaj.1.mul_left (Q l * b l (l + 1) / d ^ l)).hasSum
        fun μ => htb i l hi μ y).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hmaj.2
        (div_nonneg (mul_nonneg (hQ0 l) (hb0 _ _)) (pow_nonneg hd.le _))
    simp only [T]
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hf).trans ((norm_add_le _ _).trans ?_)
    refine (add_le_add h1 h2).trans ?_
    have h3 : Z l / d ^ l + Q l * b l (l + 1) / d ^ l * S = (Z l + Q l * b l (l + 1) * S) / d ^ l := by
      ring
    rw [h3]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hd.le _)
    exact le_mul_of_one_le_left
      (add_nonneg (hZ0 l) (mul_nonneg (mul_nonneg (hQ0 l) (hb0 _ _)) hS0))
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg l))
        (one_le_pow₀ (by norm_num)))
  · intro l n y hn
    set r := ‖n - n₀‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    let c : ℝ := (l + 1) * 4 ^ l
    have hc0 : 0 ≤ c := by positivity
    let R₀ : W := K₀ (n, y) - ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • t₀ i y (fun _ => n - n₀)
    let R : Index D P → W := fun μ => tm μ (n, y) -
      ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • t i μ y (fun _ => n - n₀)
    have h₀ : ‖R₀‖ ≤ c * Z l * r ^ (l + 1) := by
      have h := one_term hshellsm (h₀sm y) n₀ n (ρ := 1) (M := Z l) one_pos (hZ0 l)
        (fun x hx => hmem x hx) l
        (fun x hx => by
          rw [one_pow, inv_one, mul_one]
          exact h₀Z l _ x y le_rfl (hmem x hx))
        (fun i hi => by
          rw [one_pow, inv_one, mul_one]
          exact h₀Z l i n₀ y (by omega) (hunit n₀ hn₀))
        (h₀lip l n y hn)
      rwa [one_pow, inv_one, mul_one] at h
    have hR : ∀ μ, ‖R μ‖ ≤ c * (Q l * b l (l + 1)) / d ^ l * r ^ (l + 1) * major D μ.1 := by
      intro μ
      have hw : 0 ≤ (‖lattice μ.1‖ ^ N l)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
      have hQb : 0 ≤ Q l * b l (l + 1) := mul_nonneg (hQ0 l) (hb0 _ _)
      let M := Q l * b l (l + 1) * (‖lattice μ.1‖ ^ N l)⁻¹
      have hM : 0 ≤ M := mul_nonneg hQb hw
      have hsl : ContDiffOn ℝ ∞ (fun z => tm μ (z, y))
          {x | (x, y) ∈ good (direction μ.1) (e μ.1)} :=
        (hsm μ).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ h => h
      have hlip : ‖tm μ (n, y) - tm μ (n₀, y)‖ ≤ M * r := by
        have h := hCL W (direction μ.1) (e μ.1) (B μ.1) (β l μ) (hν μ) (hfr μ.1) (hprof l μ)
          n n₀ y hn hn₀
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hr0)
        have h1 : β l μ 0 + β l μ 1 = b l 1 * (‖lattice μ.1‖ ^ N l)⁻¹ := by
          rw [← hβ, Finset.sum_range_succ, Finset.sum_range_one]
        have h2 : b l 1 ≤ b l (l + 1) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
        have h3 : CL ≤ Q l := by
          have : 0 ≤ ∑ i ∈ Finset.range (l + 2), Cn i * 4 ^ i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (hCn0 i) (by positivity)
          simp only [Q]
          linarith [hCj0 0]
        rw [h1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (hb0 _ _) (hQ0 l)) hw
      have ho : IsOpen {x : Point (D + 1) | (x, y) ∈ good (direction μ.1) (e μ.1)} :=
        isOpen_good.preimage (continuous_id.prodMk continuous_const)
      have h := one_term ho hsl n₀ n (ρ := ρ μ) (M := M) (hρ μ) hM
        (fun x hx => (hgood μ x y hx).1) l
        (fun x hx => hder l (l + 1) le_rfl μ x y hx)
        (fun i hi => hder l i (by omega) μ n₀ y (hn₀ball μ)) hlip
      refine h.trans ?_
      have h4 := hcancel l l μ le_rfl
      have h5 : c * M * (ρ μ ^ l)⁻¹ ≤ c * (Q l * b l (l + 1)) / d ^ l * major D μ.1 := by
        calc
          _ = c * (Q l * b l (l + 1)) * ((‖lattice μ.1‖ ^ N l)⁻¹ * (ρ μ ^ l)⁻¹) := by
            simp only [M]; ring
          _ ≤ c * (Q l * b l (l + 1)) * (major D μ.1 * (d ^ l)⁻¹) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hc0 hQb)
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_right h5 (pow_nonneg hr0 _)).trans_eq ?_
      ring
    have happ : ∀ i, (∑' μ, t i μ y) (fun _ => n - n₀) = ∑' μ, t i μ y (fun _ => n - n₀) := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Point (D + 1)) W
        (fun _ => n - n₀)).map_tsum (htsum i y)
    have hsv : ∀ i, Summable fun μ => (i ! : ℝ)⁻¹ • t i μ y (fun _ => n - n₀) := fun i =>
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Point (D + 1)) W
        (fun _ => n - n₀)).summable (htsum i y))).const_smul _
    have hRsum : ∑' μ, R μ = (∑' μ, tm μ (n, y)) -
        ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • (∑' μ, t i μ y) (fun _ => n - n₀) := by
      simp only [R]
      rw [(hcone n y hn).tsum_sub (summable_sum fun i _ => hsv i),
        Summable.tsum_finsetSum fun i _ => hsv i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [happ]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Point (D + 1)) W
        (fun _ => n - n₀)).summable (htsum i y)).tsum_const_smul _
    have htotal : (K₀ (n, y) + ∑' μ, tm μ (n, y)) -
        ∑ i ∈ Finset.range (l + 1), T i y (fun _ => n - n₀) = R₀ + ∑' μ, R μ := by
      have hT : ∑ i ∈ Finset.range (l + 1), T i y (fun _ => n - n₀) =
          (∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • t₀ i y (fun _ => n - n₀)) +
          ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • (∑' μ, t i μ y) (fun _ => n - n₀) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [T]
        rw [smul_apply, add_apply, smul_add]
      rw [hT, hRsum]
      simp only [R₀]
      abel
    change ‖(K₀ (n, y) + ∑' μ, tm μ (n, y)) - _‖ ≤ _
    rw [htotal]
    have hsumR : ‖∑' μ, R μ‖ ≤ c * (Q l * b l (l + 1)) / d ^ l * r ^ (l + 1) * S := by
      refine (tsum_of_norm_bounded (hmaj.1.mul_left _).hasSum hR).trans ?_
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left hmaj.2 (mul_nonneg (div_nonneg
        (mul_nonneg hc0 (mul_nonneg (hQ0 l) (hb0 _ _))) (pow_nonneg hd.le _)) (pow_nonneg hr0 _))
    have h₀' : ‖R₀‖ ≤ c * Z l / d ^ l * r ^ (l + 1) := by
      refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _))
      exact le_div_self (mul_nonneg hc0 (hZ0 l)) (pow_pos hd _) (pow_le_one₀ hd.le hd1)
    refine (norm_add_le _ _).trans ((add_le_add h₀' hsumR).trans_eq ?_)
    simp only [A, c]
    ring

end BoundaryLayers.KernelExpansion
