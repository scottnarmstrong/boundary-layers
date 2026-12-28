/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.Series.Main
import BoundaryLayers.Proofs.Regularity.Series.Slope

/-! The common passage to the cone slope. -/

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace BoundaryLayers.ConeSum

/-- A pointwise limit of linear maps on the cap coordinates is continuous and linear. -/
private theorem linearLimit {D : ℕ} {A : ℕ → Point D →L[ℝ] ℝ} {f : Point D → ℝ}
    (h : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (f x))) :
    ∃ L : Point D →L[ℝ] ℝ, ∀ x, L x = f x := by
  let L : Point D →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (h (x + y))
        (((h x).add (h y)).congr fun i => (map_add (A i) x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (h (c • x))
        ((tendsto_const_nhds.smul (h x)).congr fun i => (map_smul (A i) c x).symm) }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

/-- The limiting slope separates into a linear function and the limit of the energy terms. -/
private theorem coneLimit {D b : ℕ} (hD : 1 ≤ D) (hb : 1 ≤ b)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    {F : ℕ → Point (D + 1) → ℝ} {U : Point (D + 1) → ℝ}
    (hF : ∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i))
    (hC : ∀ N i x, ‖x‖ = 1 →
      ‖F (i + 1) x - F i x‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹)
    (hU : ∀ x, ‖x‖ = 1 → Tendsto (fun i => F i x) atTop (𝓝 (U x)))
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k)
    {A : ℕ → Point D →L[ℝ] ℝ} {S : ℕ → Point D → ℝ} {E : Point D → ℝ}
    (hS : ∀ θ, ‖θ‖ = 1 → Tendsto (fun i => S i θ) atTop (𝓝 (E θ)))
    (hA : ∀ θ, ‖θ‖ = 1 → ∀ᶠ i : ℕ in atTop,
      Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
        (𝓝[>] 0) (𝓝 (A i θ + S i θ)))
    (β : Point D → ℝ) (C : ℝ)
    (hβ : ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖U (capPoint (direction k) (e k) (r • θ)) - (U (direction k) + r * β θ)‖ ≤ C * r ^ 2) :
    ∃ L : Point D →L[ℝ] ℝ, ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖U (capPoint (direction k) (e k) (r • θ)) - (U (direction k) + r * (L θ + E θ))‖ ≤ C * r ^ 2 := by
  have hHeight : ∀ᶠ i : ℕ in atTop, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have hLimit (θ : Point D) (hθ : ‖θ‖ = 1) :
      Tendsto (fun i => A i θ) atTop (𝓝 (β θ - E θ)) := by
    obtain ⟨l, l', hl, hll', hU'⟩ :=
      RegSeriesSlope.proof D b ℝ e p q δ F U hD hb he hF hC hU k hk θ hθ
    have hSlope :
        Tendsto (fun r : ℝ => r⁻¹ •
          (U (capPoint (direction k) (e k) (r • θ)) - U (direction k)))
          (𝓝[>] 0) (𝓝 (β θ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun r : ℝ => C * r) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
            (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hr'
        change 0 < r at hr
        have hEq : r⁻¹ • (U (capPoint (direction k) (e k) (r • θ)) - U (direction k)) - β θ =
            r⁻¹ • (U (capPoint (direction k) (e k) (r • θ)) -
              (U (direction k) + r * β θ)) := by
          simp only [smul_eq_mul]
          field_simp
          ring
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        calc
          _ ≤ r⁻¹ * (C * r ^ 2) := mul_le_mul_of_nonneg_left (hβ θ r hθ hr hr'.le) (by positivity)
          _ = C * r := by field_simp
      · simpa using
          ((tendsto_const_nhds (x := C)).mul
            (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))
    have hEq : l' = β θ := tendsto_nhds_unique hU' hSlope
    have hFinite : (fun i => l i - S i θ) =ᶠ[atTop] (fun i => A i θ) := by
      filter_upwards [hHeight, hA θ hθ] with i hi ha
      rw [tendsto_nhds_unique (hl i hi) ha, add_sub_cancel_right]
    rw [← hEq]
    exact (hll'.sub (hS θ hθ)).congr' hFinite
  let f : Point D → ℝ := fun x => ‖x‖ * (β (‖x‖⁻¹ • x) - E (‖x‖⁻¹ • x))
  have hf (x : Point D) : Tendsto (fun i => A i x) atTop (𝓝 (f x)) := by
    by_cases hx : x = 0
    · simp [hx, f]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
    exact ((hLimit _ hunit).const_mul ‖x‖).congr fun i => by
      rw [← smul_eq_mul, ← map_smul, smul_inv_smul₀ hn.ne']
  obtain ⟨L, hL⟩ := linearLimit hf
  refine ⟨L, fun θ r hθ hr hr' => ?_⟩
  have hE : L θ + E θ = β θ := by simp [hL, f, hθ]
  simpa only [hE] using hβ θ r hθ hr hr'

private theorem norm_iteratedFDeriv_fst_le {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Z} {z : X × Y} {T : Set X} (j : ℕ) (hT : IsOpen T) (hz : z.1 ∈ T)
    (hf : ContDiffOn ℝ ∞ f T) :
    ‖iteratedFDeriv ℝ j (fun w : X × Y => f w.1) z‖ ≤ ‖iteratedFDeriv ℝ j f z.1‖ := by
  let P := ContinuousLinearMap.fst ℝ X Y
  have hP : ‖P‖ ≤ 1 :=
    P.opNorm_le_bound zero_le_one fun w => by
      change ‖w.1‖ ≤ 1 * ‖w‖
      rw [one_mul, Prod.norm_def]
      exact le_max_left _ _
  have hpre : IsOpen (P ⁻¹' T) := hT.preimage P.continuous
  have hz' : z ∈ P ⁻¹' T := hz
  rw [show (fun w : X × Y => f w.1) = f ∘ P from rfl,
    ← iteratedFDerivWithin_of_isOpen j hpre hz',
    P.iteratedFDerivWithin_comp_right hf hT.uniqueDiffOn hpre.uniqueDiffOn hz' (by simp),
    show P z = z.1 from rfl, iteratedFDerivWithin_of_isOpen j hT hz]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)

private theorem scalar_expansion {D b : ℕ} (h4 : RegKernelExpansion.Stmt)
    (hD : 1 ≤ D) (hb : 1 ≤ b)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    {F : ℕ → Point (D + 1) → ℝ} {U : Point (D + 1) → ℝ}
    (hF : ∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i))
    (h0 : ∀ x, ‖x‖ = 1 → ‖F 0 x‖ ≤ δ 0)
    (hC : ∀ N i x, ‖x‖ = 1 →
      ‖F (i + 1) x - F i x‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹)
    (hU : ∀ x, ‖x‖ = 1 → Tendsto (fun i => F i x) atTop (𝓝 (U x)))
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k) :
    ∃ (β : Point D → ℝ) (C : ℝ), ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖U (capPoint (direction k) (e k) (r • θ)) - (U (direction k) + r * β θ)‖ ≤ C * r ^ 2 := by
  obtain ⟨C, hReg⟩ := RegSeries.proof D b hD hb
  obtain ⟨_, _, K', B', _, _, hSeries⟩ :=
    hReg Unit ℝ (fun _ => ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) e
      (fun _ => p) (fun _ => q) (fun _ => δ) (fun i _ => F i) F he
      (fun _ => Function.injective_id) (fun _ _ _ => rfl) (fun i _ => hF i)
      (fun _ => h0) (fun _ => hC)
  obtain ⟨hsmooth, hbound, hprofile, hsupp, hsum⟩ := hSeries ()
  have hshell : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hKernel : KernelSeries (W := ℝ) (C p q δ) e
      (fun z => K' () z.1) (fun j z => B' () j z.1) (fun x _ => U x) := by
    refine ⟨hsmooth.comp contDiffOn_fst (fun _ hz => hz.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j z hz
      exact (norm_iteratedFDeriv_fst_le j hshell hz.1 hsmooth).trans (hbound j z.1 hz.1)
    · intro x y n
      rfl
    · intro j hj
      exact (hprofile j hj 0).1.comp contDiffOn_fst (fun _ hz => hz.1)
    · intro j hj m N z hz
      refine (norm_iteratedFDeriv_fst_le m hpolar hz.1 (hprofile j hj N).1).trans ?_
      exact (hprofile j hj N).2.1 m z.1 hz.1
    · intro j z y n
      rfl
    · exact fun j hj z hz hr _ => hsupp j hj z hz hr
    · intro x hx y
      obtain ⟨u, hu, hsu⟩ := hsum x hx
      rwa [tendsto_nhds_unique hu (hU x hx)] at hsu
  obtain ⟨C', hExp⟩ := h4 D (C p q δ) hD
  obtain ⟨β, _, _, hβ0, hβ⟩ := (hExp ℝ e _ _ _ he hKernel).1 k hk
  refine ⟨fun θ => β 1 (θ, 0), C' 1 * ‖lattice k‖, fun θ r hθ hr hr' => ?_⟩
  simpa [Finset.sum_range_succ, hβ0] using hβ 1 r θ 0 hr hr' hθ

/-- Pass from dyadic slopes to the first-order cone estimate. -/
public theorem ofDyadicPairings {D b : ℕ} (h4 : RegKernelExpansion.Stmt)
    (hD : 1 ≤ D) (hb : 1 ≤ b)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    {F : ℕ → Point (D + 1) → ℝ} {U : Point (D + 1) → ℝ}
    (hF : ∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i))
    (h0 : ∀ x, ‖x‖ = 1 → ‖F 0 x‖ ≤ δ 0)
    (hC : ∀ N i x, ‖x‖ = 1 →
      ‖F (i + 1) x - F i x‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹)
    (hU : ∀ x, ‖x‖ = 1 → Tendsto (fun i => F i x) atTop (𝓝 (U x)))
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k)
    {A : ℕ → Point D →L[ℝ] ℝ} {S : ℕ → Point D → ℝ} {E : Point D → ℝ}
    (hS : ∀ θ, ‖θ‖ = 1 → Tendsto (fun i => S i θ) atTop (𝓝 (E θ)))
    (hA : ∀ θ, ‖θ‖ = 1 → ∀ᶠ i : ℕ in atTop,
      Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
        (𝓝[>] 0) (𝓝 (A i θ + S i θ))) :
    ∃ (L : Point D →L[ℝ] ℝ) (C : ℝ), ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖U (capPoint (direction k) (e k) (r • θ)) - (U (direction k) + r * (L θ + E θ))‖ ≤ C * r ^ 2 := by
  obtain ⟨β, C, hβ⟩ := scalar_expansion h4 hD hb he hF h0 hC hU hk
  obtain ⟨L, hL⟩ := coneLimit hD hb he hF hC hU hk hS hA β C hβ
  exact ⟨L, C, hL⟩

end BoundaryLayers.ConeSum
