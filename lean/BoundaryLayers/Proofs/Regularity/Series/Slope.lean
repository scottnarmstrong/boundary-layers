/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
public import BoundaryLayers.Proofs.Regularity.Series.PolarInterpolation
public import BoundaryLayers.Proofs.Regularity.Series.RadialQuotient
public import BoundaryLayers.Proofs.Regularity.Series.SlopeLimits

/-! The slope assertion of the series of cones. -/

open Set Filter
open scoped Topology ContDiff

namespace BoundaryLayers.Series

variable {D b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
variable {k : Fin (D + 1) → ℤ} {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ}

private def angleSet (D : ℕ) : Set (Point D) := {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}

private theorem isOpen_angleSet : IsOpen (angleSet D) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private noncomputable def chart (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (k : Fin (D + 1) → ℤ) (f : Point (D + 1) → V) (z : ℝ × Point D) : V :=
  f (capPoint (direction k) (e k) (z.1 • z.2))

omit [CompleteSpace V] in
private theorem chart_tendsto {K : ℝ} (hK : 0 < K) {f : Point (D + 1) → V}
    (hf : PoleBound K b p q e f) (hk : PrimitiveVector k) (hh : ‖lattice k‖ ≤ K) (θ : Point D) :
    Tendsto (fun r : ℝ => chart e k f (r, θ)) (𝓝[>] 0) (𝓝 (f (direction k))) := by
  have h0 : Tendsto (fun r : ℝ => ‖r • θ‖) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => ‖r • θ‖) 0 :=
      (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • θ)).norm.continuousAt
    simpa only [zero_smul, norm_zero] using h.continuousWithinAt (s := Ioi 0).tendsto
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖r • θ‖ < (K ^ b)⁻¹ :=
    h0.eventually_lt_const (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := K ^ p 0)).mul h0)
  exact hsmall.mono fun r hr => hf.center k hk hh (r • θ) hr

private theorem slope_exists {K : ℝ} (hK : 0 < K) {f : Point (D + 1) → V}
    (hf : PoleBound K b p q e f) (hk : PrimitiveVector k) (hh : ‖lattice k‖ ≤ K)
    {θ : Point D} (hθ : ‖θ‖ = 1) :
    ∃ v, Tendsto (fun r : ℝ => r⁻¹ • (chart e k f (r, θ) - f (direction k))) (𝓝[>] 0) (𝓝 v) := by
  let R := (K ^ b)⁻¹
  have hR : 0 < R := by positivity
  have hθ' : θ ∈ angleSet D := by norm_num [angleSet, hθ]
  let Q (z : ℝ × Point D) := z.1⁻¹ • (chart e k f z - f (direction k))
  have hP : PowerBound (Ioo 0 R ×ˢ angleSet D) K p (chart e k f) := hf.polar k hk hh
  have hdQ (z : ℝ × Point D) (hz : z ∈ Ioo 0 R ×ˢ angleSet D) : DifferentiableAt ℝ Q z := by
    have hdiff := (hP.1.contDiffAt ((isOpen_Ioo.prod isOpen_angleSet).mem_nhds hz)).differentiableAt
      (by simp)
    have hr : 0 < z.1 := hz.1.1
    exact (differentiableAt_fst.inv hr.ne').smul (hdiff.sub_const _)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun t => Q (t, θ))
      (fderiv ℝ Q (r, θ) (1, 0)) r := by
    have hl : HasDerivAt (fun t : ℝ => (t, θ)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
    have h := (hdQ (r, θ) ⟨hr, hθ'⟩).hasFDerivAt.comp_hasDerivAt r hl
    exact h
  refine tendsto_right_of_lipschitz (g := fun r => Q (r, θ)) hR (by positivity : 0 ≤ K ^ p 2) ?_
  intro a ha c hc
  simp only [dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hd r hr).differentiableAt) ?_
    (convex_Ioo _ _) hc ha
  intro r hr
  rw [(hd r hr).deriv]
  refine ((fderiv ℝ Q (r, θ)).le_opNorm (1, 0)).trans ?_
  rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one,
    ← norm_iteratedFDeriv_one]
  exact radial_quotient_bound isOpen_angleSet hP.1 hP.2
    (fun w _ => chart_tendsto hK hf hk hh w) 1 (r, θ) ⟨hr, hθ'⟩

private theorem dyadic_ge_two (i : ℕ) : 2 ≤ (2 : ℝ) ^ (i + 1) := by
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ i + 1)

private theorem inv_pow_antitone {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') (n : ℕ) :
    (K' ^ n)⁻¹ ≤ (K ^ n)⁻¹ :=
  inv_le_inv₀ (pow_pos (hK.trans_le h) _) (pow_pos hK _) |>.2
    (pow_le_pow_left₀ hK.le h _)

omit [CompleteSpace V] in
/-- The neighboring levels are polynomially bounded in the same polar coordinates at an old pole. -/
private theorem diff_power {K : ℝ} (hK : 2 ≤ K) {f g : Point (D + 1) → V}
    (hf : PoleBound (2 * K) b p q e f) (hg : PoleBound K b p q e g)
    (hk : PrimitiveVector k) (hh : ‖lattice k‖ ≤ K) :
    PowerBound (Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D) K (fun j => 2 * p j + 1)
      (fun z => chart e k f z - chart e k g z) := by
  have hp : 0 < K := by linarith
  have hs : K ≤ 2 * K := by linarith
  have hsq : 2 * K ≤ K ^ 2 := by nlinarith
  let U := Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_angleSet
  have hsub : U ⊆ Ioo 0 ((2 * K) ^ b)⁻¹ ×ˢ angleSet D := by
    intro z hz
    refine ⟨⟨hz.1.1, hz.1.2.trans_le ?_⟩, hz.2⟩
    rw [pow_mul]
    exact inv_pow_antitone (by positivity) hsq _
  have hsub' : U ⊆ Ioo 0 (K ^ b)⁻¹ ×ˢ angleSet D := by
    intro z hz
    refine ⟨⟨hz.1.1, (hsub hz).1.2.trans_le (inv_pow_antitone hp hs _)⟩, hz.2⟩
  have hf' : PowerBound _ _ _ (chart e k f) := hf.polar k hk (hh.trans hs)
  have hg' : PowerBound _ _ _ (chart e k g) := hg.polar k hk hh
  have hfc := hf'.1.mono hsub
  have hgc := hg'.1.mono hsub'
  refine ⟨hfc.sub hgc, fun j z hz => ?_⟩
  have hle : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  change ‖iteratedFDeriv ℝ j (chart e k f - chart e k g) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hfc.contDiffAt (hU.mem_nhds hz)).of_le hle)
    ((hgc.contDiffAt (hU.mem_nhds hz)).of_le hle)]
  calc
    _ ≤ (2 * K) ^ p j + K ^ p j :=
      (norm_sub_le _ _).trans (add_le_add (hf'.2 j _ (hsub hz)) (hg'.2 j _ (hsub' hz)))
    _ ≤ K ^ (2 * p j) + K ^ (2 * p j) := by
      rw [pow_mul]
      have hk2 : K ≤ K ^ 2 := by nlinarith
      exact add_le_add (pow_le_pow_left₀ (by positivity) hsq _) (pow_le_pow_left₀ hp.le hk2 _)
    _ ≤ K ^ (2 * p j + 1) := by
      rw [pow_succ, ← two_mul, mul_comm 2]
      gcongr

private theorem diff_small_deriv (b D j N : ℕ) (p : ℕ → ℕ) :
    ∃ m : ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K A : ℝ) (f : ℝ × Point D → V), 2 ≤ K →
    PowerBound (Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D) K (fun i => 2 * p i + 1) f →
    (∀ z ∈ Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D, ‖f z‖ ≤ A * (K ^ m)⁻¹) →
    ∀ z ∈ Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D,
      ‖iteratedFDeriv ℝ j f z‖ ≤ max 1 A * (K ^ N)⁻¹ := by
  obtain ⟨m, hm⟩ := interpolate_polar D (fun i => 2 * p i + 1) (2 * b + 4) j N
  refine ⟨m, fun V _ _ K A f hK hf hs => ?_⟩
  have hp : 0 < K := by linarith
  have h1 : (K ^ (2 * b))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h16 : (16 : ℝ) ≤ K ^ 4 := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 4
  have hi16 : (K ^ 4)⁻¹ ≤ 1 / 16 := by
    simpa only [one_div] using (inv_le_inv₀ (pow_pos hp 4) (by norm_num : (0 : ℝ) < 16)).2 h16
  have hfac : (K ^ (2 * b + 4))⁻¹ = (K ^ (2 * b))⁻¹ * (K ^ 4)⁻¹ := by
    rw [pow_add, mul_inv]
  have hρ : 4 * (K ^ (2 * b + 4))⁻¹ ≤ (K ^ (2 * b))⁻¹ := by
    rw [hfac, ← mul_assoc, mul_comm 4]
    calc
      _ = (K ^ (2 * b))⁻¹ * (4 * (K ^ 4)⁻¹) := by ring
      _ ≤ (K ^ (2 * b))⁻¹ * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have hρ' : 16 * (K ^ (2 * b + 4))⁻¹ ≤ 1 := by
    rw [hfac]
    calc
      _ ≤ (16 : ℝ) * (1 * (1 / 16)) := by gcongr
      _ = 1 := by norm_num
  exact hm V K _ A f hK hρ h1 hρ' hf hs

private theorem chart_norm (hk : PrimitiveVector k) (he : IsFrame e)
    {z : ℝ × Point D} (hz : ‖z.1 • z.2‖ ≤ 1) :
    ‖capPoint (direction k) (e k) (z.1 • z.2)‖ = 1 :=
  norm_capPoint (norm_direction hk) (he k) hz

private theorem diff_quotient_bound (hb : 1 ≤ b) (he : IsFrame e)
    (δ : ℕ → ℝ) (F : ℕ → Point (D + 1) → V)
    (hF : ∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i))
    (hs : ∀ N i x, ‖x‖ = 1 →
      ‖F (i + 1) x - F i x‖ ≤ δ N * ((((2 : ℝ) ^ (i + 1))) ^ N)⁻¹)
    (hk : PrimitiveVector k) {θ : Point D} (hθ : ‖θ‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) → ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖r⁻¹ • ((chart e k (F (i + 1)) (r, θ) - F (i + 1) (direction k)) -
        (chart e k (F i) (r, θ) - F i (direction k)))‖ ≤ C * ((2 : ℝ) ^ (i + 1))⁻¹ := by
  obtain ⟨m, hm⟩ := diff_small_deriv b D 1 1 p
  let C := max (max 1 (δ m)) (2 * max 0 (δ (2 * b + 1)))
  refine ⟨C, (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro i hi r hr
  let K : ℝ := 2 ^ (i + 1)
  have hK : 2 ≤ K := dyadic_ge_two i
  have hKp : 0 < K := by linarith
  have hR : (K ^ (2 * b))⁻¹ ≤ 1 / 2 := by
    have h : K ≤ K ^ (2 * b) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by omega : 1 ≤ 2 * b)
    simpa only [one_div] using
      (inv_le_inv₀ (pow_pos hKp _) (by norm_num : (0 : ℝ) < 2)).2 (hK.trans h)
  have hk' : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1 + 1) :=
    hi.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  let f (z : ℝ × Point D) := chart e k (F (i + 1)) z - chart e k (F i) z
  let c := F (i + 1) (direction k) - F i (direction k)
  have hform : (chart e k (F (i + 1)) (r, θ) - F (i + 1) (direction k)) -
        (chart e k (F i) (r, θ) - F i (direction k)) = f (r, θ) - c := by
    dsimp only [f, c]
    abel
  rw [hform]
  by_cases hr' : r < (K ^ (2 * b))⁻¹
  · have hF' : PoleBound (2 * K) b p q e (F (i + 1)) := by
      simpa only [K, pow_succ', Nat.add_assoc] using hF (i + 1)
    have hf := diff_power hK hF' (hF i) hk hi
    have hsup (z : ℝ × Point D) (hz : z ∈ Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D) :
        ‖f z‖ ≤ δ m * (K ^ m)⁻¹ := by
      have hrad : 0 < z.1 := hz.1.1
      have hθz : ‖z.2‖ < 2 := hz.2.2
      have hrad' : z.1 ≤ 1 / 2 := hz.1.2.le.trans hR
      have hprod : ‖z.1 • z.2‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hrad.le]
        nlinarith [mul_nonneg hrad.le (sub_nonneg.mpr hθz.le)]
      exact hs m i _ (chart_norm hk he hprod)
    have hsmall := hm V K (δ m) f hK hf hsup
    have htrace (w : Point D) (_hw : w ∈ angleSet D) :
        Tendsto (fun t : ℝ => f (t, w)) (𝓝[>] 0) (𝓝 c) :=
      (chart_tendsto (by positivity) (hF (i + 1)) hk hk' w).sub
        (chart_tendsto hKp (hF i) hk hi w)
    have hθ' : θ ∈ angleSet D := by norm_num [angleSet, hθ]
    let M (j : ℕ) := if j = 1 then max 1 (δ m) * K⁻¹ else K ^ (2 * p j + 1)
    have hMb (j : ℕ) (z : ℝ × Point D) (hz : z ∈ Ioo 0 (K ^ (2 * b))⁻¹ ×ˢ angleSet D) :
        ‖iteratedFDeriv ℝ j f z‖ ≤ M j := by
      by_cases hj : j = 1
      · subst j
        simpa [M] using hsmall z hz
      · simpa only [M, ite_eq_right hj] using hf.2 j z hz
    have h := radial_quotient_bound isOpen_angleSet hf.1 hMb htrace 0 (r, θ) ⟨⟨hr.1, hr'⟩, hθ'⟩
    exact (by simpa only [norm_iteratedFDeriv_zero, M, Nat.zero_add, ite_eq_left rfl] using h :
      ‖r⁻¹ • (f (r, θ) - c)‖ ≤ max 1 (δ m) * K⁻¹).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h1 : ‖r • θ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, hθ, mul_one]
      exact hr.2.le
    let N := 2 * b + 1
    have hfc : ‖f (r, θ) - c‖ ≤ 2 * max 0 (δ N) * (K ^ N)⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      have h₁ := hs N i _ (chart_norm hk he (z := (r, θ)) h1)
      have h₂ := hs N i _ (norm_direction hk)
      calc
        _ ≤ δ N * (K ^ N)⁻¹ + δ N * (K ^ N)⁻¹ := add_le_add h₁ h₂
        _ ≤ _ := by
          rw [← two_mul, ← mul_assoc]
          gcongr
          exact le_max_right _ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    have hir : r⁻¹ ≤ K ^ (2 * b) := by
      simpa only [inv_inv] using (inv_le_inv₀ hr.1 (inv_pos.mpr (pow_pos hKp (2 * b)))).2 (le_of_not_gt hr')
    calc
      _ ≤ K ^ (2 * b) * (2 * max 0 (δ N) * (K ^ N)⁻¹) := by gcongr
      _ = (2 * max 0 (δ N)) * K⁻¹ := by
        dsimp only [N]
        rw [pow_succ, mul_inv]
        field_simp
      _ ≤ C * K⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end BoundaryLayers.Series

namespace BoundaryLayers

open Series in
/-- The first directional quotient of the limit is the limit of the finite-level quotients. -/
public theorem RegSeriesSlope.proof : RegSeriesSlope.Stmt := by
  classical
  intro D b V _ _ _ e p q δ F L _ hB he hF hs hL k hk θ hθ
  let Q (f : Point (D + 1) → V) (r : ℝ) :=
    r⁻¹ • (f (capPoint (direction k) (e k) (r • θ)) - f (direction k))
  have hv (i : ℕ) : ∃ v, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) →
      Tendsto (Q (F i)) (𝓝[>] 0) (𝓝 v) := by
    by_cases hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1)
    · obtain ⟨v, hv⟩ := slope_exists (by positivity) (hF i) hk hi hθ
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using hv
  have hpow : Tendsto (fun i : ℕ => (2 : ℝ) ^ (i + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop ‖lattice k‖)
  obtain ⟨C, _, hC⟩ := diff_quotient_bound hB he δ F hF hs hk hθ
  let M (i : ℕ) := C * ((2 : ℝ) ^ (i + i₀ + 1))⁻¹
  have hM : Summable M := by
    have hg : Summable (fun i : ℕ => ((2 : ℝ)⁻¹) ^ i) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hform (i : ℕ) : M i = (C * ((2 : ℝ) ^ (i₀ + 1))⁻¹) * ((2 : ℝ)⁻¹) ^ i := by
      dsimp only [M]
      rw [Nat.add_assoc, pow_add, mul_inv, inv_pow (2 : ℝ) i]
      ring
    rw [show M = _ from funext hform]
    exact hg.mul_left (C * ((2 : ℝ) ^ (i₀ + 1))⁻¹)
  have hr : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := (nhdsGT_basis 0).mem_of_mem zero_lt_one
  have hsum : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Tendsto (fun i => Q (F (i + i₀)) r) atTop (𝓝 (Q L r)) := by
    apply Filter.mem_of_superset hr
    intro r hr'
    have hunit : ‖capPoint (direction k) (e k) (r • θ)‖ = 1 := by
      apply norm_capPoint (norm_direction hk) (he k)
      rw [norm_smul, Real.norm_of_nonneg hr'.1.le, hθ, mul_one]
      exact hr'.2.le
    exact ((hL _ hunit).sub (hL _ (norm_direction hk))).const_smul r⁻¹
      |>.comp (tendsto_add_atTop_nat i₀)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i,
      ‖Q (F (i + 1 + i₀)) r - Q (F (i + i₀)) r‖ ≤ M i := by
    apply Filter.mem_of_superset hr
    intro r hr' i
    rw [show i + 1 + i₀ = i + i₀ + 1 by omega]
    simp only [Q, ← smul_sub]
    exact hC (i + i₀) (hi₀ _ (by omega)) r hr'
  obtain ⟨v', hv', hlim⟩ := tendsto_telescope (f := fun i r => Q (F (i + i₀)) r)
    (v := fun i => v (i + i₀)) hM
    (fun i => hv _ (hi₀ _ (by omega))) hsum hbound
  exact ⟨v, v', hv, (tendsto_add_atTop_iff_nat i₀).mp hv', hlim⟩

end BoundaryLayers
