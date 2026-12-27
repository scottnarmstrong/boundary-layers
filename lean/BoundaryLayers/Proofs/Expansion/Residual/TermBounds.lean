/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.Terms
public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Chain
public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Defect

/-! The bounds for the terms of the expansion, from the estimates of the recursion. Expansion paper, Lemma 8.1. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

public theorem weight_nonneg {T : ℝ} (hT : 0 ≤ T) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ layerWeight T M t := by
  unfold layerWeight
  positivity

public theorem weight_le_one {T : ℝ} (hT : 0 ≤ T) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) : layerWeight T M t ≤ 1 := by
  unfold layerWeight
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have := div_nonneg ht hT
  linarith

/-- The factor `1/T` turns the weight into the weight of the gradient. -/
public theorem weight_div_le {T : ℝ} (hT : 1 ≤ T) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    T⁻¹ * layerWeight T M t ≤ (1 + t)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have h1 : 1 ≤ 1 + t / T := by
    have := div_nonneg ht hT0.le
    linarith
  have h2 : layerWeight T M t ≤ (1 + t / T)⁻¹ :=
    inv_anti₀ (by linarith) (le_self_pow₀ h1 (by omega))
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hT0.le)).trans ?_
  rw [← mul_inv]
  refine inv_anti₀ (by linarith) ?_
  rw [mul_add, mul_one, mul_div_cancel₀ _ hT0.ne']
  linarith

/-- One layer, multiplied by the cut-off. -/
public theorem layer_good (col : Collar Ω) (hC : Expansion.LayerChain.Stmt) (hd : 2 ≤ d) (a : ℕ) (CD : ℝ)
    (hCD : 0 ≤ CD) : ∃ C ≥ (0 : ℝ), ∀ (q T Θ : ℝ) (ν : Point d) (S : Set (Point d)) (Z : LayerField d m)
      (Q : Fin d → LayerField d m) (rb M : ℕ),
    0 < q → q ≤ 1 → q ^ 4 ≤ col.radius / 4 → 1 ≤ T → T ≤ q⁻¹ → 0 ≤ Θ → ‖ν‖ = 1 → a + 1 ≤ rb → 1 ≤ M →
    RapidLayer col S Z → StepBounds col ν (q ^ 3 * T) T rb M Θ Z Q →
    (∀ i, IsLayerField col S (defect col (q ^ 4) ν i Z) ∧
      (∀ B : ℝ → ℝ, LayerBound col (q ^ 3 * T) (a + 1) B Z →
        LayerBound col (q ^ 3 * T) a (fun t => CD * (q / T) * B t) (defect col (q ^ 4) ν i Z))) →
    ∀ x ∈ Ω.interior, Ω.dist x ≤ col.radius / 2 →
      Good (q ^ 4) (Ω.dist x) a (C * Θ)
        (fun y => col.ζ (Ω.dist y) • Z (col.foot y, (q ^ 4)⁻¹ • y, Ω.dist y / q ^ 4)) x := by
  obtain ⟨Cz, hCz0, hCz⟩ := cutoff_comp col col.ζ col.smooth_cutoffs.1 col.radius (a + 1)
  obtain ⟨K, hK0, hK⟩ := layer_comp (m := m) col a
  obtain ⟨c, hc0, hc⟩ := of_eps_deriv d a
  have hr0 := col.radius_pos
  set C1 : ℝ := 2 ^ a * Cz * K with hC1
  set C2 : ℝ := c * (2 ^ a * Cz * K * ((1 + CD) + (1 + col.radius))) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro q T Θ ν S Z Q rb M hq hq1 hqr hT hTq hΘ hν hrb hM hZ hstep hdef x hx hdx
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ hq.le hq1
  have hT0 : 0 < T := by linarith
  set lam : ℝ := q ^ 3 * T with hlam
  have hεlam : ε ≤ lam := by
    have h1 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hT)
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have hxr : x ∈ col.region := (mem_region_iff hd x).2 (by rw [← hδ]; linarith)
  have hdep : col.depth x = δ := (dist_eq_depth hxr (subset_closure hx)).symm
  have hdep0 : 0 ≤ col.depth x := hdep ▸ hδ0
  have ht0 : 0 ≤ col.depth x / ε := div_nonneg hdep0 hε0.le
  set N : Set (Point d) := Ω.interior ∩ {y | Ω.dist y < 5 * col.radius / 8} with hN
  have hNo : IsOpen N := (Collar.isOpen_domain Ω).inter (isOpen_lt (continuous_dist Ω) continuous_const)
  have hxN : x ∈ N := ⟨hx, show Ω.dist x < 5 * col.radius / 8 by rw [← hδ]; linarith⟩
  have hNr : ∀ y ∈ N, y ∈ col.region := fun y hy => by
    refine (mem_region_iff hd y).2 (lt_trans hy.2 ?_)
    linarith
  have hNd : ∀ y ∈ N, Ω.dist y = col.depth y := fun y hy => dist_eq_depth (hNr y hy) (subset_closure hy.1)
  have hNm : ∀ y ∈ N, phi col ε y ∈ layerSet col := fun y hy =>
    phi_mem hε0 (hNr y hy) (hNd y hy ▸ infDist_nonneg)
  have sZ : SmoothNear (layerSet col) Z := hZ.1.smooth
  have sZΦ : ∀ y ∈ N, ContDiffAt ℝ ∞ (fun y => Z (phi col ε y)) y := fun y hy =>
    (Stages.smoothNear_contDiffAt sZ (hNm y hy)).comp y
      ((contDiffOn_phi ε).contDiffAt (isOpen_region.mem_nhds (hNr y hy)))
  set zd : Point d → ℝ := fun y => col.ζ (col.depth y / 1) with hzd
  have szd : ∀ y ∈ N, ContDiffAt ℝ ∞ zd y := fun y hy =>
    col.smooth_cutoffs.1.contDiffAt.comp y
      ((contDiffOn_depth.div_const 1).contDiffAt (isOpen_region.mem_nhds (hNr y hy)))
  set u : Field d m := fun y => zd y • Z (phi col ε y) with hu
  have su : ∀ y ∈ N, ContDiffAt ℝ ∞ u y := fun y hy => (szd y hy).smul (sZΦ y hy)
  have e0 : (fun y => col.ζ (Ω.dist y) • Z (col.foot y, ε⁻¹ • y, Ω.dist y / ε)) =ᶠ[𝓝 x] u := by
    filter_upwards [hNo.mem_nhds hxN] with y hy
    simp only [hu, hzd, hNd y hy, div_one, phi]
  refine Good.congr ?_ e0
  have hRz : |col.depth x / 1| ≤ col.radius := by
    rw [div_one, abs_of_nonneg hdep0, hdep]
    linarith
  have ssing : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Point d → F),
      (∀ y ∈ N, ContDiffAt ℝ ∞ v y) → SmoothNear {x} v := fun v hv =>
    smoothNear_singleton hNo (fun y hy => (hv y hy).contDiffWithinAt) hxN
  -- the layer itself
  have jZ : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => K * Θ)
      (fun y => Z (phi col ε y)) := by
    have h := hK Z (fun t => Θ * layerWeight T M t) lam ε hε0 hε1 hεlam (hstep.value.of_le (by omega)) sZ x hxr
      hdep0
    refine h.mono fun _ _ => mul_le_mul_of_nonneg_left ?_ hK0
    exact mul_le_of_le_one_right hΘ (weight_le_one hT0.le M ht0)
  have jzd : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Cz) zd :=
    (hCz ε 1 hε0 hε1 hε1 x hxr hRz).of_le (by omega)
  have ju : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => 2 ^ a * Cz * (K * Θ)) u :=
    jzd.smul jZ (ssing zd szd) (ssing _ sZΦ)
  -- its derivatives
  have hder : ∀ l, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x}
      (fun _ => 2 ^ a * Cz * K * Θ * ((1 + CD) * (ε / (ε + δ)) + ε)) fun y => ε • derivCoord l u y := by
    intro l
    set G : LayerField d m := fun z => frozenD ν l Z z + defect col ε ν l Z z with hG
    have sfr : SmoothNear (layerSet col) (frozenD ν l Z) := sZ.fderiv_apply (0, basis l, -ν l)
    have sdf : SmoothNear (layerSet col) (defect col ε ν l Z) := (hdef l).1.smooth
    have bG : LayerBound col lam a (fun t => (1 + CD) * Θ / (1 + t)) G := by
      have h1 := (hstep.gradient l).of_le (r' := a) (by omega)
      have h2 := (hdef l).2 (fun t => Θ * layerWeight T M t) (hstep.value.of_le hrb)
      refine (JetBound.add h1 h2 sfr sdf).mono fun z hz => ?_
      have htz : 0 ≤ z.2.2 := hz.2
      have hw := weight_le_one hT0.le M htz
      have hw0 := weight_nonneg hT0.le M htz
      have h3 : Θ * layerWeight T M z.2.2 / (1 + z.2.2) ≤ Θ / (1 + z.2.2) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hΘ hw) (by linarith)
      have h4 : CD * (q / T) * (Θ * layerWeight T M z.2.2) ≤ CD * Θ / (1 + z.2.2) := by
        have e : CD * (q / T) * (Θ * layerWeight T M z.2.2) =
            (CD * Θ) * (q * (T⁻¹ * layerWeight T M z.2.2)) := by ring
        rw [e, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCD hΘ)
        exact (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.2 hT0.le) hw0) hq1).trans (weight_div_le hT hM htz)
      refine (add_le_add h3 h4).trans (le_of_eq ?_)
      ring
    have jG := hK G _ lam ε hε0 hε1 hεlam bG (Stages.smoothNear_add sfr sdf) x hxr hdep0
    have eG : (1 + CD) * Θ / (1 + col.depth x / ε) = (1 + CD) * Θ * (ε / (ε + δ)) := by
      rw [hdep]
      have h1 : ε + δ ≠ 0 := by positivity
      have h2 : 1 + δ / ε = (ε + δ) / ε := by field_simp
      rw [h2, div_div_eq_mul_div, mul_div_assoc]
    rw [eG] at jG
    have sG : ∀ y ∈ N, ContDiffAt ℝ ∞ (fun y => G (phi col ε y)) y := fun y hy =>
      (Stages.smoothNear_contDiffAt (Stages.smoothNear_add sfr sdf) (hNm y hy)).comp y
        ((contDiffOn_phi ε).contDiffAt (isOpen_region.mem_nhds (hNr y hy)))
    have jz1 := hCz 1 1 one_pos le_rfl le_rfl x hxr hRz
    have szd1 := ssing zd szd
    have jdz := eps_deriv_jet jz1 szd1 l
    have sdz : SmoothNear {x} fun y => derivCoord l zd y := szd1.fderiv_apply (basis l)
    have jdz' : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => ε * Cz)
        (fun y => ε • derivCoord l zd y) := by
      have h1 : JetBound ((1 : ℝ) • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Cz)
          (fun y => derivCoord l zd y) := by
        simpa only [one_smul] using jdz
      refine ((h1.smul_id_mono hε0.le hε1).const_smul sdz ε).mono fun _ _ => ?_
      rw [abs_of_pos hε0]
    have sdz' : SmoothNear {x} fun y => ε • derivCoord l zd y :=
      sdz.clm_comp (ε • ContinuousLinearMap.id ℝ ℝ)
    have j1 := jzd.smul jG (ssing zd szd) (ssing _ sG)
    have j2 := jdz'.smul jZ sdz' (ssing _ sZΦ)
    have j3 := j1.add j2 ((ssing zd szd).bilinear (ssing _ sG) (ContinuousLinearMap.lsmul ℝ ℝ))
      (sdz'.bilinear (ssing _ sZΦ) (ContinuousLinearMap.lsmul ℝ ℝ))
    refine (j3.mono fun _ _ => le_of_eq (by ring)).congr_near fun z hz => ?_
    rw [mem_singleton_iff.1 hz]
    filter_upwards [hNo.mem_nhds hxN] with y hy
    have hchain : ε • derivCoord l (fun y => Z (phi col ε y)) y = G (phi col ε y) := by
      have h1 := hC Ω col hd ε ν S Z hε0 hZ.1 y hy.1 hy.2 l
      have e : (fun x => Z (col.foot x, ε⁻¹ • x, Ω.dist x / ε)) =ᶠ[𝓝 y] fun y => Z (phi col ε y) := by
        filter_upwards [hNo.mem_nhds hy] with w hw
        rw [hNd w hw, phi]
      unfold derivCoord at h1 ⊢
      rw [e.fderiv_eq] at h1
      rw [h1, hNd y hy]
      rfl
    have h1 : derivCoord l u y = zd y • derivCoord l (fun y => Z (phi col ε y)) y +
        derivCoord l zd y • Z (phi col ε y) := by
      unfold derivCoord
      rw [hu, fderiv_fun_smul ((szd y hy).differentiableAt (by simp))
        ((sZΦ y hy).differentiableAt (by simp))]
      rfl
    rw [h1, smul_add, smul_comm, hchain, smul_smul, smul_eq_mul]
  have hεδ : ε ≤ (1 + col.radius) * (ε / (ε + δ)) := by
    have h1 : ε + δ ≤ 1 + col.radius := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (1 + col.radius)]
    exact mul_le_mul_of_nonneg_left h1 hε0.le
  have hfr : 0 ≤ ε / (ε + δ) := by positivity
  have hB : c * (2 ^ a * Cz * K * Θ * ((1 + CD) * (ε / (ε + δ)) + ε)) ≤ C2 * Θ * (ε / (ε + δ)) := by
    have h1 : (1 + CD) * (ε / (ε + δ)) + ε ≤ ((1 + CD) + (1 + col.radius)) * (ε / (ε + δ)) := by
      rw [add_mul]
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hc0).trans (le_of_eq ?_)
    rw [hC2]
    ring
  have hd' := hc u ε _ x (su x hxN) hε0.le
    (show 0 ≤ 2 ^ a * Cz * K * Θ * ((1 + CD) * (ε / (ε + δ)) + ε) by positivity) hder (ssing u su)
  refine ⟨su x hxN, ?_, fun i hi hia => ?_⟩
  · refine (ju.norm_apply rfl).trans ?_
    have e : 2 ^ a * Cz * (K * Θ) = C1 * Θ := by
      rw [hC1]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC20) hΘ
  · refine (hd' i hi (by omega)).trans (hB.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC10) hΘ) hfr

/-- A function of `x` alone with length `s ≥ ε + δ`. -/
private theorem slow_good {ε δ s Θ : ℝ} {a : ℕ} {v : Field d m} {x : Point d} (hε0 : 0 < ε) (hδ0 : 0 ≤ δ)
    (hεs : ε + δ ≤ s) (hΘ : 0 ≤ Θ) {S : Set (Point d)} (hv : SmoothNear S v) (hxc : x ∈ S)
    (hpt : PointBound a s x Θ fun z => v z.1) : Good ε δ a Θ v x := by
  have hs0 : 0 < s := by linarith
  have hεs' : ε ≤ s := by linarith
  have sv : ContDiffAt ℝ ∞ (v) x := Stages.smoothNear_contDiffAt hv hxc
  have s1 : SmoothNear ({x} ×ˢ univ) fun z : Point d × Point d => v z.1 :=
    hv.comp_mapsTo (Stages.smoothNear_of_contDiff contDiff_fst) fun z hz =>
      (mem_singleton_iff.1 hz.1) ▸ hxc
  have hval : ‖v x‖ ≤ Θ := hpt.norm_apply (z := (x, 0)) ⟨rfl, mem_univ _⟩
  refine ⟨sv, hval, fun i hi hia => ?_⟩
  -- the sharper bound with the factor `ε / s`
  have h3 : ε ^ i * ‖iteratedFDeriv ℝ i (v) x‖ ≤ Θ * (ε / s) := by
    have h4 := (hpt.slowScale_fst s1 0).of_le (r' := i) (by omega)
    have h5 := (JetBound.smul_id_iff.1 h4) i le_rfl x ⟨rfl, mem_univ _⟩
    rw [abs_of_pos hs0] at h5
    have h6 : ε ^ i ≤ s ^ i * (ε / s) := by
      have e : s ^ i * (ε / s) = s ^ (i - 1) * ε := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        field_simp
      rw [e]
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0.le hεs' _) hε0.le
    refine (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h5 (div_nonneg hε0.le hs0.le)
  exact h3.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε0.le (by linarith) hεs) hΘ)

/-- The two terms with the cell functions `K_j` and `K_{j+1}`. -/
private theorem cell_good (col : Collar Ω) (hd : 2 ≤ d) {a j : ℕ} {Ce Ce' q Θj Θp s : ℝ} (hCe0 : 0 ≤ Ce)
    (hCe'0 : 0 ≤ Ce')
    (hCe : ∀ (ε w : ℝ), 0 < ε → ε ≤ 1 → ε ≤ w → ∀ x ∈ col.region, |col.depth x / w| ≤ 2 →
      JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Ce) (fun x => col.η (col.depth x / w)))
    (hCe' : ∀ (ε w : ℝ), 0 < ε → ε ≤ 1 → ε ≤ w → ∀ x ∈ col.region, |col.depth x / w| ≤ 2 →
      JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Ce')
        (fun x => (fun t => 1 - col.η t) (col.depth x / w)))
    (hq0' : 0 < q) (hq1 : q ≤ 1) (hεr : q ^ 4 ≤ col.radius / 4) {x : Point d} (hx : x ∈ Ω.interior)
    (hs : s = q ^ 3 + Ω.dist x) (hΘj : 0 ≤ Θj) (hΘp : 0 ≤ Θp) {K Kn : TwoScale d m}
    (hKs : SmoothNear (Stages.closedSet Ω) K) (hKn : SmoothNear (Stages.closedSet Ω) Kn)
    (jK : JetBound ((q ^ 4) • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Θj * (q ^ 4 / s))
      (fun y => Kn (y, (q ^ 4)⁻¹ • y)))
    (jKp : (K = 0 ∧ j = 0) ∨ (Θj = Θp * q ∧ JetBound ((q ^ 4) • ContinuousLinearMap.id ℝ (Point d)) a {x}
      (fun _ => Θp * (q ^ 4 / s)) (fun y => K (y, (q ^ 4)⁻¹ • y)))) :
    Good (q ^ 4) (Ω.dist x) a (Θj) (fun y => Kn (y, (q ^ 4)⁻¹ • y)) x ∧
    Good (q ^ 4) (Ω.dist x) a ((2 ^ a * Ce' + 1) * Θj)
      (fun y => (1 - col.η (Ω.dist y / q ^ 4)) • Kn (y, (q ^ 4)⁻¹ • y)) x ∧
    Good (q ^ 4) (Ω.dist x) a (3 * (2 ^ a * Ce) * Θj)
      (fun y => col.η (Ω.dist y / q ^ 4) • K (y, (q ^ 4)⁻¹ • y)) x := by
  have hr0 := col.radius_pos
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ hq0'.le hq1
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have hεs : ε + δ ≤ s := by
    have : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0'.le hq1 (by norm_num)
    linarith
  have hs0 : 0 < s := by
    have : 0 < q ^ 3 := by positivity
    linarith
  have hxc : x ∈ closure Ω.interior := subset_closure hx
  set c2 : ℝ := 2 ^ a * Ce' with hc2
  set c3 : ℝ := 3 * (2 ^ a * Ce) with hc3
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have sK : ∀ {G : TwoScale d m}, SmoothNear (Stages.closedSet Ω) G →
      ContDiffAt ℝ ∞ (fun y => G (y, ε⁻¹ • y)) x := fun hG => contDiffAt_twoScale hG ε hx
  have sKs : ∀ {G : TwoScale d m}, SmoothNear (Stages.closedSet Ω) G →
      SmoothNear {x} fun y => G (y, ε⁻¹ • y) := fun hG =>
    smoothNear_twoScale hG ε (singleton_subset_iff.2 hxc)
  have gK : Good ε δ a Θj (fun y => Kn (y, ε⁻¹ • y)) x := by
    refine Good.of_jet (sK hKn) jK hε0 hδ0 hΘj ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε0.le (by linarith) hεs) hΘj
  have hcut : δ ≤ 2 * ε → x ∈ col.region ∧ |col.depth x / ε| ≤ 2 ∧
      ∀ᶠ y in 𝓝 x, Ω.dist y = col.depth y := by
    intro h
    have hxr : x ∈ col.region := (mem_region_iff hd x).2 (by rw [← hδ]; linarith)
    have hdep : col.depth x = δ := (dist_eq_depth hxr hxc).symm
    refine ⟨hxr, ?_, ?_⟩
    · rw [hdep, abs_of_nonneg (div_nonneg hδ0 hε0.le), div_le_iff₀ hε0]
      exact h
    · filter_upwards [isOpen_region.mem_nhds hxr, (Collar.isOpen_domain Ω).mem_nhds hx] with y hy hyi
      exact dist_eq_depth hy (subset_closure hyi)
  have hfar : 2 * ε < δ → ∀ᶠ y in 𝓝 x, col.η (Ω.dist y / ε) = 0 := by
    intro h
    filter_upwards [(isOpen_lt continuous_const (continuous_dist Ω)).mem_nhds (show x ∈ {y | 2 * ε < Ω.dist y}
      from h)] with y hy
    refine col.η_spec.2 _ ?_
    rw [le_div_iff₀ hε0]
    exact le_of_lt hy
  have hcutprod : ∀ (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (C : ℝ),
      (x ∈ col.region → JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => C)
        (fun y => ξ (col.depth y / ε))) → x ∈ col.region → (∀ᶠ y in 𝓝 x, Ω.dist y = col.depth y) →
      ∀ G : TwoScale d m, SmoothNear (Stages.closedSet Ω) G → ∀ B : ℝ,
        JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => B) (fun y => G (y, ε⁻¹ • y)) →
        JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => 2 ^ a * C * B)
          (fun y => ξ (Ω.dist y / ε) • G (y, ε⁻¹ • y)) ∧
        ContDiffAt ℝ ∞ (fun y => ξ (Ω.dist y / ε) • G (y, ε⁻¹ • y)) x := by
    intro ξ hξ C hj1 hxr hnear G hG B hj2
    have s1 : SmoothNear {x} fun y => ξ (col.depth y / ε) :=
      smoothNear_cut ξ hξ ε _ (singleton_subset_iff.2 hxr)
    have e : (fun y => ξ (Ω.dist y / ε) • G (y, ε⁻¹ • y)) =ᶠ[𝓝 x]
        fun y => ξ (col.depth y / ε) • G (y, ε⁻¹ • y) := by
      filter_upwards [hnear] with y hy
      rw [hy]
    refine ⟨((hj1 hxr).smul hj2 s1 (sKs hG)).congr_near fun z hz => mem_singleton_iff.1 hz ▸ e, ?_⟩
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact (Stages.smoothNear_contDiffAt s1 rfl).smul (sK hG)
  have gtail : Good ε δ a ((c2 + 1) * Θj)
      (fun y => (1 - col.η (Ω.dist y / ε)) • Kn (y, ε⁻¹ • y)) x := by
    rcases le_or_gt δ (2 * ε) with h | h
    · obtain ⟨hxr, hR2, hnear⟩ := hcut h
      obtain ⟨hjet, hsm⟩ := hcutprod (fun t => 1 - col.η t) (contDiff_const.sub col.smooth_cutoffs.2.2) Ce'
        (fun hxr => hCe' ε ε hε0 hε1 le_rfl x hxr hR2) hxr hnear Kn hKn _ jK
      refine Good.of_jet hsm hjet hε0 hδ0 (mul_nonneg (by positivity) hΘj) ?_
      have h1 : ε / s ≤ ε / (ε + δ) := div_le_div_of_nonneg_left hε0.le (by linarith) hεs
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hΘj) (by positivity)).trans ?_
      rw [← hc2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΘj)
        (div_nonneg hε0.le (by linarith))
    · refine (gK.congr ?_).mono hε0.le hδ0 (le_mul_of_one_le_left hΘj (by linarith))
      filter_upwards [hfar h] with y hy
      rw [hy, sub_zero, one_smul]
  have ghead : Good ε δ a (c3 * Θj) (fun y => col.η (Ω.dist y / ε) • K (y, ε⁻¹ • y)) x := by
    have hc3Θ : 0 ≤ c3 * Θj := mul_nonneg hc30 hΘj
    have hzero : (∀ᶠ y in 𝓝 x, col.η (Ω.dist y / ε) • K (y, ε⁻¹ • y) = 0) →
        Good ε δ a (c3 * Θj) (fun y => col.η (Ω.dist y / ε) • K (y, ε⁻¹ • y)) x := fun h =>
      (Good.zero hε0.le hδ0 hc3Θ).congr h
    rcases jKp with ⟨hK0, -⟩ | ⟨hΘq, jKp⟩
    · refine hzero (Eventually.of_forall fun y => ?_)
      rw [hK0]
      exact smul_zero _
    rcases le_or_gt δ (2 * ε) with h | h
    · obtain ⟨hxr, hR2, hnear⟩ := hcut h
      obtain ⟨hjet, hsm⟩ := hcutprod col.η col.smooth_cutoffs.2.2 Ce
        (fun hxr => hCe ε ε hε0 hε1 le_rfl x hxr hR2) hxr hnear K hKs _ jKp
      refine Good.of_jet hsm hjet hε0 hδ0 hc3Θ ?_
      have h1 : Θp * (ε / s) ≤ Θj := by
        have h2 : ε / s ≤ q := by
          rw [div_le_iff₀ hs0]
          have : q ^ 4 = q * q ^ 3 := by ring
          rw [hε, this]
          exact mul_le_mul_of_nonneg_left (by linarith) hq0'.le
        rw [hΘq]
        exact mul_le_mul_of_nonneg_left h2 hΘp
      have h3 : 1 ≤ 3 * (ε / (ε + δ)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      refine (le_mul_of_one_le_right (mul_nonneg (by positivity) hΘj) h3).trans (le_of_eq ?_)
      rw [hc3]
      ring
    · refine hzero ?_
      filter_upwards [hfar h] with y hy
      rw [hy, zero_smul]
  exact ⟨gK, gtail, ghead⟩

/-- The sum of the layers. -/
private theorem layers_good (col : Collar Ω) (hd : 2 ≤ d) {a j L k σ : ℕ} {q H Θj Cz : ℝ} {Hs : ℕ → ℝ}
    {P : Patches d} {E : Fields d m P} (hP : AdmissibleTo col q L k H Hs σ P) (hj : j ≤ L) (hq0' : 0 < q)
    (hΘj : 0 ≤ Θj) (hCz0 : 0 ≤ Cz)
    (lZ : ∀ α, P.birth α ≤ j → IsLayerField col (P.support Ω α) (E.Z α j)) {x : Point d} (hx : x ∈ Ω.interior)
    (gα : Ω.dist x ≤ col.radius / 2 → ∀ α, P.birth α ≤ j → Good (q ^ 4) (Ω.dist x) a (Cz * Θj)
      (fun y => col.ζ (Ω.dist y) • E.Z α j (col.foot y, (q ^ 4)⁻¹ • y, Ω.dist y / q ^ 4)) x) :
    Good (q ^ 4) (Ω.dist x) a ((L + 1) * max H 1 * Cz * Θj) (fun y => col.ζ (Ω.dist y) •
      ∑ α with P.birth α ≤ j, E.Z α j (col.foot y, (q ^ 4)⁻¹ • y, Ω.dist y / q ^ 4)) x := by
  have hr0 := col.radius_pos
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  set c4 : ℝ := (L + 1) * max H 1 * Cz with hc4
  have hc40 : 0 ≤ c4 := by
    have : (0 : ℝ) ≤ max H 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hc4Θ : 0 ≤ c4 * Θj := mul_nonneg hc40 hΘj
  rcases lt_or_ge (col.radius / 2) δ with h | h
  · refine (Good.zero hε0.le hδ0 hc4Θ).congr ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_dist Ω)).mem_nhds
      (show x ∈ {y | col.radius / 2 < Ω.dist y} from h)] with y hy
    have : col.ζ (Ω.dist y) = 0 := col.ζ_spec.2 _ (hy.le.trans (le_abs_self _))
    rw [this, zero_smul]
    rfl
  have hxr : x ∈ col.region := (mem_region_iff hd x).2 (by rw [← hδ]; linarith)
  set I := (near Ω P j (col.foot x)) with hI
  have hmem : ∀ α ∈ I, P.birth α ≤ j := fun α hα => by
    simp only [hI, near, Finset.mem_filter] at hα
    exact hα.2.1
  have gα' : ∀ α ∈ I, Good ε δ a (Cz * Θj) (fun y => col.ζ (Ω.dist y) •
      E.Z α j (col.foot y, ε⁻¹ • y, Ω.dist y / ε)) x := fun α hα => gα h α (hmem α hα)
  have gs := Good.sum I gα' hε0.le hδ0
  have hcard : (I.card : ℝ) ≤ (L + 1) * max H 1 := by
    refine (card_near hP hj _).trans ?_
    have h1 : ((j : ℝ) + 1) ≤ L + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have h2 : ((j : ℝ) + 1) * H ≤ (j + 1) * max H 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one (le_max_right _ _)))
  refine (gs.mono hε0.le hδ0 ?_).congr ?_
  · rw [hc4, mul_assoc _ Cz]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hCz0 hΘj)
  have hnot : ∀ᶠ y in 𝓝 x, ∀ α ∈ ({α | P.birth α ≤ j} : Finset (Fin P.card)), α ∉ I →
      E.Z α j (col.foot y, ε⁻¹ • y, col.depth y / ε) = 0 := by
    rw [eventually_all_finset]
    intro α hα
    by_cases hαI : α ∈ I
    · exact Eventually.of_forall fun _ h => (h hαI).elim
    have hα' := (Finset.mem_filter.1 hα).2
    have hns : col.foot x ∉ P.support Ω α := fun h' => hαI (by
      simp only [hI, near, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hα', h'⟩)
    have := eventually_zero_of_not_mem (S := P.support Ω α) isClosed_closure hε0 (lZ α hα') hxr hx hns
    exact this.mono fun y hy _ => hy
  filter_upwards [hnot, isOpen_region.mem_nhds hxr, (Collar.isOpen_domain Ω).mem_nhds hx] with y hy hyr hyi
  have hdy := dist_eq_depth hyr (subset_closure hyi)
  rw [Finset.sum_apply, Finset.smul_sum]
  refine (Finset.sum_subset (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem α hα⟩)
    fun α hα hαI => ?_).symm
  rw [hdy, hy α hα hαI, smul_zero]

/-- **Expansion paper, Lemma 8.1.** -/
public theorem _root_.BoundaryLayers.Expansion.TermBounds.of_inputs (hR : Expansion.RecursionBounds.Stmt) :
    Expansion.TermBounds.Stmt := by
  have hC : Expansion.LayerChain.Stmt := Expansion.LayerChain.proof
  have hD : Expansion.DefectBound.Stmt := Expansion.DefectBound.proof
  intro d m Ω col ell hd hell L a σ
  obtain ⟨k, hk⟩ := hR Ω col ell hd hell L σ (a + 3) (L + 1)
  refine ⟨k, fun M₀ H Hs hM₀ => ?_⟩
  obtain ⟨C0, hC0, q0, hq0, hbounds⟩ := hk M₀ H Hs hM₀
  obtain ⟨CD, hCD, hdef⟩ := hD (m := m) Ω col hd (max H 1) (le_max_right _ _) σ a
  obtain ⟨Cz, hCz0, hCz⟩ := layer_good (m := m) col hC hd a CD hCD.le
  obtain ⟨Ce, hCe0, hCe⟩ := cutoff_comp col col.η col.smooth_cutoffs.2.2 2 a
  obtain ⟨Ce', hCe'0, hCe'⟩ := cutoff_comp col (fun t => 1 - col.η t)
    (contDiff_const.sub col.smooth_cutoffs.2.2) 2 a
  have hr0 := col.radius_pos
  set c2 : ℝ := 2 ^ a * Ce' with hc2
  set c3 : ℝ := 3 * (2 ^ a * Ce) with hc3
  set c4 : ℝ := (L + 1) * max H 1 * Cz with hc4
  set Ct : ℝ := 1 + c3 + (c2 + 1) + c4 with hCt
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have hc40 : 0 ≤ c4 := by
    have : (0 : ℝ) ≤ max H 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hCt0 : 0 < Ct := by positivity
  refine ⟨Ct * C0, mul_pos hCt0 hC0, min q0 (min 1 (col.radius / 4)),
    lt_min hq0 (lt_min one_pos (by positivity)), ?_⟩
  intro A χ hA hAs hAk hχ q hq P hP f g N hf hg hfN hgN E hE j hj
  have hq0' : 0 < q := hq.1
  have hqq0 : q < q0 := hq.2.trans_le (min_le_left _ _)
  have hq1 : q ≤ 1 := (hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ hq0'.le hq1
  have hεr : ε ≤ col.radius / 4 := by
    have h1 : q ^ 4 ≤ q := by simpa using pow_le_pow_of_le_one hq0'.le hq1 (show 1 ≤ 4 by norm_num)
    exact h1.trans (hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hB := hbounds A χ hA hAs hAk hχ q ⟨hq0', hqq0⟩ P hP f g N hf hg hfN hgN E hE
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hfN 0 (Nat.zero_le _) x (subset_closure hx) 0)
  refine ⟨smooth_term hd hχ hE hε0 hεr hj fun α hα => ((hB j hj).2.2 α hα).layer_field.1.1.smooth,
    fun p hp => term_boundary hE hP hj hp, ?_⟩
  intro u hu x hx
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  set s : ℝ := q ^ 3 + δ with hs
  have hεs : ε + δ ≤ s := by
    have : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0'.le hq1 (by norm_num)
    linarith
  have hs0 : 0 < s := by
    have : 0 < q ^ 3 := by positivity
    linarith
  have hεs' : ε ≤ s := by linarith
  set Θ : ℕ → ℝ := fun n => C0 * N * q ^ n with hΘ
  have hΘ0 : ∀ n, 0 ≤ Θ n := fun n => by
    have := hC0.le
    positivity
  have hxc : x ∈ closure Ω.interior := subset_closure hx
  have hlen : ∀ n, IsLength Ω q P n x s := fun n => Or.inl rfl
  -- the interior functions
  have jK : ∀ n ≤ L, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Θ n * (ε / s))
      (fun y => E.K (n + 1) (y, ε⁻¹ • y)) := by
    intro n hn
    have h := ((hB n hn).1.cell x hxc s (hlen n)).of_le (r' := a) (by omega)
    exact comp_twoScale hε0 hεs' h (smoothNear_mono (Stages.smoothNear_K hχ hE (by omega))
      (prod_mono (singleton_subset_iff.2 hxc) subset_rfl))
  have gv : Good ε δ a (Θ j) (E.v j) x :=
    slow_good hε0 hδ0 hεs (hΘ0 j) (hE.bulk_smooth j hj) hxc (((hB j hj).1.bulk x hxc s (hlen j)).of_le (by omega))
  have hK := fun n (hn : n ≤ L + 1) => Stages.smoothNear_K hχ hE hn
  have jKp : (E.K j = 0 ∧ j = 0) ∨ (Θ j = Θ (j - 1) * q ∧
      JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => Θ (j - 1) * (ε / s))
        (fun y => E.K j (y, ε⁻¹ • y))) := by
    obtain _ | n := j
    · exact Or.inl ⟨hE.cell_start, rfl⟩
    refine Or.inr ⟨?_, jK n (by omega)⟩
    simp only [hΘ, Nat.add_sub_cancel, pow_succ]
    ring
  obtain ⟨gK, gtail, ghead⟩ := cell_good col hd hCe0 hCe'0 hCe hCe' hq0' hq1 hεr hx hs (hΘ0 j) (hΘ0 (j - 1))
    (hK j (by omega)) (hK (j + 1) (by omega)) (jK j hj) jKp
  have glay := layers_good (E := E) col hd (a := a) hP hj hq0' (hΘ0 j) hCz0
    (fun α hα => ((hB j hj).2.2 α hα).layer_field.1.1) hx (fun h α hα => by
      have hpb := (hB j hj).2.2 α hα
      have hfz := frozenPiece hd hP ⟨hq0', hq1⟩ α
      exact hCz q (P.scale α) (Θ j) (P.ref α) (P.support Ω α) (E.Z α j) (E.Q α j) (a + 3) (L + 1) hq0' hq1 hεr
        hfz.scale.1 hfz.scale.2 (hΘ0 j) hfz.unit (by omega) (by omega) hpb.layer_field.1 hpb.step
        (fun i => ⟨(hdef q _ _ _ hfz _ hpb.layer_field.1.1 i).1, (hdef q _ _ _ hfz _ hpb.layer_field.1.1 i).2.1⟩)
        x hx h)
  have hfinal : ∀ {Θ' : ℝ} {w : Field d m}, Good ε δ a Θ' w x → Θ' ≤ Ct * C0 * N * q ^ j →
      ‖w x‖ ≤ Ct * C0 * N * q ^ j ∧ ∀ i, 1 ≤ i → i ≤ a →
        (ε + δ) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i w x‖ ≤ Ct * C0 * N * q ^ j := fun h h' =>
    (h.mono hε0.le hδ0 h').final hε0 hδ0
  have hCtΘ : ∀ c : ℝ, c ≤ Ct → c * Θ j ≤ Ct * C0 * N * q ^ j := fun c hc => by
    refine (mul_le_mul_of_nonneg_right hc (hΘ0 j)).trans (le_of_eq ?_)
    simp only [hΘ]
    ring
  rcases hu with rfl | rfl | rfl
  · have gt := ((gv.add ghead hε0.le).add gtail hε0.le).add glay hε0.le
    refine hfinal (w := term col ε P E j) (gt.congr (Eventually.of_forall fun y => rfl)) ?_
    have e : Θ j + c3 * Θ j + (c2 + 1) * Θ j + c4 * Θ j = Ct * Θ j := by
      rw [hCt]
      ring
    rw [e]
    exact hCtΘ Ct le_rfl
  · refine hfinal (w := fun y => E.K (j + 1) (y, ε⁻¹ • y)) gK ?_
    have h1 : (1 : ℝ) ≤ Ct := by linarith
    simpa using hCtΘ 1 h1
  · exact hfinal (w := fun y => (1 - col.η (Ω.dist y / ε)) • E.K (j + 1) (y, ε⁻¹ • y)) gtail (hCtΘ (c2 + 1) (by linarith))

end BoundaryLayers.Residual
