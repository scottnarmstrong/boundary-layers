/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Chart
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Composition
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! Estimates up to the boundary in a smooth bounded domain without convexity, obtained from the estimates for
the half-space and the whole space of the library by the flattening shears. Expansion paper, (4.3). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology Nat

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d m : ℕ}

private theorem scaled_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {R s M : ℝ} {S T : Set (Point d)} {u : Point d → F} (hR : 0 ≤ R) (hRs : R ≤ s) (hTS : T ⊆ S)
    (h : ScaledDerivBound k s S M u) : ScaledDerivBound k R T M u := fun j hj x hx =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRs j) (norm_nonneg _)).trans
    (h j hj x (hTS hx))

private theorem scaled_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {R s M K : ℝ} {S T : Set (Point d)} {u : Point d → F} {ψ : Point d → Point d}
    (hR : 0 < R) (hRs : R ≤ s) (hs : s ≤ 1) (h : ScaledDerivBound k s S M u)
    (su : SmoothNear S u) (hψs : ContDiff ℝ ∞ ψ) (hmap : MapsTo ψ T S) (hK : 1 ≤ K)
    (hψ : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K) :
    ScaledDerivBound k R T (k ! * K ^ k * M) (fun z => u (ψ z)) := by
  have hs0 : 0 < s := hR.trans_le hRs
  have hj := JetBound.comp_smooth_smul (L' := R • ContinuousLinearMap.id ℝ (Point d))
    (ψ := ψ) (S' := T) (D := K) hs0
    ((JetBound.smul_id_iff_scaledDerivBound hs0.le).2 h) su
    ⟨univ, isOpen_univ, subset_univ _, hψs.contDiffOn⟩ hmap hK (fun i hi hik z _ => by
      rw [norm_compContinuousLinearMap_smul_id, abs_of_pos hR]
      have h1 : R ^ i ≤ s :=
        (pow_le_of_le_one hR.le (hRs.trans hs) (by omega)).trans hRs
      have h2 : ‖iteratedFDeriv ℝ i ψ z‖ ≤ K ^ i :=
        (hψ i hi hik z).trans (le_self_pow₀ hK (by omega))
      exact mul_le_mul h1 h2 (norm_nonneg _) hs0.le)
  exact (JetBound.smul_id_iff_scaledDerivBound hR.le).1 hj

private theorem memLp_of_smoothNear {S : Set (Point d)} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) {u : Field d m} (hu : SmoothNear (closure S) u) :
    MemLp u 2 (volume.restrict S) := by
  obtain ⟨U, _, hSU, huU⟩ := hu
  have hc : IsCompact (closure S) := hb.isCompact_closure
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (huU.continuousOn.mono hSU)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine MemLp.of_bound ((huU.continuousOn.mono (subset_closure.trans hSU)).aestronglyMeasurable hS)
    C ?_
  exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => hC x (subset_closure hx))

private theorem lpNorm_mono_set {F : Type*} [NormedAddCommGroup F] {S T : Set (Point d)}
    {u : Point d → F} (hST : S ⊆ T) (hu : MemLp u 2 (volume.restrict T)) :
    lpNorm u 2 (volume.restrict S) ≤ lpNorm u 2 (volume.restrict T) := by
  have hle : volume.restrict S ≤ volume.restrict T := Measure.restrict_mono_set _ hST
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.ne (eLpNorm_mono_measure u hle)

private theorem final_bound {r i : ℕ} (hi : i ≤ r) {c s K C₁ N N' F₀ h₀ V : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hs : 0 < s) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hN : 0 ≤ N)
    (hNN : N' ≤ N) (hF : 0 ≤ F₀) (hh : 0 ≤ h₀) (hV : 0 ≤ V)
    (h : (c * s) ^ i * V ≤
      K * ((c * s) ^ (-(d : ℝ) / 2) * N' + (c * s) ^ 2 * (C₁ * F₀) + C₁ * h₀)) :
    s ^ i * V ≤ (c⁻¹ ^ r * K * (c ^ (-(d : ℝ) / 2) + C₁) + 1) *
      (s ^ (-(d : ℝ) / 2) * N + s ^ 2 * F₀ + h₀) := by
  set X := s ^ (-(d : ℝ) / 2) * N + s ^ 2 * F₀ + h₀ with hX
  have hsN : 0 ≤ s ^ (-(d : ℝ) / 2) * N := mul_nonneg (by positivity) hN
  have hsF : 0 ≤ s ^ 2 * F₀ := by positivity
  have hX0 : 0 ≤ X := by positivity
  set e := c ^ (-(d : ℝ) / 2) with he
  have he0 : 0 ≤ e := by positivity
  have hin : (c * s) ^ (-(d : ℝ) / 2) * N' + (c * s) ^ 2 * (C₁ * F₀) + C₁ * h₀ ≤ (e + C₁) * X := by
    have h1 : (c * s) ^ (-(d : ℝ) / 2) * N' ≤ e * (s ^ (-(d : ℝ) / 2) * N) := by
      rw [Real.mul_rpow hc.le hs.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNN (by positivity)) he0
    have h2 : (c * s) ^ 2 * (C₁ * F₀) ≤ C₁ * (s ^ 2 * F₀) := by
      have : (c * s) ^ 2 ≤ s ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hs.le hc1) 2
      calc (c * s) ^ 2 * (C₁ * F₀) ≤ s ^ 2 * (C₁ * F₀) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have h3 : e * (s ^ (-(d : ℝ) / 2) * N) ≤ e * X :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h4 : C₁ * (s ^ 2 * F₀) + C₁ * h₀ ≤ C₁ * X := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hC₁
    linarith
  have hsi : s ^ i = c⁻¹ ^ i * (c * s) ^ i := by
    rw [← mul_pow, inv_mul_cancel_left₀ hc.ne']
  have hci : c⁻¹ ^ i ≤ c⁻¹ ^ r := pow_le_pow_right₀ ((one_le_inv₀ hc).2 hc1) hi
  calc s ^ i * V = c⁻¹ ^ i * ((c * s) ^ i * V) := by rw [hsi, mul_assoc]
    _ ≤ c⁻¹ ^ r * (K * ((e + C₁) * X)) :=
        mul_le_mul hci (h.trans (mul_le_mul_of_nonneg_left hin hK)) (by positivity) (by positivity)
    _ = (c⁻¹ ^ r * K * (e + C₁)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX0

/-- A ball around a point of the closure which does not come close to the boundary lies in the domain. -/
private theorem ball_subset_of_far {U : Set (Point d)} (hU : IsOpen U) {x : Point d} {t : ℝ}
    (ht : 0 < t) (hx : x ∈ closure U) (h : ∀ q ∈ frontier U, t ≤ dist x q) : ball x t ⊆ U := by
  refine (convex_ball x t).isPreconnected.subset_of_closure_inter_subset hU ?_ ?_
  · obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx t ht
    exact ⟨y, by rwa [mem_ball, dist_comm], hy⟩
  · rintro y ⟨hy, hyt⟩
    by_contra hyU
    have hf : y ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hy, hyU⟩
    have := h y hf
    rw [mem_ball, dist_comm] at hyt
    linarith

/-- Local estimates for all derivatives up to the boundary. Expansion paper, (4.3). -/
public theorem _root_.BoundaryLayers.Expansion.DomainLocal.proof : Expansion.DomainLocal.Stmt := by
  intro d m Ω r hd
  refine ⟨r + d + 5, fun ell M hell hM => ?_⟩
  set k := r + d + 5 with hk
  obtain ⟨Ω₀, -⟩ := UnitBallDomain.proof d hd
  obtain ⟨ι, _, S, δ, hδ, hflat⟩ := exists_atlas Ω
  -- uniform bounds of the charts
  have hmaps := fun a => (S a).exists_bound_maps (k + 1)
  choose Km hKm1 hKm using hmaps
  have hjacs := fun a => (S a).exists_bound_jac k
  choose Kj hKj0 hKj using hjacs
  have hfd := fun a => (S a).bound 1
  choose Kf hKf using hfd
  set K : ℝ := 1 + ∑ a, |Km a| with hKdef
  set J : ℝ := ∑ a, |Kj a| with hJdef
  set W : ℝ := ∑ a, |Kf a| with hWdef
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKma : ∀ a, Km a ≤ K := fun a => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun a => |Km a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one))
  have hKja : ∀ a, Kj a ≤ J := fun a => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |Kj a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  have hKfa : ∀ a x, ‖fderiv ℝ (S a).a x‖ ≤ W := fun a x => by
    rw [← norm_iteratedFDeriv_one]
    exact (hKf a x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |Kf a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
  set C₁ : ℝ := k ! * K ^ k with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set Cc : ℝ := (d : ℝ) * d * (2 ^ k * (2 ^ k * J * (C₁ * M)) * J) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  -- the two estimates of the library
  obtain ⟨Ci, hCi, hint⟩ := LocalSmoothEstimate.proof (m := m) Ω₀ r hd ell M hell hM
  obtain ⟨Cb, hCb, hbdry⟩ := LocalSmoothEstimate.proof (m := m) Ω₀ r hd (ell / (1 + W) ^ 2) Cc
    (div_pos hell (by positivity)) hCc0
  set τ : ℝ := min δ 1 / 4 with hτ
  set c : ℝ := min δ 1 / (4 * K) with hc
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 4 := by
    have := min_le_right δ 1
    rw [hτ]; linarith
  have hc0 : 0 < c := by positivity
  have hcK : c * K = τ := by rw [hc, hτ]; field_simp
  have hcτ : c ≤ τ := hcK ▸ le_mul_of_one_le_right hc0.le hK1
  set Ai : ℝ := τ⁻¹ ^ r * Ci * (τ ^ (-(d : ℝ) / 2) + 1) + 1 with hAi
  set Ab : ℝ := c⁻¹ ^ r * (r ! * K ^ r * Cb) * (c ^ (-(d : ℝ) / 2) + C₁) + 1 with hAb
  have hAi0 : 0 < Ai := by positivity
  have hAb0 : 0 < Ab := by positivity
  refine ⟨Ai + Ab, add_pos hAi0 hAb0, ?_⟩
  intro B p s F h u F₀ h₀ hp hs hs1 hB hBs hBb hu hF hh hFb hhb hF₀ hh₀ heq htr i hi x hx
  obtain ⟨hxΩ, hxp⟩ := hx
  rw [mem_ball] at hxp
  have hΩ := isOpen_interior Ω
  set Q := Ω.interior ∩ ball p s with hQ
  have hQm : MeasurableSet Q := (hΩ.inter isOpen_ball).measurableSet
  have huL : MemLp u 2 (volume.restrict Q) :=
    memLp_of_smoothNear hQm (Ω.bounded.subset inter_subset_left) hu
  have hnorm : normLp 2 (volume.restrict Q) u = lpNorm u 2 (volume.restrict Q) := by
    rw [normLp, exponent, ENNReal.ofReal_ofNat]
  rw [hnorm]
  set N := lpNorm u 2 (volume.restrict Q) with hN
  have hN0 : 0 ≤ N := lpNorm_nonneg
  set X := s ^ (-(d : ℝ) / 2) * N + s ^ 2 * F₀ + h₀ with hX
  have hX0 : 0 ≤ X := add_nonneg (add_nonneg (mul_nonneg (by positivity) hN0) (by positivity)) hh₀
  have hτs : τ * s ≤ s / 4 := by
    have := mul_le_mul_of_nonneg_right hτ1 hs.le
    linarith
  by_cases hfar : ∀ q ∈ frontier Ω.interior, τ * s ≤ dist x q
  · -- interior ball
    set R := τ * s with hR
    have hR0 : 0 < R := mul_pos hτ0 hs
    have hRs : R ≤ s := by linarith
    have hsubΩ : ball x R ⊆ Ω.interior := ball_subset_of_far hΩ hR0 hxΩ hfar
    have hsub : ball x R ⊆ Q := fun y hy => ⟨hsubΩ hy, by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle y x p]⟩
    have hsubc : ball x R ⊆ closure Ω.interior ∩ ball p s :=
      fun y hy => ⟨subset_closure (hsub hy).1, (hsub hy).2⟩
    have mono : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E},
        SmoothNear (closure Ω.interior ∩ ball p s) f → SmoothNear (ball x R) f := by
      intro E _ _ f ⟨U, hU, hsU, hf⟩
      exact ⟨U, hU, hsubc.trans hsU, hf⟩
    have huR : SmoothNear (closure (ball x R)) u := by
      obtain ⟨U, hU, hsU, hf⟩ := hu
      exact ⟨U, hU, (closure_mono hsub).trans hsU, hf⟩
    have huniv : closure (univ : Set (Point d)) ∩ ball x R = ball x R := by
      rw [closure_univ, univ_inter]
    have hxR : x ∈ closure (univ : Set (Point d)) ∩ ball x (R / 2) := by
      rw [closure_univ, univ_inter]
      exact mem_ball_self (by positivity)
    have hres := hint univ (fun _ => 0) (Or.inr (Or.inr rfl)) .dirichlet x R B F 0 u F₀ 0
      (by rw [closure_univ]; trivial) hR0 (Or.inr (Or.inl rfl)) hB hF₀ le_rfl
      (fun a b α β => by rw [huniv]; exact mono (hBs a b α β))
      (fun a b α β => by
        rw [huniv]
        exact scaled_mono hR0.le hRs hsubc (hBb a b α β))
      (by rwa [univ_inter]) (by unfold SmoothPatch; rw [huniv]; exact mono hF)
      (by
        unfold SmoothPatch
        exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩)
      (by rw [huniv]; exact scaled_mono hR0.le hRs hsubc hFb)
      (fun j _ y _ => by
        rw [show (0 : Field d m) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simp)
      (by rw [univ_inter]; exact heq.mono hsub)
      (by
        change EqOn u 0 (frontier univ ∩ ball x R)
        rw [frontier_univ, empty_inter]
        exact eqOn_empty _ _)
    have hb := hres.2 i hi x hxR
    have hNR : lpNorm u 2 (volume.restrict (ball x R)) ≤ N := lpNorm_mono_set hsub huL
    have hfin := final_bound (d := d) (r := r) (i := i) hi (c := τ) (s := s) (K := Ci) (C₁ := 1)
      (N := N) (N' := lpNorm u 2 (volume.restrict (ball x R))) (F₀ := F₀) (h₀ := 0)
      (V := ‖iteratedFDeriv ℝ i u x‖) hτ0 (by linarith) hs hCi.le zero_le_one hN0 hNR hF₀ le_rfl
      (norm_nonneg _) (by
        rw [← hR]
        simp only [normLp, exponent, ENNReal.ofReal_ofNat, univ_inter] at hb
        simpa only [one_mul] using hb)
    refine hfin.trans ?_
    rw [← hAi]
    refine mul_le_mul (le_add_of_nonneg_right hAb0.le) ?_ (add_nonneg
      (add_nonneg (mul_nonneg (by positivity) hN0) (by positivity)) le_rfl)
      (add_pos hAi0 hAb0).le
    rw [hX]; linarith
  · -- boundary ball
    push Not at hfar
    obtain ⟨q, hq, hxq⟩ := hfar
    obtain ⟨a, ha⟩ := hflat q hq
    set T := S a with hT
    set R := c * s with hR
    have hR0 : 0 < R := mul_pos hc0 hs
    have hRs : R ≤ s := (mul_le_mul_of_nonneg_right hcτ hs.le).trans (by linarith)
    have hKR : K * R = τ * s := by rw [hR, ← hcK]; ring
    have hτδ : τ ≤ δ / 4 := by rw [hτ]; linarith [min_le_left δ 1]
    have hτsδ : τ * s ≤ δ / 4 := (mul_le_of_le_one_right hτ0.le hs1).trans hτδ
    have hder : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ z, ‖iteratedFDeriv ℝ j T.up z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ j T.down z‖ ≤ K := fun j hj hjk z =>
      ⟨(hKm a j hj hjk z).1.trans (hKma a), (hKm a j hj hjk z).2.trans (hKma a)⟩
    have hlip : ∀ z z', dist (T.up z) (T.up z') ≤ K * dist z z' := by
      intro z z'
      rw [dist_eq_norm, dist_eq_norm]
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w _ => (T.contDiff_up.differentiable (by simp)) w) (fun w _ => ?_)
        (mem_univ z') (mem_univ z)
      rw [← norm_iteratedFDeriv_one]
      exact (hder 1 le_rfl (by omega) w).1
    have hxqδ : x ∈ ball q δ := by rw [mem_ball]; linarith
    set y := T.down x with hy
    have hupy : T.up y = x := T.up_down x
    have hnear : ∀ z ∈ closedBall y R, T.up z ∈ ball q δ ∧ T.up z ∈ ball p s := by
      intro z hz
      rw [mem_closedBall] at hz
      have h1 : dist (T.up z) x ≤ τ * s := by
        rw [← hupy, ← hKR]
        exact (hlip z y).trans (mul_le_mul_of_nonneg_left hz hK0.le)
      constructor
      · rw [mem_ball]
        linarith [dist_triangle (T.up z) x q]
      · rw [mem_ball]
        linarith [dist_triangle (T.up z) x p]
    set D := halfSpace T.ν 0 with hD
    have hDo : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hDc : InDomainClass Ω₀ D (fun _ => T.ν) :=
      Or.inr (Or.inl ⟨T.ν, T.unit, 0, rfl, fun _ _ => rfl⟩)
    have hmem : ∀ z, T.up z ∈ ball q δ → (T.up z ∈ Ω.interior ↔ z ∈ D) := fun z hz => by
      have := ha _ hz
      rwa [T.down_up] at this
    have hyD : y ∈ closure D := by
      have h1 : x ∈ closure (ball q δ ∩ Ω.interior) := isOpen_ball.inter_closure ⟨hxqδ, hxΩ⟩
      have h2 : MapsTo T.down (ball q δ ∩ Ω.interior) D := fun z hz => (ha z hz.1).1 hz.2
      exact h2.closure T.contDiff_down.continuous h1
    have hmapQ : MapsTo T.up (D ∩ ball y R) Q := fun z hz => by
      have h := hnear z (ball_subset_closedBall hz.2)
      exact ⟨(hmem z h.1).2 hz.1, h.2⟩
    have hmapc : MapsTo T.up (closure D ∩ ball y R) (closure Ω.interior ∩ ball p s) := by
      intro z hz
      refine ⟨?_, (hnear z (ball_subset_closedBall hz.2)).2⟩
      have h1 : z ∈ closure (D ∩ ball y R) := by
        rw [inter_comm]
        exact isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
      exact closure_mono inter_subset_left
        (hmapQ.closure T.contDiff_up.continuous h1)
    have sup : ∀ Z : Set (Point d), SmoothNear Z T.up := fun Z =>
      ⟨univ, isOpen_univ, subset_univ _, T.contDiff_up.contDiffOn⟩
    have pull : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E},
        SmoothNear (closure Ω.interior ∩ ball p s) f →
          SmoothNear (closure D ∩ ball y R) (fun z => f (T.up z)) := fun hf =>
      hf.comp_mapsTo (sup _) hmapc
    have hu' : SmoothNear (closure (D ∩ ball y R)) (u ∘ T.up) :=
      hu.comp_mapsTo (sup _) (hmapQ.closure T.contDiff_up.continuous)
    have scomp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E}
        {Mf : ℝ}, SmoothNear (closure Ω.interior ∩ ball p s) f →
        ScaledDerivBound k s (closure Ω.interior ∩ ball p s) Mf f →
          ScaledDerivBound k R (closure D ∩ ball y R) (C₁ * Mf) (fun z => f (T.up z)) := by
      intro E _ _ f Mf hfs hfb
      exact scaled_comp hR0 hRs hs1 hfb hfs T.contDiff_up hmapc hK1
        (fun j hj hjk z => (hder j hj (by omega) z).1)
    have sjac : ∀ a' b', SmoothNear (closure D ∩ ball y R) (fun z => T.jac z a' b') := fun a' b' =>
      ⟨univ, isOpen_univ, subset_univ _, (T.contDiff_jac a' b').contDiffOn⟩
    have bjac : ∀ a' b', JetBound (R • ContinuousLinearMap.id ℝ (Point d)) k
        (closure D ∩ ball y R) (fun _ => J) (fun z => T.jac z a' b') := by
      intro a' b'
      rw [JetBound.smul_id_iff]
      intro j hj z _
      rw [abs_of_pos hR0]
      have h1 : R ^ j ≤ 1 := pow_le_one₀ hR0.le (hRs.trans hs1)
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
        ((hKj a a' b' j hj z).trans (hKja a))
    have hcoeffs : SmoothCoeffNear (closure D ∩ ball y R) (T.coeff B) ∧
        ScaledCoeffBound k R (closure D ∩ ball y R) Cc (T.coeff B) := by
      have key : ∀ i' j' α β,
          SmoothNear (closure D ∩ ball y R) (fun z => T.coeff B z i' j' α β) ∧
            ScaledDerivBound k R (closure D ∩ ball y R) Cc (fun z => T.coeff B z i' j' α β) := by
        intro i' j' α β
        have hb : ∀ a' b', SmoothNear (closure D ∩ ball y R) (fun z => B (T.up z) a' b' α β) :=
          fun a' b' => pull (hBs a' b' α β)
        have h2 : ∀ a' b', SmoothNear (closure D ∩ ball y R)
            (fun z => T.jac z i' a' * B (T.up z) a' b' α β * T.jac z j' b') := fun a' b' =>
          (((sjac i' a').bilinear (hb a' b') (ContinuousLinearMap.mul ℝ ℝ)).bilinear (sjac j' b')
            (ContinuousLinearMap.mul ℝ ℝ))
        have h3 : ∀ a' b', JetBound (R • ContinuousLinearMap.id ℝ (Point d)) k
            (closure D ∩ ball y R) (fun _ => 2 ^ k * (2 ^ k * J * (C₁ * M)) * J)
            (fun z => T.jac z i' a' * B (T.up z) a' b' α β * T.jac z j' b') := by
          intro a' b'
          have h4 := JetBound.mul (bjac i' a')
            ((JetBound.smul_id_iff_scaledDerivBound hR0.le).2
              (scomp (hBs a' b' α β) (hBb a' b' α β))) (sjac i' a') (hb a' b')
          exact JetBound.mul h4 (bjac j' b')
            ((sjac i' a').bilinear (hb a' b') (ContinuousLinearMap.mul ℝ ℝ)) (sjac j' b')
        have s1 : ∀ a', SmoothNear (closure D ∩ ball y R)
            (fun z => ∑ b', T.jac z i' a' * B (T.up z) a' b' α β * T.jac z j' b') := fun a' =>
          SmoothNear.finset_sum _ fun b' _ => h2 a' b'
        have hfun : (fun z => T.coeff B z i' j' α β) =
            fun z => ∑ a', ∑ b', T.jac z i' a' * B (T.up z) a' b' α β * T.jac z j' b' := rfl
        rw [hfun]
        refine ⟨SmoothNear.finset_sum _ fun a' _ => s1 a', ?_⟩
        have h5 := JetBound.finset_sum (L := R • ContinuousLinearMap.id ℝ (Point d)) (r := k)
          (S := closure D ∩ ball y R) Finset.univ
          (Bf := fun _ _ => ∑ _b' : Fin d, 2 ^ k * (2 ^ k * J * (C₁ * M)) * J)
          (f := fun a' z => ∑ b', T.jac z i' a' * B (T.up z) a' b' α β * T.jac z j' b')
          (fun a' _ => JetBound.finset_sum Finset.univ (fun b' _ => h3 a' b')
            (fun b' _ => h2 a' b'))
          (fun a' _ => s1 a')
        refine (JetBound.smul_id_iff_scaledDerivBound hR0.le).1 (h5.mono fun _ _ => le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCc]
        ring
      exact ⟨fun i' j' α β => (key i' j' α β).1, fun i' j' α β => (key i' j' α β).2⟩
    have heq' : EqOn (ellipticOp (T.coeff B) (u ∘ T.up)) (F ∘ T.up) (D ∩ ball y R) := by
      intro z hz
      obtain ⟨Uu, hUu, hsUu, huU⟩ := hu
      have hBex : ∀ t : Fin d × Fin d × Fin m × Fin m, ∃ U : Set (Point d), IsOpen U ∧
          closure Ω.interior ∩ ball p s ⊆ U ∧
            ContDiffOn ℝ ∞ (fun x => B x t.1 t.2.1 t.2.2.1 t.2.2.2) U :=
        fun t => hBs t.1 t.2.1 t.2.2.1 t.2.2.2
      choose UB hUB hsUB hBU using hBex
      set U := Uu ∩ ⋂ t, UB t with hU
      have hUo : IsOpen U := hUu.inter (isOpen_iInter_of_finite hUB)
      have hzU : T.up z ∈ U :=
        ⟨hsUu (subset_closure (hmapQ hz)), mem_iInter.2 fun t =>
          hsUB t ⟨subset_closure (hmapQ hz).1, (hmapQ hz).2⟩⟩
      rw [T.ellipticOp_coeff hUo (A := B) (u := u)
        (fun i' j' α β => (hBU (i', j', α, β)).mono fun w hw => mem_iInter.1 hw.2 (i', j', α, β))
        (huU.mono inter_subset_left) hzU]
      exact heq (hmapQ hz)
    have htr' : EqOn (u ∘ T.up) (h ∘ T.up) (frontier D ∩ ball y R) := by
      intro z hz
      have hn := hnear z (ball_subset_closedBall hz.2)
      refine htr ⟨?_, hn.2⟩
      rw [hDo.frontier_eq] at hz
      change T.up z ∈ frontier Ω.interior
      rw [hΩ.frontier_eq]
      refine ⟨(hmapc ⟨hz.1.1, hz.2⟩).1, fun hc' => hz.1.2 ((hmem z hn.1).1 hc')⟩
    have hres := hbdry D (fun _ => T.ν) hDc .dirichlet y R (T.coeff B) (F ∘ T.up) (h ∘ T.up)
      (u ∘ T.up) (C₁ * F₀) (C₁ * h₀) hyD hR0
      (Or.inr (Or.inr ⟨T.ν, 0, T.unit, rfl⟩)) (T.elliptic_coeff (hKfa a) hB)
      (mul_nonneg hC₁0 hF₀) (mul_nonneg hC₁0 hh₀) hcoeffs.1 hcoeffs.2 hu'
      (pull hF) (pull hh) (scomp hF hFb) (scomp hh hhb) heq' htr'
    obtain ⟨huL', hb⟩ := hres
    set N' := lpNorm (u ∘ T.up) 2 (volume.restrict (D ∩ ball y R)) with hN'
    have hNN : N' ≤ N := by
      have h1 := T.lpNorm_comp_up hQm huL
      have h2 : D ∩ ball y R ⊆ T.up ⁻¹' Q := hmapQ
      exact (lpNorm_mono_set h2 h1.1).trans_eq h1.2
    set Y := Cb * (R ^ (-(d : ℝ) / 2) * N' + R ^ 2 * (C₁ * F₀) + C₁ * h₀) with hY
    have hb' : ScaledDerivBound r R (closure D ∩ ball y (R / 2)) Y (u ∘ T.up) := by
      simp only [normLp, exponent, ENNReal.ofReal_ofNat] at hb
      exact hb
    have hsmall : closure D ∩ ball y (R / 2) ⊆ closure (D ∩ ball y R) := by
      intro z hz
      have h1 : z ∈ closure (ball y R ∩ D) :=
        isOpen_ball.inter_closure ⟨ball_subset_ball (by linarith) hz.2, hz.1⟩
      rwa [inter_comm] at h1
    have hback := scaled_comp (k := r) (R := R) (s := R) (M := Y) (K := K)
      (S := closure D ∩ ball y (R / 2)) (T := {x}) (u := u ∘ T.up) (ψ := T.down) hR0 le_rfl
      (hRs.trans hs1) hb'
      (by
        obtain ⟨U, hU, hsU, hf⟩ := hu'
        exact ⟨U, hU, hsmall.trans hsU, hf⟩)
      T.contDiff_down
      (by
        rintro z rfl
        exact ⟨hyD, mem_ball_self (by positivity)⟩)
      hK1 (fun j hj hjr z => (hder j hj (by omega) z).2)
    have hid : (fun z => (u ∘ T.up) (T.down z)) = u := by
      funext z
      rw [Function.comp_apply, T.up_down]
    rw [hid] at hback
    have hfin := final_bound (d := d) (r := r) (i := i) hi (c := c) (s := s)
      (K := r ! * K ^ r * Cb) (C₁ := C₁) (N := N) (N' := N') (F₀ := F₀) (h₀ := h₀)
      (V := ‖iteratedFDeriv ℝ i u x‖) hc0 (by linarith) hs (by positivity) hC₁0 hN0 hNN hF₀ hh₀
      (norm_nonneg _) (by
        rw [← hR]
        refine (hback i hi x rfl).trans_eq ?_
        rw [hY]; ring)
    refine hfin.trans ?_
    rw [← hAb]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hAi0.le) hX0

end BoundaryLayers.DomainElliptic
