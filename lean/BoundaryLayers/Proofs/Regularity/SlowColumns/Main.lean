/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Pole
public import BoundaryLayers.Proofs.Regularity.SlowColumns.OutputBounds
public import BoundaryLayers.Proofs.Regularity.SlowColumns.LiftFamily
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Graph
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Dissipative
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Decay
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Slow decaying columns in the slow-pair and boundary-solve lemmas. -/

noncomputable section

namespace BoundaryLayers

open Set ContinuousLinearMap RegLayer SlowColumns

public theorem RegSlowColumns.proof : RegSlowColumns.Stmt := by
  intro e
  obtain ⟨bY, ey, hbY, hLift⟩ := slow_lift_family e
  let el := eA (fun _ => 0) (eC (fun _ => 2) ey)
  let eD0 n := max (e n) (el n)
  obtain ⟨ed, hReduced⟩ := reduced_bounds eD0 0
  let d := max bY (2 * el 0 + ed 0 + 6)
  let ac := e 0 + 1
  let m := max (max (d + 1) ac) (max 5 (ed 0))
  obtain ⟨ex, hGraph⟩ := forward_graph_on_strip ed d ac m
  obtain ⟨eb, hBounds⟩ := column_bounds e el ed ex
  obtain ⟨c, hPositive⟩ := positiveGraphBounds
  let b := max (max (d + 1) (e 1 + 3)) (m * c)
  have hd : bY ≤ d := le_max_left _ _
  have hb₁ : d + 1 ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb₂ : e 1 + 3 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb₀ : e 0 ≤ b := by omega
  refine ⟨b, eb, hb₀, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    K Θ Θ' slow fast o a τ hK h hΘ' hmargin j
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  let Θ₁ := angularCollar (K ^ ac)⁻¹ Θ'
  have hΘ₁ := angularCollar_open (K ^ ac)⁻¹ Θ'
  have hRpos : 0 < (K ^ ac)⁻¹ := by positivity
  have hcollar : ∀ θ ∈ Θ', Metric.ball θ (2 * (K ^ ac)⁻¹) ⊆ Θ := by
    intro θ hθ
    apply (Metric.ball_subset_ball ?_).trans (hmargin θ hθ)
    change 2 * (K ^ (e 0 + 1))⁻¹ ≤ (K ^ e 0)⁻¹
    rw [pow_succ, mul_inv, mul_left_comm]
    exact (mul_le_iff_le_one_right (inv_pos.mpr (pow_pos hK₀ _))).mpr
      ((mul_inv_le_iff₀ hK₀).mpr (by simpa using hK))
  have hsub₁ : Θ₁ ⊆ Θ := angularCollar_subset hRpos hcollar
  have hsub' : Θ' ⊆ Θ₁ := subset_angularCollar hRpos
  have hmarg₁ : ∀ θ ∈ Θ₁, Metric.ball θ (K ^ (e 0 + 1))⁻¹ ⊆ Θ :=
    angularCollar_ball hcollar
  obtain ⟨Y, hY, hEq⟩ :=
    hLift σ E V F U W G K Θ Θ₁ slow fast o a τ hK h hΘ₁ hsub₁ hmarg₁ j
  let S := strip K d Θ₁
  let T := strip K b Θ'
  have hS := strip_open (K := K) (b := d) hΘ₁
  have hT := strip_open (K := K) (b := b) hΘ'
  have hSorig : S ⊆ strip K (e 0) Θ := strip_mono hK₁ (hbY.trans hd) hsub₁
  have hTY : T ⊆ strip K bY Θ₁ := strip_mono hK₁ (by omega) hsub'
  have hTS : T ⊆ S := strip_mono hK₁ (by omega) hsub'
  have hTorig := hTS.trans hSorig
  let L (x : ℝ × E) := normalizedCorrection slow fast j (Y x)
  let D (x : ℝ × E) := reducedGenerator (o x) (τ j x) (slow j) (L x)
  have hsn : ‖slow j‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [h.split.slow_norm, one_mul]
  have hLn : ‖normalizedCorrection slow fast j (0 : V × V →L[ℂ] Complement V F j)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0 : U), slow j v.2) + writeComplement slow fast j (0 : Complement V F j)‖ ≤ 1 * ‖v‖
    rw [map_zero, add_zero, one_mul, Prod.norm_mk, norm_zero, h.split.slow_norm,
      max_eq_right (norm_nonneg _)]
    exact _root_.norm_snd_le _
  have hW : ‖writeComplement slow fast j‖ ≤ K ^ 2 := by
    refine (norm_writeComplement slow fast j h.split).trans ?_
    nlinarith [h.card_le]
  have hL : PowerBound S K el L := by
    have hY' := pb_subset hY (strip_mono hK₁ hd Subset.rfl)
    simpa [L, normalizedCorrection] using
      pb_add (pb_const (S := S) (K := K) _ hLn)
        (pb_comp (pb_const_power (S := S) hK₀.le _ hW) hY' hS hK) hS hK
  have hlayer (x : ℝ × E) (hx : x ∈ S) := h.layer x (hSorig hx)
  have hu {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ × E → Z}
      (hf : PowerBound (strip K (e 0) Θ) K e f) : PowerBound S K eD0 f :=
    pb_mono (pb_subset hf hSorig) hK₁ (fun _ => le_max_left _ _)
  have hD : PowerBound S K ed D := hReduced (ℝ × E) V U W G S K o (τ j) (slow j) L
    hK hS hlayer hsn (hu h.normal_bound) (hu h.tangent_bound) (hu h.phase_bound) (hu h.embed_bound)
    (hu h.coeff_bound) (hu (h.τ_bound j))
    (pb_mono hL hK₁ (fun n => by simpa only [add_zero] using le_max_right (e n) (el n)))
  have hDiss : ∀ x ∈ S, GraphDissipative (K ^ m)⁻¹ (K ^ m) (D x) :=
    lift_family_dissipative hK h hΘ₁ hsub₁ (hbY.trans hd) (le_max_right _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) j Y
      (fun x hx => hEq x (strip_mono hK₁ hd Subset.rfl hx)) hL hD
  obtain ⟨X, hX, hXg⟩ := hGraph E V K Θ' D hK hΘ'
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    hD hDiss
  let P (x : ℝ × E) := potentialCorrection (L x) (X x)
  let Q (x : ℝ × E) := slowFluxCorrection slow j (o x) (fun k => τ k x)
    (fun k => a k x) (L x) (D x) (X x)
  let R (x : ℝ × E) := fastFluxCorrection fast (L x) (X x)
  let g (x : ℝ × E) :=
    (Complex.I * (a j x : ℂ)) • ContinuousLinearMap.id ℂ V +
      (x.1 : ℂ) • graphGenerator (D x) (X x)
  have hgap (k : σ) (hk : k ≠ j) (x : ℝ × E) (hx : x ∈ T) :
      (K ^ 2)⁻¹ ≤ |a k x - a j x| :=
    phase_gap hK h.isOpen (h.a_bound k) (h.a_bound j)
      (fun θ hθ => h.separated θ hθ k j hk) hb₀ hb₂ x (strip_mono hK₁ le_rfl (hsub'.trans hsub₁) hx)
  obtain ⟨hP, hQ, hX', hR⟩ := hBounds σ (ℝ × E) V F U W G T K slow fast j o a τ L D X
    hK hT h.split h.card_le (fun x hx => h.layer x (hTorig hx))
    (pb_subset h.normal_bound hTorig) (pb_subset h.tangent_bound hTorig)
    (pb_subset h.phase_bound hTorig) (pb_subset h.embed_bound hTorig) (pb_subset h.coeff_bound hTorig)
    (fun k => pb_subset (h.τ_bound k) hTorig) (fun k => pb_subset (h.a_bound k) hTorig)
    hgap (pb_subset hL hTS) (pb_subset hD hTS) (pb_subset hX (strip_mono hK₁ hb₁ Subset.rfl))
  refine ⟨P, Q, X, R, g, hP, hQ, hX', hR, ?_⟩
  intro x hx
  have hx₀ := hTorig hx
  have hxX := strip_mono hK₁ hb₁ Subset.rfl hx
  have hxY := hEq x (hTY hx)
  have hMX : 2 ≤ K ^ m := hK.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hK₁ (show 1 ≤ m by omega))
  obtain ⟨hpos, hdec⟩ := hPositive V (K ^ m) (D x) (X x) hMX (hDiss x (hTS hx))
    (hXg x hxX).1 (hXg x hxX).2
  have hstate (v : V) :
      lift (slow j) (x.1 : ℂ) (L x) (v, X x v) =
        (slow j v + (x.1 : ℂ) • P x v,
          (x.1 : ℂ) • (slow j (X x v) + fast (R x v) + (x.1 : ℂ) • Q x v)) := by
    apply Prod.ext
    · rfl
    · exact lift_flux_split slow fast j (o x) (h.layer x hx₀) h.split (fun k => a k x) x.1
        (fun k => τ k x) (Y x) (X x) (h.phase_slow x hx₀) (h.tangent_slow x hx₀)
        (fun k hk hzero => by
          have hh := hgap k hk x hx
          rw [hzero, sub_self, abs_zero] at hh
          exact (not_le_of_gt (by positivity : 0 < (K ^ 2)⁻¹)) hh)
        hxY v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    apply (mul_le_mul_of_nonneg_right _ (sq_nonneg ‖v‖)).trans (hpos v)
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos hK₀ _) (pow_le_pow_right₀ hK₁ (le_max_right _ _))
  · intro v
    exact (normalizedCorrection_chosen slow fast j h.split (Y x) (v, X x v)).1
  · intro v
    rw [← hstate v, ← hstate (g x v)]
    exact lift_graph_intertwines slow fast j (o x) (τ j x) (h.layer x hx₀) h.split (a j x)
      x.1 (Y x) (X x) (h.phase_slow x hx₀ j) (h.tangent_slow x hx₀ j) hxY (hXg x hxX).1 v
  · intro hr
    exact decays_shift_rescale (graphGenerator (D x) (X x)) hr (by positivity) (a j x) hdec

end BoundaryLayers
