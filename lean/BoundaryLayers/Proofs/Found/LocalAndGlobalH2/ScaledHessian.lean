/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.ChartEstimate
import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.GraphPatchTransport
import Mathlib.Algebra.Order.Floor.Semiring
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Dio.ScaleAndFiniteBallGeometry.BallSelection
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Scaled Hessian estimates for PROOF §1.3. The global estimate supplies
regularity of the kind used in SLN L1880–1887 and L12934–12953. -/

open MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal NNReal Topology
open Classical BoundaryLayers.ScaledHessian
open Filter

noncomputable section

namespace BoundaryLayers

private theorem smoothNear_mono {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S T : Set (Point d)} {v : Point d → F}
    (h : SmoothNear T v) (hST : S ⊆ T) : SmoothNear S v := by
  obtain ⟨U, hU, hTU, hv⟩ := h
  exact ⟨U, hU, hST.trans hTU, hv⟩

private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

private theorem normLp_two_nonneg {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (v : X → F) : 0 ≤ normLp 2 μ v := lpNorm_nonneg

private theorem lintegral_sq_eq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {v : X → F} (hv : MemLp v 2 μ) :
    (∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (normLp 2 μ v ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hv.aestronglyMeasurable
  rw [ENNReal.ofReal_pow (normLp_two_nonneg μ v), normLp, exponent_two, ofReal_lpNorm hv,
    ← ENNReal.rpow_natCast]
  norm_num at h ⊢
  simpa only [ENNReal.rpow_natCast, Nat.cast_ofNat, ENNReal.rpow_two] using h.symm

private theorem lpBound_of_lintegral_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {v : X → F} {B : ℝ} (hB : 0 ≤ B) (hv : AEStronglyMeasurable v μ)
    (h : (∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (B ^ 2)) :
    LpBound 2 μ v B := by
  have hfin : (∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ) < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
  have hlp : MemLp v 2 μ := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) ENNReal.ofNat_ne_top hv).2 (by simpa using hfin)
  rw [lintegral_sq_eq hlp] at h
  refine ⟨exponent_two.symm ▸ hlp, ?_⟩
  have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp h
  nlinarith [normLp_two_nonneg μ v]

private theorem sum_restrict_overlap {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i)) (N : ℕ)
    (hN : ∀ (t : Finset ι) x, (t.filter fun i => x ∈ S i).card ≤ N)
    (g : X → ℝ≥0∞) (hg : AEMeasurable g μ) :
    (∑' i, ∫⁻ x in S i, g x ∂μ) ≤ (N : ℝ≥0∞) * ∫⁻ x, g x ∂μ := by
  classical
  simp_rw [← lintegral_indicator (hS _) g]
  rw [← lintegral_tsum fun i => hg.indicator (hS i), ← lintegral_const_mul'' _ hg]
  apply lintegral_mono fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le fun t => ?_
  calc
    ∑ i ∈ t, (S i).indicator g x = ∑ _i ∈ t.filter (fun i => x ∈ S i), g x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun i _ => by simp [Set.indicator])
    _ ≤ (N : ℝ≥0∞) * g x := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hN t x) le_rfl

private theorem ball_cover {d : ℕ} (D : Set (Point d)) {r : ℝ} (hr : 0 < r) :
    ∃ P : Set (Point d), P ⊆ closure D ∧ P.Countable ∧
      P.PairwiseDisjoint (fun x => ball x (r / 20)) ∧ D ⊆ ⋃ p : P, ball (p : Point d) (r / 2) := by
  obtain ⟨P, hP, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (closure D) id (fun _ => r / 20) (r / 20) (fun _ _ => le_rfl) 4 (by norm_num)
  refine ⟨P, hP, hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x, mem_ball_self (by positivity)⟩), hdisj, ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ := hcover x (subset_closure hx)
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, ball_subset_ball (by linarith)
    (hxp (mem_ball_self (by positivity)))⟩

private theorem cover_overlap {d : ℕ} {P : Set (Point d)} {r : ℝ} (hr : 0 < r)
    (hdisj : P.PairwiseDisjoint (fun x => ball x (r / 20))) {N : ℕ}
    (hpack : ∀ (S : Finset (Point d)) (a : Point d → ℝ), LipschitzWith 1 a →
      (∀ x ∈ S, 0 < a x) →
      (S : Set (Point d)).PairwiseDisjoint (fun x => ball x (a x / 100)) →
      (∀ x ∈ S, ∀ y ∈ S, (ball x (a x / 5) ∩ ball y (a y / 5)).Nonempty → a x ≤ 2 * a y) ∧
      ∀ z : Point d, (S.filter fun x => z ∈ ball x (a x / 5)).card ≤ N)
    (t : Finset P) (x : Point d) :
    (t.filter fun i : P => x ∈ ball i.val r).card ≤ N := by
  classical
  let e : P ↪ Point d := ⟨Subtype.val, Subtype.val_injective⟩
  have hd : (↑(t.map e) : Set (Point d)).PairwiseDisjoint
      (fun y => ball y ((5 * r) / 100)) := by
    rw [show (5 * r) / 100 = r / 20 by ring]
    intro y hy z hz hyz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    exact hdisj i.property j.property hyz
  have hh := (hpack (t.map e) (fun _ => 5 * r) ((LipschitzWith.const _).weaken (by norm_num))
    (fun _ _ => by positivity) hd).2 x
  rw [show 5 * r / 5 = r by ring, Finset.filter_map, Finset.card_map] at hh
  exact hh

private def l2Energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (z : X → F) (ν : Measure X) : ℝ≥0∞ := ∫⁻ x, ‖z x‖ₑ ^ (2 : ℕ) ∂ν

private theorem sum_local_squares {X ι : Type*} {F₁ F₂ F₃ F₄ H : Type}
    [MeasurableSpace X] [Countable ι] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    [NormedAddCommGroup F₃] [NormedAddCommGroup F₄] [NormedAddCommGroup H]
    {μ : Measure X} {S T : ι → Set X} (hmS : ∀ i, MeasurableSet (S i))
    (hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i)
    (N : ℕ) (hN : ∀ (t : Finset ι) x, (t.filter fun i => x ∈ S i).card ≤ N)
    {f : X → F₁} {g : X → F₂} {v : X → F₃} {w : X → F₄} {h : X → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hh : AEStronglyMeasurable h μ) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hlocal : ∀ i, LpBound 2 (μ.restrict (T i)) h
      (C * (normLp 2 (μ.restrict (S i)) f + normLp 2 (μ.restrict (S i)) g +
        a * (normLp 2 (μ.restrict (S i)) v + normLp 2 (μ.restrict (S i)) w)))) :
    LpBound 2 μ h (2 * C * (N : ℝ) *
      (normLp 2 μ f + normLp 2 μ g + a * (normLp 2 μ v + normLp 2 μ w))) := by
  have hsum {F : Type} [NormedAddCommGroup F] {z : X → F} (hz : MemLp z 2 μ) :
      (∑' i, l2Energy z (μ.restrict (S i))) ≤ (N : ℝ≥0∞) * l2Energy z μ :=
    sum_restrict_overlap μ S hmS N hN _ (hz.aestronglyMeasurable.enorm.pow_const _)
  have hpatch (i : ι) : l2Energy h (μ.restrict (T i)) ≤ ENNReal.ofReal (4 * C ^ 2) *
      (l2Energy f (μ.restrict (S i)) + l2Energy g (μ.restrict (S i)) + ENNReal.ofReal (a ^ 2) *
        (l2Energy v (μ.restrict (S i)) + l2Energy w (μ.restrict (S i)))) := by
    let ν := μ.restrict (S i)
    have hf' := hf.mono_measure (Measure.restrict_le_self (s := S i))
    have hg' := hg.mono_measure (Measure.restrict_le_self (s := S i))
    have hv' := hv.mono_measure (Measure.restrict_le_self (s := S i))
    have hw' := hw.mono_measure (Measure.restrict_le_self (s := S i))
    have hh' : MemLp h 2 (μ.restrict (T i)) := by simpa [exponent_two] using (hlocal i).1
    have hbound := (hlocal i).2
    have hnonneg : 0 ≤ C * (normLp 2 ν f + normLp 2 ν g +
        a * (normLp 2 ν v + normLp 2 ν w)) :=
      mul_nonneg hC (add_nonneg (add_nonneg (normLp_two_nonneg _ _) (normLp_two_nonneg _ _))
        (mul_nonneg ha (add_nonneg (normLp_two_nonneg _ _) (normLp_two_nonneg _ _))))
    have hfour :
        (normLp 2 ν f + normLp 2 ν g + a * (normLp 2 ν v + normLp 2 ν w)) ^ 2 ≤
          4 * (normLp 2 ν f ^ 2 + normLp 2 ν g ^ 2 +
            a ^ 2 * (normLp 2 ν v ^ 2 + normLp 2 ν w ^ 2)) := by
      nlinarith [sq_nonneg (normLp 2 ν f - normLp 2 ν g),
        sq_nonneg (a * (normLp 2 ν v - normLp 2 ν w)),
        sq_nonneg (normLp 2 ν f + normLp 2 ν g - a * (normLp 2 ν v + normLp 2 ν w))]
    dsimp [l2Energy]
    rw [lintegral_sq_eq hh', lintegral_sq_eq hf', lintegral_sq_eq hg', lintegral_sq_eq hv',
      lintegral_sq_eq hw', ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg a),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * C ^ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (C * (normLp 2 ν f + normLp 2 ν g + a * (normLp 2 ν v + normLp 2 ν w))) ^ 2 :=
        (sq_le_sq₀ (normLp_two_nonneg _ _) hnonneg).mpr hbound
      _ ≤ _ := by
        rw [mul_pow]
        convert mul_le_mul_of_nonneg_left hfour (sq_nonneg C) using 1; ring
  have hglobal : l2Energy h μ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (4 * C ^ 2) *
      (l2Energy f μ + l2Energy g μ + ENNReal.ofReal (a ^ 2) * (l2Energy v μ + l2Energy w μ)) := calc
    l2Energy h μ = l2Energy h (μ.restrict (⋃ i, T i)) := by rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ ≤ ∑' i, l2Energy h (μ.restrict (T i)) := lintegral_iUnion_le _ _
    _ ≤ _ := by
      refine (ENNReal.tsum_le_tsum hpatch).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_add]
      calc
        _ ≤ ENNReal.ofReal (4 * C ^ 2) *
            ((N : ℝ≥0∞) * l2Energy f μ + (N : ℝ≥0∞) * l2Energy g μ + ENNReal.ofReal (a ^ 2) *
              ((N : ℝ≥0∞) * l2Energy v μ + (N : ℝ≥0∞) * l2Energy w μ)) := by gcongr <;> apply hsum <;> assumption
        _ = _ := by simp only [mul_add]; ac_rfl
  let f₂ := normLp 2 μ f
  let g₂ := normLp 2 μ g
  let v₂ := normLp 2 μ v
  let w₂ := normLp 2 μ w
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hdata : f₂ ^ 2 + g₂ ^ 2 + a ^ 2 * (v₂ ^ 2 + w₂ ^ 2) ≤
      (f₂ + g₂ + a * (v₂ + w₂)) ^ 2 := by
    nlinarith [mul_nonneg (normLp_two_nonneg μ f) (normLp_two_nonneg μ g),
      mul_nonneg (sq_nonneg a) (mul_nonneg (normLp_two_nonneg μ v) (normLp_two_nonneg μ w)),
      mul_nonneg (add_nonneg (normLp_two_nonneg μ f) (normLp_two_nonneg μ g))
        (mul_nonneg ha (add_nonneg (normLp_two_nonneg μ v) (normLp_two_nonneg μ w)))]
  apply lpBound_of_lintegral_sq (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hn)
      (add_nonneg (add_nonneg (normLp_two_nonneg _ _) (normLp_two_nonneg _ _))
        (mul_nonneg ha (add_nonneg (normLp_two_nonneg _ _) (normLp_two_nonneg _ _))))) hh
  refine hglobal.trans ?_
  dsimp [l2Energy]
  rw [lintegral_sq_eq hf, lintegral_sq_eq hg, lintegral_sq_eq hv, lintegral_sq_eq hw,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg a),
    ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn,
    ← ENNReal.ofReal_mul (mul_nonneg hn (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have hN₂ : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) N)
  calc
    _ ≤ (N : ℝ) * (4 * C ^ 2) * (f₂ + g₂ + a * (v₂ + w₂)) ^ 2 :=
      mul_le_mul_of_nonneg_left hdata (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN₂ (by positivity : 0 ≤ 4 * C ^ 2))
        (sq_nonneg (f₂ + g₂ + a * (v₂ + w₂))) using 1 <;> dsimp [f₂, g₂, v₂, w₂] <;> ring

/-- Sum the squared local estimates over the separated-ball cover. See SLN L1880–1887. -/
private theorem global_from_local (hlocal : LocalSmoothH2.Stmt) : GlobalSmoothH2.Stmt := by
  intro d m Ω ell M hd hell hM
  obtain ⟨C, hC, hlocal⟩ := hlocal Ω ell M hd hell hM
  obtain ⟨N, hN, hpack⟩ := DioBallOverlap.proof (d := d)
  refine ⟨2 * C * N, Nat.mul_pos (Nat.mul_pos (by decide) hC) hN, ?_⟩
  intro D n hD bc r A f u G hr hr₁ hEll hAs hAb hu hf hg heq hbc μ f₂ g₂ Dg₂ w₂
  have ho := (DomainClassBasic.proof Ω D n hd hD).1
  obtain ⟨P, hP, hPc, hdisj, hcover⟩ := ball_cover D hr
  let : Countable P := hPc.to_subtype
  have hH : AEStronglyMeasurable (hessian u) (volume.restrict D) := by
    obtain ⟨U, hU, hDU, huU⟩ := hu
    apply ContinuousOn.aestronglyMeasurable _ ho.measurableSet
    apply ((huU.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hU.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen 2 hU hx).symm)).mono
    exact subset_closure.trans hDU
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  apply sum_local_squares (S := fun p : P => ball p.val r)
    (T := fun p : P => ball p.val (r / 2)) (fun _ => measurableSet_ball)
    ((ae_restrict_mem ho.measurableSet).mono hcover) N (cover_overlap hr hdisj hpack)
    f₂ Dg₂ g₂ w₂ hH (by exact_mod_cast hC.le) (inv_nonneg.mpr hr.le)
  intro p
  let S := D ∩ ball p.val r
  have hs : closure S ⊆ closure D := closure_mono inter_subset_left
  have ha : SmoothCoeffNear (closure D ∩ ball p.val r) A :=
    fun i j α β => smoothNear_mono (hAs i j α β) inter_subset_left
  have hab : ScaledCoeffBound 1 r (closure D ∩ ball p.val r) M A :=
    fun i j α β k hk x hx => hAb i j α β k hk x hx.1
  have monoBC (bc : BoundaryCondition) (g : Field d m)
      (hb : HasBoundaryCondition bc (frontier D) n A u g) :
      HasBoundaryCondition bc (frontier D ∩ ball p.val r) n A u g := by
    cases bc
    · exact fun _ hx => hb hx.1
    · exact fun x hx => hb x hx.1
  have hb := monoBC bc _ hbc
  have h := (hlocal D n hD bc p.val r A f u G (hP p.property) hr (by linarith) hEll ha hab
    (smoothNear_mono hu hs) (smoothNear_mono hf hs) (smoothNear_mono hg hs)
    (heq.mono inter_subset_left) hb).2.2.2.2
  simpa [Measure.restrict_restrict measurableSet_ball, inter_comm] using h

private theorem closure_cap_subset {d : ℕ} {D : Set (Point d)} {b p : Point d} {R r : ℝ}
    (h : closedBall b R ⊆ ball p r) : closure D ∩ closedBall b R ⊆ closure (D ∩ ball p r) := by
  intro x hx
  have hx' : x ∈ closure D ∩ ball p r := ⟨hx.1, h hx.2⟩
  exact isOpen_ball.closure_inter hx'

private theorem eqOn_fderiv_of_eventuallyEq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v w : Point d → F} {S : Set (Point d)}
    (h : ∀ x ∈ S, v =ᶠ[𝓝 x] w) : EqOn (fderiv ℝ v) (fderiv ℝ w) S :=
  fun x hx => (h x hx).fderiv_eq

variable {d m : ℕ}

private theorem ellipticOp_congr_local {A : Coeff d m} {u v : Field d m} {x : Point d}
    (h : u =ᶠ[𝓝 x] v) : ellipticOp A u x = ellipticOp A v x := by
  have hfl (i : Fin d) : flux A u i =ᶠ[𝓝 x] flux A v i := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [flux, derivCoord, hy]
  unfold ellipticOp derivCoord
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(hfl i).fderiv_eq]

private theorem conormal_congr_local {A : Coeff d m} {u v : Field d m} {x n : Point d}
    (h : u =ᶠ[𝓝 x] v) : conormal A n u x = conormal A n v x := by
  simp only [conormal, flux, derivCoord, h.fderiv_eq]

private theorem normLp_congr_restrict {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {S T : Set (Point d)} (hS : MeasurableSet S) (hST : S ⊆ T) {v w : Point d → F}
    (hv : MemLp v 2 (volume.restrict T)) (he : EqOn w v S) :
    normLp 2 (volume.restrict S) w ≤ normLp 2 (volume.restrict T) v := by
  rw [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae ((ae_restrict_mem hS).mono he), toReal_eLpNorm]
  exact normLp_restrict_mono hST hv

/-- Scaled Hessian estimate using the weak graph transport and normal recovery.
The tangential quotient step follows SZ16 L956–962. -/
public theorem LocalSmoothH2.of_inputs (hnormal : FlatNormalRecovery.Stmt) : LocalSmoothH2.Stmt := by
  intro d m Ω ell M hd hell hM
  cases d with
  | zero => omega
  | succ q =>
  obtain ⟨c, C, hc, hc₁, hC, hchart⟩ := chart_estimate (m := m) Ω hd GraphPatchTransport.proof hnormal
    ell M hell hM
  let t := c ^ 4 / 128
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ 1 / 2 := by
    have h : c ^ 4 ≤ 1 := (pow_le_pow_left₀ hc.le hc₁ 4).trans_eq (one_pow 4)
    dsimp [t]
    linarith
  let L := 16 * (c ^ 3)⁻¹
  have hL : 1 ≤ L := by
    have hc₃ : c ^ 3 ≤ 1 := (pow_le_pow_left₀ hc.le hc₁ 3).trans_eq (one_pow _)
    have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < c ^ 3)).mpr hc₃
    simp only [inv_one] at h
    dsimp [L]
    linarith
  let B := Real.sqrt (t⁻¹ ^ (q + 1)) * (C * L)
  let N := ⌈B⌉₊ + 1
  have hBN : B ≤ (N : ℝ) := (Nat.le_ceil _).trans (by simp [N])
  refine ⟨N, Nat.succ_pos _, ?_⟩
  intro D n hD bc p r A f u G _ hr hr₂ hEll hAs hAb hu hf hG heq hbc μ
  let U := D ∩ ball p r
  let V := D ∩ ball p (r / 2)
  let K := closure U
  have ho := (DomainClassBasic.proof Ω D n hd hD).1
  have hU : MeasurableSet U := ho.measurableSet.inter measurableSet_ball
  have hV : MeasurableSet V := ho.measurableSet.inter measurableSet_ball
  have hK : IsCompact K := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  have memLpNear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {v : Point (q + 1) → F} (h : SmoothNear K v) :
      MemLp v 2 μ ∧ MemLp (fderiv ℝ v) 2 μ := by
    obtain ⟨O, hoO, hKO, hv⟩ := h
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using
      (measure_mono (inter_subset_right : U ⊆ ball p r)).trans_lt measure_ball_lt_top⟩
    have aux {E : Type} [NormedAddCommGroup E] {v : Point (q + 1) → E}
        (hv : ContinuousOn v K) : MemLp v 2 μ := by
      obtain ⟨c, hC⟩ := hK.exists_bound_of_continuousOn hv
      exact MemLp.of_bound ((hv.mono subset_closure).aestronglyMeasurable hU) c
        ((ae_restrict_mem hU).mono fun x hx => hC x (subset_closure hx))
    exact ⟨aux (hv.continuousOn.mono hKO), aux ((hv.continuousOn_fderiv_of_isOpen hoO
      (by simp)).mono hKO)⟩
  have hgrad : MemLp (gradVec u) 2 μ := by
    obtain ⟨O, hO, hKO, huO⟩ := hu
    have hc : ContinuousOn (gradVec u) K := by
      have hcont : ContDiffOn ℝ ∞ (gradVec u) O := by
        apply contDiffOn_euclidean.mpr
        intro i
        exact (contDiffOn_euclidean.mp (((huO.fderiv_of_isOpen hO (by simp)).clm_apply
          (contDiffOn_const (c := basis i.1))))) i.2
      exact hcont.continuousOn.mono hKO
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using
      (measure_mono (inter_subset_right : U ⊆ ball p r)).trans_lt measure_ball_lt_top⟩
    obtain ⟨c, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hU) c
      ((ae_restrict_mem hU).mono fun x hx => hC x (subset_closure hx))
  have hf₂ := (memLpNear hf).1
  obtain ⟨hG₂, hDG₂⟩ := memLpNear hG
  refine ⟨hf₂, hG₂, hDG₂, hgrad, ?_⟩
  let E := normLp 2 μ f + normLp 2 μ (fun x => fderiv ℝ G x) +
    r⁻¹ * (normLp 2 μ G + normLp 2 μ (gradVec u))
  have hE : 0 ≤ E := by
    exact add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
      (mul_nonneg (inv_nonneg.mpr hr.le) (add_nonneg lpNorm_nonneg lpNorm_nonneg))
  obtain ⟨P, hP, hcP, hcover, hpack⟩ := local_cover (D := D) p hr ht ht₁
  let : Countable P := hcP.to_subtype
  let S (x : P) := D ∩ ball x.val (4 * t * r)
  have hS (x : P) : MeasurableSet (S x) := ho.measurableSet.inter measurableSet_ball
  have hlocal (x : P) :
      LpBound 2 (volume.restrict (S x)) (hessian u) (C * L * E) := by
    obtain ⟨flat, b, R, hRlo, hRhi, hside, hsub, hinner⟩ :=
      chart_radius_selection ho (hP x.property) hr hc hc₁
    have hR : 0 < R := lt_of_lt_of_le (by positivity) hRlo
    let K' := closure D ∩ closedBall b R
    let U' := D ∩ ball b R
    let μ' := volume.restrict U'
    let a := c * R
    have hK' : IsCompact K' := (isCompact_closedBall b R).inter_left isClosed_closure
    have hK'U : K' ⊆ closure U := closure_cap_subset hsub
    have hK'B : K' ⊆ ball p r := inter_subset_right.trans hsub
    have hU'K' : U' ⊆ K' := inter_subset_inter subset_closure ball_subset_closedBall
    have hU'U : U' ⊆ U := inter_subset_inter_right _ (ball_subset_closedBall.trans hsub)
    have hU' : MeasurableSet U' := ho.measurableSet.inter measurableSet_ball
    obtain ⟨f', hf', _, hfEq, _⟩ := smooth_near_cutoff hK' isOpen_ball hK'B (smoothNear_mono hf hK'U)
    obtain ⟨u', hu', hu'supp, huEq, huZero⟩ :=
      smooth_near_cutoff hK' isOpen_ball hK'B (smoothNear_mono hu hK'U)
    obtain ⟨G', hG', _, hGEq, _⟩ := smooth_near_cutoff hK' isOpen_ball hK'B (smoothNear_mono hG hK'U)
    have ha' : SmoothCoeffNear K' A :=
      fun i j α β => smoothNear_mono (hAs i j α β) fun _ hy => ⟨hy.1, hsub hy.2⟩
    have hAb' : ScaledCoeffBound 1 R (closure D ∩ ball b R) M A := by
      intro i j α β k hk y hy
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRhi k) (norm_nonneg _)).trans ?_
      exact hAb i j α β k hk y ⟨hy.1, hsub (ball_subset_closedBall hy.2)⟩
    have heq' : EqOn (ellipticOp A u') f' U' := by
      intro y hy
      rw [ellipticOp_congr_local (huEq y (hU'K' hy)), heq (hU'U hy),
        (hfEq y (hU'K' hy)).eq_of_nhds]
    have hDir : bc = .dirichlet → EqOn u' 0 (frontier D) := by
      intro hb y hy
      by_cases hyB : y ∈ ball p r
      · have hb' : EqOn u 0 (frontier D ∩ ball p r) := by simpa [hb, HasBoundaryCondition] using hbc
        exact huZero y (hb' ⟨hy, hyB⟩)
      · exact image_eq_zero_of_notMem_tsupport (fun hy' => hyB (hu'supp hy'))
    have hCon : bc = .conormal → EqOn (fun x => conormal A (n x) u' x) (normalFlux n G')
        (frontier D ∩ ball b R) := by
      intro hb y hy
      have hyK : y ∈ K' := ⟨frontier_subset_closure hy.1, ball_subset_closedBall hy.2⟩
      have hb' : EqOn (fun x => conormal A (n x) u x) (normalFlux n G)
          (frontier D ∩ ball p r) := by simpa [hb, HasBoundaryCondition, EqOn] using hbc
      have he : conormal A (n y) u y = normalFlux n G y := hb'
        ⟨hy.1, hsub (ball_subset_closedBall hy.2)⟩
      change conormal A (n y) u' y = normalFlux n G' y
      rw [conormal_congr_local (huEq y hyK), he]
      simp [normalFlux, fluxRow, (hGEq y hyK).eq_of_nhds]
    have hl := hchart D n hD flat bc b R hR (hRhi.trans hr₂) hside A f' u' G'
      hEll ha' hAb' hf' hu' hG' heq' hDir hCon
    have hinner' : S x ⊆ D ∩ ball b (c * a) := inter_subset_inter_right _ (by
      simpa only [t, a, show 4 * (c ^ 4 / 128) * r = c ^ 4 * r / 32 by ring] using hinner)
    have hcR : c * R ≤ R := mul_le_of_le_one_left hR.le hc₁
    have haR : c * a ≤ R := (mul_le_of_le_one_left (by positivity) hc₁).trans hcR
    have hSU' : S x ⊆ U' := hinner'.trans (inter_subset_inter_right _ (ball_subset_ball haR))
    have hhess : EqOn (hessian u') (hessian u) (S x) :=
      fun y hy => ((huEq y (hU'K' (hSU' hy))).iteratedFDeriv ℝ 2).eq_of_nhds
    have hμ' := Measure.restrict_mono_set (volume : Measure (Point (q + 1))) hinner'
    have hhessae : hessian u' =ᵐ[volume.restrict (S x)] hessian u :=
      (ae_restrict_mem (μ := volume) (hS x)).mono hhess
    have hmp : MemLp (hessian u') 2 (volume.restrict (D ∩ ball b (c * a))) := by simpa only [exponent_two] using hl.1
    refine ⟨exponent_two.symm ▸ (hmp.mono_measure hμ').ae_eq hhessae, ?_⟩
    have hsub' : normLp 2 (volume.restrict (S x)) (hessian u) ≤
        normLp 2 (volume.restrict (D ∩ ball b (c * a))) (hessian u') := by
      rw [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hhessae.symm, toReal_eLpNorm]
      exact normLp_restrict_mono hinner' hmp
    have hf'B := normLp_congr_restrict hU' hU'U hf₂
      (fun y hy => (hfEq y (hU'K' hy)).eq_of_nhds)
    have hG'B := normLp_congr_restrict hU' hU'U hG₂
      (fun y hy => (hGEq y (hU'K' hy)).eq_of_nhds)
    have hDG'B := normLp_congr_restrict hU' hU'U hDG₂
      ((eqOn_fderiv_of_eventuallyEq hGEq).mono hU'K')
    have hu'B := normLp_congr_restrict hU' hU'U hgrad
      (show EqOn (gradVec u') (gradVec u) U' from fun y hy => by
        ext i
        simp only [gradVec, vec, derivCoord, (huEq y (hU'K' hy)).fderiv_eq])
    have hinv : a⁻¹ ≤ L * r⁻¹ := by
      have hlow : c ^ 3 * r / 16 ≤ a := by
        calc
          _ = c * (c ^ 2 * r / 16) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hRlo hc.le
      have h := (inv_le_inv₀ (by positivity : 0 < a) (by positivity : 0 < c ^ 3 * r / 16)).mpr hlow
      refine h.trans_eq ?_
      dsimp [L]
      field_simp
    refine hsub'.trans (hl.2.trans ?_)
    dsimp [E]
    calc
      _ ≤ C * (normLp 2 μ f + normLp 2 μ (fun x => fderiv ℝ G x) +
        (L * r⁻¹) * (normLp 2 μ G + normLp 2 μ (gradVec u))) := by
        change C * (_ + _ + a⁻¹ * _) ≤ _
        gcongr
        all_goals first | assumption | exact add_nonneg lpNorm_nonneg lpNorm_nonneg
      _ ≤ _ := by
        rw [mul_assoc C, mul_add L, ← mul_assoc L]
        gcongr
        exact le_mul_of_one_le_left (add_nonneg lpNorm_nonneg lpNorm_nonneg) hL
  have hH : AEStronglyMeasurable (hessian u) (volume.restrict V) := by
    obtain ⟨O, hoO, hKO, huO⟩ := hu
    apply ContinuousOn.aestronglyMeasurable _ hV
    refine ((huO.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hoO.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen 2 hoO hy).symm)).mono ?_
    exact (inter_subset_inter_right D (ball_subset_ball (by linarith))).trans (subset_closure.trans hKO)
  have hsub : V ⊆ ⋃ x : P, S x := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover hy)
    exact mem_iUnion.mpr ⟨x, hy.1, hx⟩
  have hsq : (∫⁻ y in V, ‖hessian u y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal ((B * E) ^ 2) := calc
    _ ≤ ∫⁻ y in ⋃ x : P, S x, ‖hessian u y‖ₑ ^ (2 : ℕ) :=
      lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
    _ ≤ ∑' x : P, ∫⁻ y in S x, ‖hessian u y‖ₑ ^ (2 : ℕ) := lintegral_iUnion_le _ _
    _ ≤ ∑' _x : P, ENNReal.ofReal ((C * L * E) ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hm : MemLp (hessian u) 2 (volume.restrict (S x)) := by
        simpa only [exponent_two] using (hlocal x).1
      rw [lintegral_sq_eq hm]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ lpNorm_nonneg (by positivity)).mpr (hlocal x).2)
    _ = (∑' _x : P, (1 : ℝ≥0∞)) * ENNReal.ofReal ((C * L * E) ^ 2) := by
      rw [← ENNReal.tsum_mul_right]
      simp
    _ ≤ ENNReal.ofReal (t⁻¹ ^ (q + 1)) * ENNReal.ofReal ((C * L * E) ^ 2) :=
      mul_le_mul' hpack le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [B]
      rw [show (Real.sqrt (t⁻¹ ^ (q + 1)) * (C * L) * E) ^ 2 =
        (Real.sqrt (t⁻¹ ^ (q + 1))) ^ 2 * (C * L * E) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  obtain ⟨hm, hb⟩ := lpBound_of_lintegral_sq (by positivity) hH hsq
  exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hBN hE)⟩

/-- Global scaled estimate with the same normal-recovery input. -/
public theorem GlobalSmoothH2.of_inputs (hnormal : FlatNormalRecovery.Stmt) : GlobalSmoothH2.Stmt :=
  global_from_local (LocalSmoothH2.of_inputs hnormal)

end BoundaryLayers
