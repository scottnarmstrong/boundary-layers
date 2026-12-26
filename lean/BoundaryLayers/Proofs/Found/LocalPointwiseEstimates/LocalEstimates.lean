/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Shared
public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Sobolev
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.BoundaryData
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.ConormalLift
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.FlatEstimate
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Patches
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.SmoothJets
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.GraphPatchTransport
import BoundaryLayers.Proofs.Found.WeakJetExtensionAndSobolevEmbedding.FlatReflection
import BoundaryLayers.Proofs.Found.WeakJetExtensionAndSobolevEmbedding.JetEmbedding
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fixed-scale pointwise estimates, PROOF §1.3. SLN L8610–8629 gives the
weak Neumann convention and L8667–8674 gives the rescaled load powers.
The higher-jet and embedding steps use SZ16 L985–1011 and SZ17 L1358–1365. -/

open Set Function Filter MeasureTheory
open scoped ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers

open LocalPointwise

private theorem domain_scale_guard {d : ℕ} {Ω : Domain d} {D : Set (Point d)}
    {n : Point d → Point d} (hD : InDomainClass Ω D n)
    {r : ℝ} (hr : r ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a)
    {b : Point d} (hb : b ∈ frontier D) :
    r ≤ 2 ∨ ∃ ν : Point d, ‖ν‖ = 1 ∧ EqOn n (fun _ => ν) (frontier D) := by
  rcases hD with ⟨s, hs, z, hD, _⟩ | ⟨ν, hν, a, hD, hn⟩ | hD
  · left
    rcases hr with hr | htop | ⟨ν, a, hν, hh⟩
    · exact hr
    · simp [htop] at hb
    · exfalso
      obtain ⟨B, hB⟩ := Ω.bounded.exists_norm_le
      let T := |a| + |s| * |B| + ‖z‖ + 1
      have hT : 0 < T := by positivity
      let x := (-T) • ν
      have hx : x ∈ D := by
        rw [hh]
        change inner ℝ ((-T) • ν) ν < a
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
        have hn : 0 ≤ |s| * |B| + ‖z‖ := by positivity
        dsimp [T]
        linarith [neg_abs_le a]
      rw [hD] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hnorm : ‖x‖ = T := by simp [x, norm_smul, hν, abs_of_pos hT]
      have hh' : T ≤ |s| * |B| + ‖z‖ := calc
        T = ‖x‖ := hnorm.symm
        _ = ‖s • y + z‖ := congrArg norm hyx.symm
        _ ≤ ‖s • y‖ + ‖z‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add_left (mul_le_mul_of_nonneg_left ((hB y hy).trans (le_abs_self B))
            (abs_nonneg s)) _
      dsimp [T] at hh'
      linarith [abs_nonneg a]
  · exact .inr ⟨ν, hν, hn⟩
  · simp [hD] at hb

private theorem smooth_on_pull {d m : ℕ} {S T : Set (Point d)}
    {u : Field d m} {Φ : Point d → Point d} (hΦ : ContDiff ℝ ∞ Φ)
    (hmap : MapsTo Φ T S) (hu : SmoothNear S u) : SmoothNear T (u ∘ Φ) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu
  exact ⟨Φ ⁻¹' U, hΦ.continuous.isOpen_preimage U hU, fun _ hx => hSU (hmap hx),
    huU.comp hΦ.contDiffOn (fun _ hx => hx)⟩

private theorem boundaryAmplitude_nonneg {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (bc : BoundaryCondition) : 0 ≤ boundaryAmplitude bc a B := by
  cases bc <;> simp [boundaryAmplitude, hB, mul_nonneg ha hB]

private theorem boundaryAmplitude_mono {a r B : ℝ} (ha : a ≤ r) (hB : 0 ≤ B)
    (bc : BoundaryCondition) : boundaryAmplitude bc a B ≤ boundaryAmplitude bc r B := by
  cases bc <;> simp [boundaryAmplitude, mul_le_mul_of_nonneg_right ha hB]

private theorem radius_norm_bound {d : ℕ} {a r θ U : ℝ}
    (_ha : 0 < a) (hr : 0 < r) (hθ : 0 < θ) (hθa : θ * r ≤ a) (hU : 0 ≤ U) :
    a ^ (-(d : ℝ) / 2) * U ≤ θ ^ (-(d : ℝ) / 2) * (r ^ (-(d : ℝ) / 2) * U) := by
  rw [← mul_assoc, ← Real.mul_rpow hθ.le hr.le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (mul_pos hθ hr) hθa
      (by linarith [Nat.cast_nonneg (α := ℝ) d])) hU

private theorem combine_data_bounds {U F G X Y : ℝ}
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hG : 0 ≤ G) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    U + X * G + Y * (F + G) ≤ (1 + X + Y) * (U + F + G) := by
  nlinarith only [hF, hG, mul_nonneg hX (add_nonneg hU hF), mul_nonneg hY hU]

private theorem combine_radius_bounds {U F G X : ℝ}
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hG : 0 ≤ G) (hX : 0 ≤ X) :
    X * U + F + G ≤ (1 + X) * (U + F + G) := by
  nlinarith only [hU, mul_nonneg hX (add_nonneg hF hG)]

private theorem estimate_on_chart {q m j : ℕ} {flat : Bool} {ell M' : ℝ}
    {CF : ℝ} (hCF : 0 < CF)
    (hflat : ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G W : FluxField (q + 1) m)
      (Jf : List (Fin (q + 1)) → Field (q + 1) m)
      (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
      let H := flatRegion q flat
      let K := H ∩ Metric.ball 0 2
      let k := j + (q + 1)
      0 ≤ N → Elliptic ell A → SmoothCoeffNear (closure H ∩ Metric.ball 0 2) A →
      ScaledCoeffBound (k + 1) 1 K M' A →
      HasWeakJet k K f Jf → (∀ i, HasWeakJet k K (fluxRow G i) (JG i)) →
      (∀ w : List (Fin (q + 1)), w.length ≤ k →
        normLp 2 (volume.restrict K) (Jf w) +
          ∑ i, normLp 2 (volume.restrict K) (JG i w) ≤ N) →
      PatchWeakEquation bc H 0 2 A f G u W → SmoothPatch H 0 2 u →
      ScaledDerivBound j 1 (closure H ∩ Metric.ball 0 (1 / 2))
        (CF * (normLp 2 (volume.restrict K) u + N)) u)
    {B CD a F₀ G₀ Bf Bg : ℝ} (hB : 1 ≤ B) (hCD : 0 < CD)
    (ha : 0 < a) (hF₀ : 0 ≤ F₀) (hG₀ : 0 ≤ G₀) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    {bc : BoundaryCondition} {u lift ff : Field (q + 1) m} {G : FluxField (q+1) m}
    {Φ Ψ : Point (q+1) → Point (q+1)} {A' : Coeff (q+1) m} {Kp S : Set (Point (q+1))}
    (huL : MemLp u 2 (volume.restrict S))
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨΦ : LeftInverse Ψ Φ) (hΦΨ : RightInverse Ψ Φ)
    (hTmap : MapsTo Φ (closure (flatRegion q flat) ∩ Metric.ball 0 2) Kp)
    (hS'map : Φ '' (flatRegion q flat ∩ Metric.ball 0 2) ⊆ S)
    (hmap : ∀ T : Set (Point (q+1)), MeasurableSet T →
      Measure.map Φ (volume.restrict T) = ENNReal.ofReal (a⁻¹ ^ (q+1)) • volume.restrict (Φ '' T))
    (hscale : ∀ l : ℕ, 0 < l → l ≤ j + (q+1) + 1 →
      ∀ z ∈ closure (flatRegion q flat) ∩ Metric.ball 0 2,
        ‖iteratedFDeriv ℝ l Φ z‖ ≤ a * B ∧
        a ^ l * ‖iteratedFDeriv ℝ l Ψ (Φ z)‖ ≤ B)
    (hload : a ^ 2 * Bf + a * Bg ≤ CD * (a ^ 2 * F₀ + boundaryAmplitude bc a G₀))
    (hlift : JetControl (j+(q+1)) a Kp (boundaryAmplitude bc a G₀) lift)
    (hff : JetControl (j+(q+1)) a Kp Bf ff)
    (hG : ∀ i, JetControl (j+(q+1)) a Kp Bg (fluxRow G i))
    (hvs : SmoothNear Kp (u - lift))
    (hE' : Elliptic ell A') (hAs' : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 2) A')
    (hAb' : ScaledCoeffBound (j+(q+1)+1) 1 (closure (flatRegion q flat) ∩ Metric.ball 0 2) M' A')
    (hW' : PatchWeakEquation bc (flatRegion q flat) 0 2 A'
      (fun z => a ^ 2 • ff (Φ z)) (patchPullFlux a Φ Ψ G) ((u-lift) ∘ Φ)
      (patchPullGradient Φ (gradVec (u-lift))))
    {i : ℕ} (hi : i ≤ j) {x z : Point (q+1)} (hzx : Φ z = x)
    (hzo : z ∈ closure (flatRegion q flat) ∩ Metric.ball 0 (1/2)) :
    let d := q+1
    let k := j+d
    let P : ℝ := k.factorial * B ^ k
    let Q : ℝ := (d : ℝ) * (2 ^ k * P ^ 2 * B)
    let L₂ := ballNormFactor d
    let A₀ := 1 + L₂ * P + L₂ * (P + (d : ℝ) * Q) * CD
    let A₁ : ℝ := j.factorial * B ^ j
    let C₀ := CF * (1 + A₀) * A₁ + 1
    a ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ C₀ *
      (a ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict S) u + a ^ 2 * F₀ +
        boundaryAmplitude bc a G₀) := by
  dsimp only
  let d := q+1
  let k := j+d
  let P : ℝ := k.factorial * B ^ k
  let Q : ℝ := (d : ℝ) * (2 ^ k * P ^ 2 * B)
  let L₂ := ballNormFactor d
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hL₂ : 0 < L₂ := ballNormFactor_pos d
  let A₀ := 1 + L₂ * P + L₂ * (P + (d : ℝ) * Q) * CD
  let A₁ : ℝ := j.factorial * B ^ j
  have hA₀ : 0 < A₀ := by positivity
  have hA₁ : 0 ≤ A₁ := by positivity
  let C₀ := CF * (1 + A₀) * A₁ + 1
  let μ := volume.restrict S
  let H := flatRegion q flat
  let T := closure H ∩ Metric.ball 0 2
  let S' := H ∩ Metric.ball 0 2
  have hSt : S' ⊆ T := inter_subset_inter_left _ subset_closure
  let v := u - lift
  let f' := fun z => a ^ 2 • ff (Φ z)
  let G' := patchPullFlux a Φ Ψ G
  have hscale' (l : ℕ) (hl : 0 < l) (hlk : l ≤ k) (z : Point d) (hz : z ∈ T) :
      (1 : ℝ) ^ l * ‖iteratedFDeriv ℝ l Φ z‖ ≤ a * B := by
    simpa only [one_pow, one_mul] using (hscale l hl (by omega) z hz).1
  have hf' : JetControl k 1 T (P * (a ^ 2 * Bf)) f' := by
    convert (hff.pull hΦ hTmap ha (by norm_num : (0 : ℝ) < 1) hB hscale').const_smul (a ^ 2) using 1
    · rw [abs_of_nonneg (sq_nonneg a)]
      dsimp [P]; ring
    · rfl
  have hG' (ii : Fin d) : JetControl k 1 T (Q * a * Bg) (fluxRow G' ii) :=
    pull_flux_rows ha hB hΦ hΨ hTmap hscale hG ii
  have hlift' : JetControl k 1 T (P * boundaryAmplitude bc a G₀) (lift ∘ Φ) := by
    convert hlift.pull hΦ hTmap ha (by norm_num : (0 : ℝ) < 1) hB hscale' using 1
    dsimp [P]; ring
  have hv' := smooth_on_pull hΦ hTmap hvs
  have hS'o : IsOpen S' := (flatRegion_open q flat).inter Metric.isOpen_ball
  have hf'c := hf'.mono le_rfl zero_le_one le_rfl hSt le_rfl
  have hG'c (ii : Fin d) := (hG' ii).mono le_rfl zero_le_one le_rfl hSt le_rfl
  let N := L₂ * (P * (a ^ 2 * Bf) + (d : ℝ) * (Q * a * Bg))
  have hN₀ : 0 ≤ N := by positivity
  have hJb (w : List (Fin d)) (hw : w.length ≤ k) :
      normLp 2 (volume.restrict S') (coordinateJet f' w) +
        ∑ ii, normLp 2 (volume.restrict S') (coordinateJet (fluxRow G' ii) w) ≤ N := by
    have h := add_le_add (coordinateJet_norm hS'o inter_subset_right (by positivity) hf'c hw)
      (Finset.sum_le_sum (s := Finset.univ) fun ii _ =>
        coordinateJet_norm hS'o inter_subset_right (by positivity) (hG'c ii) hw)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans_eq (by dsimp [N, L₂]; ring)
  have hbound := hflat bc A' f' (v ∘ Φ) G' (patchPullGradient Φ (gradVec v))
    (coordinateJet f') (fun ii => coordinateJet (fluxRow G' ii)) N
    hN₀ hE' hAs' (fun ii jj α β l hl z hz => hAb' ii jj α β l hl z (hSt hz))
    (weakJet_of_control hS'o inter_subset_right hf'c)
    (fun ii => weakJet_of_control hS'o inter_subset_right (hG'c ii)) hJb hW' hv'
  let μ' := volume.restrict S'
  let U₀ := a ^ (-(d : ℝ) / 2) * normLp 2 μ u
  let rhs := U₀ + a ^ 2 * F₀ + boundaryAmplitude bc a G₀
  have hU₀ : 0 ≤ U₀ := mul_nonneg (by positivity) (by simp [normLp])
  have hGA := boundaryAmplitude_nonneg ha.le hG₀ bc
  have hrhs : 0 ≤ rhs := add_nonneg (add_nonneg hU₀ (by positivity)) hGA
  let e : Point d ≃ₜ Point d :=
    ⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦ.continuous, hΨ.continuous⟩
  have hu' := pull_norm ha e.measurableEmbedding (hmap S' hS'o.measurableSet) hS'map huL
  let : IsFiniteMeasure μ' := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (inter_subset_right.trans Metric.ball_subset_closedBall :
      S' ⊆ Metric.closedBall 0 2)).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hL' := hlift'.mono le_rfl zero_le_one le_rfl hSt le_rfl
  have hLiftN : normLp 2 μ' (lift ∘ Φ) ≤ L₂ * (P * boundaryAmplitude bc a G₀) :=
    normLp_of_control hS'o.measurableSet inter_subset_right (mul_nonneg hP hGA) hL'
  have hval : normLp 2 μ' (v ∘ Φ) ≤ U₀ + L₂ * (P * boundaryAmplitude bc a G₀) := by
    have h := lpNorm_le_add_lpNorm_add (memLp_of_control hS'o.measurableSet hL')
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (f := v ∘ Φ)
    have heq : (v ∘ Φ) + (lift ∘ Φ) = u ∘ Φ := funext fun y => sub_add_cancel .. 
    rw [heq] at h
    exact (show normLp 2 μ' (v ∘ Φ) ≤ normLp 2 μ' (u ∘ Φ) + normLp 2 μ' (lift ∘ Φ) by
      simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using h).trans (add_le_add hu' hLiftN)
  have hNbound : N ≤ L₂ * (P + (d : ℝ) * Q) * CD *
      (a ^ 2 * F₀ + boundaryAmplitude bc a G₀) := by
    calc
      N ≤ L₂ * (P + (d : ℝ) * Q) * (a ^ 2 * Bf + a * Bg) := by
        dsimp [N]
        nlinarith only [mul_nonneg (show 0 ≤ L₂ * P from by positivity) (show 0 ≤ a * Bg from by positivity),
          mul_nonneg (show 0 ≤ L₂ * (d : ℝ) * Q from by positivity)
            (show 0 ≤ a ^ 2 * Bf from by positivity)]
      _ ≤ _ := by rw [mul_assoc (L₂ * (P + (d : ℝ) * Q)) CD];
                    exact mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ L₂ * (P + (d : ℝ) * Q))
  have hvalN : normLp 2 μ' (v ∘ Φ) + N ≤ A₀ * rhs := by
    apply (add_le_add hval hNbound).trans
    rw [← mul_assoc L₂ P]
    exact combine_data_bounds hU₀ (by positivity : 0 ≤ a ^ 2 * F₀) hGA
      (by positivity : 0 ≤ L₂ * P) (by positivity : 0 ≤ L₂ * (P + (d : ℝ) * Q) * CD)
  have hz₂ : z ∈ Metric.ball 0 2 := Metric.ball_subset_ball (by norm_num) hzo.2
  have hzH : z ∈ closure H := hzo.1
  have hΨx : Ψ x = z := by rw [← hzx]; exact hΨΦ z
  have hvsAt : ContDiffAt ℝ ∞ (v ∘ Φ) z := by
    obtain ⟨V, hV, hTV, hvV⟩ := hv'
    exact hvV.contDiffAt (hV.mem_nhds (hTV ⟨hzH, hz₂⟩))
  have hback : a ^ i * ‖iteratedFDeriv ℝ i v x‖ ≤ CF * A₀ * A₁ * rhs := by
    have hcomp := scaled_comp (a := 1) (b := a) (k := i) (C := CF *
      (normLp 2 μ' (v ∘ Φ) + N)) zero_lt_one ha hB
      (hΨ.contDiffAt.of_le (by simp)) (hΨx ▸ hvsAt.of_le (by simp))
      (fun l hl => by simpa only [hΨx] using hbound l (hl.trans hi) z hzo)
      (fun l hl hli => by
        rw [one_mul, ← hzx]
        exact (hscale l hl (by omega) z ⟨hzH, hz₂⟩).2)
    have hident : (v ∘ Φ) ∘ Ψ = v := funext fun y => congrArg v (hΦΨ y)
    rw [hident] at hcomp
    have hfact : (i.factorial : ℝ) * B ^ i ≤ A₁ :=
      mul_le_mul (by exact_mod_cast Nat.factorial_le hi) (pow_le_pow_right₀ hB hi)
        (by positivity) (by positivity)
    have hvalue : CF * (normLp 2 μ' (v ∘ Φ) + N) ≤ CF * (A₀ * rhs) :=
      mul_le_mul_of_nonneg_left hvalN hCF.le
    exact hcomp.trans (by
      calc
        _ = (i.factorial * B ^ i) * (CF * (normLp 2 μ' (v ∘ Φ) + N)) := by ring
        _ ≤ A₁ * (CF * (A₀ * rhs)) :=
          mul_le_mul hfact hvalue (mul_nonneg hCF.le (add_nonneg (by simp [normLp]) hN₀)) hA₁
        _ = _ := by ring)
  have hxK : x ∈ Kp := hzx ▸ hTmap (show z ∈ T from ⟨hzH, hz₂⟩)
  change a ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ C₀ * rhs
  have hsum : u = v + lift := funext fun y => (sub_add_cancel (u y) (lift y)).symm
  have hvx : ContDiffAt ℝ (i : ℕ∞ω) v x := by
    obtain ⟨V, hV, hKV, hVs⟩ := hvs
    exact (hVs.contDiffAt (hV.mem_nhds (hKV hxK))).of_le (by simp)
  have hLx := (hlift.smoothAt hxK).of_le (show (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  rw [hsum, iteratedFDeriv_add_apply hvx hLx]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ha.le _)).trans ?_
  rw [mul_add]
  apply (add_le_add hback (hlift.2 i (by omega) x hxK)).trans
  have h : boundaryAmplitude bc a G₀ ≤ rhs := le_add_of_nonneg_left (add_nonneg hU₀ (by positivity))
  dsimp [C₀]
  nlinarith only [h, mul_nonneg (show 0 ≤ CF * A₁ by positivity) hrhs]


private theorem radius_finish {d m j i : ℕ} {u : Field d m} {x : Point d}
    {μ : Measure (Point d)} {a r θ C₀ F₀ G₀ : ℝ} {bc : BoundaryCondition}
    (ha : 0 < a) (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hθa : θ * r ≤ a)
    (har : a ≤ r) (hi : i ≤ j) (hC₀ : 0 < C₀) (hF₀ : 0 ≤ F₀) (hG₀ : 0 ≤ G₀)
    (hfinala : a ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ C₀ *
      (a ^ (-(d : ℝ) / 2) * normLp 2 μ u + a ^ 2 * F₀ + boundaryAmplitude bc a G₀)) :
    r ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤
      (θ⁻¹ ^ j * C₀ * (1 + θ ^ (-(d : ℝ) / 2))) *
        (r ^ (-(d : ℝ) / 2) * normLp 2 μ u + r ^ 2 * F₀ + boundaryAmplitude bc r G₀) := by
  let C := θ⁻¹ ^ j * C₀ * (1 + θ ^ (-(d : ℝ) / 2))
  let rhs := a ^ (-(d : ℝ) / 2) * normLp 2 μ u + a ^ 2 * F₀ + boundaryAmplitude bc a G₀
  have hrat : r / a ≤ θ⁻¹ := by
    apply (div_le_iff₀ ha).2
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hθ).2 (by simpa [mul_comm] using hθa)
  have hipow : (r / a) ^ i ≤ θ⁻¹ ^ j :=
    (pow_le_pow_left₀ (div_nonneg hr.le ha.le) hrat _).trans
      (pow_le_pow_right₀ (one_le_inv₀ hθ |>.mpr hθ₁) hi)
  let rhs' := r ^ (-(d : ℝ) / 2) * normLp 2 μ u + r ^ 2 * F₀ + boundaryAmplitude bc r G₀
  have hrhs' : rhs ≤ (1 + θ ^ (-(d : ℝ) / 2)) * rhs' := by
    have hnorm := radius_norm_bound (d := d) ha hr hθ hθa (lpNorm_nonneg (f := u) (p := exponent 2) (μ := μ))
    have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le har 2) hF₀
    have hg := boundaryAmplitude_mono har hG₀ bc
    refine (add_le_add (add_le_add hnorm hf) hg).trans ?_
    have hga := boundaryAmplitude_nonneg hr.le hG₀ bc
    exact combine_radius_bounds
      (show 0 ≤ r ^ (-(d : ℝ) / 2) * normLp 2 μ u from mul_nonneg (by positivity) (by simp [normLp]))
      (by positivity : 0 ≤ r ^ 2 * F₀) hga (by positivity : 0 ≤ θ ^ (-(d : ℝ) / 2))
  have hrpow : r ^ i = (r / a) ^ i * a ^ i := by rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
  change r ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ C * rhs'
  rw [hrpow, mul_assoc]
  exact (mul_le_mul hipow (hfinala.trans (mul_le_mul_of_nonneg_left hrhs' hC₀.le))
    (by positivity) (by positivity)).trans_eq (by dsimp [C]; ring)

/-- The fixed-scale local pointwise estimate, assembled from the chart transport and flat regularity
estimates. -/
public theorem LocalSmoothEstimate.of_inputs (hjet : FlatHigherJet.Stmt) :
    LocalSmoothEstimate.Stmt := by
  intro d m
  cases d with
  | zero => intro Ω j hd; omega
  | succ q =>
    intro Ω j hd ell M hell hM
    let d := q + 1
    let k := j + d
    obtain ⟨c, K, hc, hc₁, hK, hchart⟩ := GraphPatchTransport.proof Ω hd
    obtain ⟨ρ, CN, hρ, hρ₁, hCN, hnormal⟩ := conormalMultiplier Ω hd (k + 1)
    obtain ⟨CD, hCD, hdata⟩ := prepare_boundary_data (d := d) (m := m) k M CN hM (by linarith)
    have hK₁ : 0 < K 1 := lt_of_lt_of_le zero_lt_one (hK 1)
    let M' := K (k + 2) * M
    have hM' : 0 ≤ M' := mul_nonneg (zero_le_one.trans (hK _)) hM
    choose CF hCF hflat using fun flat : Bool =>
      normalizedEstimate (q := q) (m := m) hjet FlatJetExtend.proof SupportedJetEmbed.proof flat j (ell / K 1) M'
        (div_pos hell hK₁) hM'
    let B : ℝ := 1 + ∑ i ∈ Finset.range (k + 2), K i
    have hB : 1 ≤ B := by
      have h := Finset.sum_nonneg (s := Finset.range (k + 2)) fun i _ => zero_le_one.trans (hK i)
      dsimp [B]
      linarith
    have hKB (i : ℕ) (hi : i ≤ k + 1) : K i ≤ B :=
      (Finset.single_le_sum (s := Finset.range (k + 2)) (fun i _ => zero_le_one.trans (hK i))
        (Finset.mem_range.mpr (by omega))).trans (by dsimp [B]; linarith)
    let P : ℝ := k.factorial * B ^ k
    let Q : ℝ := (d : ℝ) * (2 ^ k * P ^ 2 * B)
    let L₂ := ballNormFactor d
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    have hL₂ : 0 < L₂ := ballNormFactor_pos d
    let CF' := CF false + CF true
    have hCF' (flat : Bool) : CF flat ≤ CF' := by
      cases flat
      · exact le_add_of_nonneg_right (hCF true).le
      · exact le_add_of_nonneg_left (hCF false).le
    let A₀ := 1 + L₂ * P + L₂ * (P + (d : ℝ) * Q) * CD
    let A₁ : ℝ := j.factorial * B ^ j
    have hA₀ : 0 < A₀ := by positivity
    have hA₁ : 0 ≤ A₁ := by positivity
    let θ := c ^ 3 * ρ / 16
    have hθ : 0 < θ := by positivity
    have hθ₁ : θ ≤ 1 := by
      have hc' : c ^ 3 ≤ 1 := pow_le_one₀ hc.le hc₁
      have h := mul_le_mul hc' hρ₁ hρ.le (zero_le_one : (0 : ℝ) ≤ 1)
      dsimp [θ]
      linarith
    let C₀ := CF' * (1 + A₀) * A₁ + 1
    let C := θ⁻¹ ^ j * C₀ * (1 + θ ^ (-(d : ℝ) / 2))
    have hCF'pos : 0 < CF' := add_pos (hCF _) (hCF _)
    have hC₀ : 0 < C₀ := by positivity
    refine ⟨C, by positivity, ?_⟩
    intro D n hD bc p r A f g u F₀ G₀ _ hr hrguard hEll hF₀ hG₀ hAs hAb hu hf hg hfB hgB he ht
    dsimp only
    have ho := (DomainClassBasic.proof Ω D n hd hD).1
    let S := D ∩ Metric.ball p r
    let μ := volume.restrict S
    have hS : MeasurableSet S := ho.measurableSet.inter Metric.isOpen_ball.measurableSet
    obtain ⟨U, hU, hSU, huU⟩ := hu
    have hcompact : IsCompact (closure S) :=
      (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
        (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
    have huL : MemLp u 2 μ := memLp_compact hS hcompact subset_closure (huU.continuousOn.mono hSU)
    refine ⟨huL, ?_⟩
    intro i hi x hx
    obtain ⟨flat, b, R, hR, hRlo, hRhi, hmargin, hside, hinner⟩ :=
      selectPatch ho hc hc₁ hρ hρ₁ hr hx
    let a := c * R
    have ha : 0 < a := mul_pos hc hR
    have hRr : R ≤ r := hRhi.trans (by linarith [mul_le_of_le_one_left hr.le hρ₁])
    have har : a ≤ r := (mul_le_of_le_one_left hR.le hc₁).trans hRr
    have hθa : θ * r ≤ a := by
      have hh := mul_le_mul_of_nonneg_left hRlo hc.le
      dsimp [θ, a] at hh ⊢
      nlinarith
    have hgR : R ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a :=
      hrguard.imp (hRr.trans ·) id
    have hs' : if flat then Metric.ball b R ⊆ D else b ∈ frontier D := by
      cases flat
      · exact hside
      · exact Metric.ball_subset_closedBall.trans hside
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hΦΨ, _, himage, hinnerimage, hsideimage, hmap, hcharts, hcoeff⟩ :=
      hchart D n hD flat b R hR hgR hs'
    let H := flatRegion q flat
    let T := closure H ∩ Metric.ball 0 2
    let S' := H ∩ Metric.ball 0 2
    let Kp := closure D ∩ Metric.closedBall b R
    have hSt : S' ⊆ T := inter_subset_inter_left _ subset_closure
    have hTmap : MapsTo Φ T Kp := fun z hz =>
      ⟨((hsideimage z hz.2).2).2 hz.1, Metric.ball_subset_closedBall (himage (mem_image_of_mem Φ hz.2))⟩
    have hS'map : Φ '' S' ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨((hsideimage z hz.2).1).2 hz.1, hmargin (hTmap (hSt hz)).2⟩
    have hKp : Kp ⊆ closure D ∩ Metric.ball p r := inter_subset_inter_right _ hmargin
    have hKU : Kp ⊆ U := fun y hy => hSU (Metric.isOpen_ball.closure_inter (hKp hy))
    have hAsp : SmoothCoeffNear Kp A := fun ii jj α β => by
      obtain ⟨V, hV, hSV, hAV⟩ := hAs ii jj α β
      exact ⟨V, hV, hKp.trans hSV, hAV⟩
    have hAbp : ScaledCoeffBound k a Kp M A := fun ii jj α β =>
      ((show JetControl (j + d + 5) r (closure D ∩ Metric.ball p r) M
        (fun y => A y ii jj α β) from ⟨hAs ii jj α β, hAb ii jj α β⟩).mono
        (by dsimp [k, d]; omega) ha.le har hKp le_rfl).2
    have hfp : JetControl k a Kp F₀ f :=
      (show JetControl (j+d+5) r _ F₀ f from ⟨hf, hfB⟩).mono
        (by dsimp [k, d]; omega) ha.le har hKp le_rfl
    have hgp : JetControl (k + 1) a Kp G₀ g :=
      (show JetControl (j+d+5) r _ G₀ g from ⟨hg, hgB⟩).mono
        (by dsimp [k, d]; omega) ha.le har hKp le_rfl
    have hN : bc = .conormal → ∃ ν η, ‖ν‖ ≤ 1 ∧ JetControl (k + 1) a Kp CN η ∧
        ∀ y ∈ frontier D ∩ Metric.ball b R, η y * inner ℝ ν (n y) = 1 := by
      intro _
      cases flat with
      | true =>
        refine ⟨0, 0, by simp, JetControl.zero.mono le_rfl ha.le le_rfl Subset.rfl (by linarith), ?_⟩
        intro y hy
        exact False.elim ((ho.frontier_eq ▸ hy.1).2 (hside (Metric.ball_subset_closedBall hy.2)))
      | false =>
        rcases domain_scale_guard hD hrguard hside with hr₂ | ⟨ν, hν, hn⟩
        · have hRρ : R ≤ ρ / 2 :=
            hRhi.trans (by linarith [mul_le_mul_of_nonneg_left hr₂ hρ.le])
          have ha₁ : a ≤ 1 := (mul_le_of_le_one_left hR.le hc₁).trans (by linarith)
          obtain ⟨ν, η, hν, hη, hηb⟩ := hnormal D n hD b R hside (.inl hRρ)
          exact ⟨ν, η, hν.le, hη.mono le_rfl ha.le ha₁ inter_subset_right le_rfl,
            fun y hy => hηb y ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩⟩
        · refine ⟨ν, fun _ => 1, hν.le,
            (JetControl.const (k := k+1) (a := a) (S := Kp) (1 : ℝ)).mono
              le_rfl ha.le le_rfl Subset.rfl (by simpa using hCN), ?_⟩
          intro y hy
          rw [hn hy.1, real_inner_self_eq_norm_sq, hν]
          norm_num
    have hsub : D ∩ Metric.ball b R ⊆ S := inter_subset_inter_right _ (Metric.ball_subset_closedBall.trans hmargin)
    have hbsub : frontier D ∩ Metric.ball b R ⊆ frontier D ∩ Metric.ball p r :=
      inter_subset_inter_right _ (Metric.ball_subset_closedBall.trans hmargin)
    have hbc : HasBoundaryCondition bc (frontier D ∩ Metric.ball b R) n A u g := by
      cases bc with
      | dirichlet => exact ht.mono hbsub
      | conormal => exact fun y hy => ht y (hbsub hy)
    obtain ⟨lift, ff, G, Bf, Bg, hBf, hBg, hload, hlift, hff, hG, hw⟩ :=
      hdata hd hD ho bc b R a A f g u F₀ G₀ hR ha hF₀ hG₀ hAsp hAbp
        ⟨U, hU, hKU, huU⟩ hfp hgp (he.mono hsub) hbc hN
    let v := u - lift
    let A' := patchPullCoeff a Φ Ψ A
    have hscale (l : ℕ) (hl : 0 < l) (hlk : l ≤ k + 1) (z : Point d) (hz : z ∈ T) :
        ‖iteratedFDeriv ℝ l Φ z‖ ≤ a * B ∧
          a ^ l * ‖iteratedFDeriv ℝ l Ψ (Φ z)‖ ≤ B := by
      obtain ⟨h₁, h₂⟩ := hcharts l hl z hz.2
      exact ⟨h₁.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hKB l hlk) ha.le),
        h₂.trans (hKB l hlk)⟩
    have hAr : ScaledCoeffBound (k+1) R (closure D ∩ Metric.ball b R) M A :=
      fun ii jj α β => ((show JetControl (j+d+5) r _ M (fun y => A y ii jj α β) from
        ⟨hAs ii jj α β, hAb ii jj α β⟩).mono (by dsimp [k, d]; omega) hR.le hRr
          (inter_subset_inter_right _ (Metric.ball_subset_closedBall.trans hmargin)) le_rfl).2
    have hAsr : SmoothCoeffNear (closure D ∩ Metric.ball b R) A := fun ii jj α β => by
      obtain ⟨V, hV, hKV, hAV⟩ := hAsp ii jj α β
      exact ⟨V, hV, (inter_subset_inter_right _ Metric.ball_subset_closedBall).trans hKV, hAV⟩
    obtain ⟨hE', hAs', hAb', hWeak⟩ := hcoeff (k+1) ell M A hEll hAsr hAr
    have hW' := hWeak bc ff v G (gradVec v) hw
    have hvs : SmoothNear Kp v := by
      obtain ⟨V, hV, hKV, hlV⟩ := hlift.1
      exact ⟨U ∩ V, hU.inter hV, subset_inter hKU hKV,
        (huU.mono inter_subset_left).sub (hlV.mono inter_subset_right)⟩
    obtain ⟨z, hz, hzx⟩ := hinnerimage hinner
    have hz₂ : z ∈ Metric.ball 0 2 := Metric.ball_subset_ball (by norm_num) hz
    have hzH : z ∈ closure H := (hsideimage z hz₂).2.1 (hzx.symm ▸ hx.1)
    have hzo : z ∈ closure H ∩ Metric.ball 0 (1 / 2) :=
      ⟨hzH, Metric.ball_subset_ball (by norm_num) hz⟩
    let U₀ := a ^ (-(d : ℝ) / 2) * normLp 2 μ u
    let rhs := U₀ + a ^ 2 * F₀ + boundaryAmplitude bc a G₀
    have hU₀ : 0 ≤ U₀ := mul_nonneg (by positivity) (by simp [normLp])
    have hGA := boundaryAmplitude_nonneg ha.le hG₀ bc
    have hrhs : 0 ≤ rhs := add_nonneg (add_nonneg hU₀ (by positivity)) hGA
    have hfinala : a ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ C₀ * rhs := by
      have hh := estimate_on_chart (hCF flat) (hflat flat) hB hCD ha hF₀ hG₀ hBf hBg
        huL hΦ hΨ hΨΦ hΦΨ hTmap hS'map hmap hscale hload hlift hff hG hvs
        hE' hAs' hAb' hW' hi hzx hzo
      dsimp only at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ hrhs
      change CF flat * (1 + A₀) * A₁ + 1 ≤ C₀
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCF' flat) (by positivity)) hA₁) 1
    have hfin := radius_finish ha hr hθ hθ₁ hθa har hi hC₀ hF₀ hG₀ hfinala
    cases bc <;> exact hfin

end BoundaryLayers
