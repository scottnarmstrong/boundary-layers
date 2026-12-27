/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Statements.Expansion.HalfSpace
import Mathlib.Analysis.Normed.Operator.Prod
import BoundaryLayers.Proofs.Expansion.LayerFirst.Bounds
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Expansion.Parameters.Half
import BoundaryLayers.Proofs.Expansion.Parameters.Periodic
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Expansion.JetCalculus.Composition
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion

/-! The first layer on a piece, with boundary values which depend on the slow point. Expansion paper, Lemma 6.2. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

private theorem region_subset : col.region ⊆ thickening (2 * col.radius) Ω.boundary :=
  thickening_mono (by linarith [col.radius_pos]) _

private theorem foot_mem_region {p : Point d} (hp : p ∈ col.region) : col.foot p ∈ col.region :=
  self_subset_thickening col.radius_pos _ (col.foot_mem_boundary (region_subset hp))

/-- All derivatives of a trace field are bounded. -/
private theorem trace_bounded {S : Set (Point d)} {h : Point d × Point d → Value m} (hh : IsTraceField col S h)
    (hs : ContDiffOn ℝ ∞ h (col.region ×ˢ univ)) (j : ℕ) :
    ∃ K, ∀ z ∈ col.region ×ˢ (univ : Set (Point d)), ‖iteratedFDeriv ℝ j h z‖ ≤ K := by
  have hU : IsOpen col.region := isOpen_thickening
  have hsub : Ω.boundary ⊆ col.region := self_subset_thickening col.radius_pos _
  have h1 : ∀ i, ∃ M, ∀ p ∈ Ω.boundary, ∀ y, ‖iteratedFDeriv ℝ i h (p, y)‖ ≤ M := fun i =>
    Parameters.periodic_bound hU hs hh.periodic hsub (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (Ω.bounded.closure.subset frontier_subset_closure)) i
  choose M hM using h1
  have h2 := fun i => col.exists_bound_foot i
  choose N hN using h2
  set B := ∑ i ∈ Finset.range (j + 1), |M i| with hB
  set D := 1 + ∑ i ∈ Finset.range (j + 1), |N i| with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hu : JetBound (ContinuousLinearMap.id ℝ _) j (Ω.boundary ×ˢ (univ : Set (Point d))) (fun _ => B) h := by
    rw [JetBound.id_iff]
    intro i hi z hz
    refine (hM i z.1 hz.1 z.2).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  set ψ : Point d × Point d → Point d × Point d := fun z => (col.foot z.1, z.2) with hψ
  have hfoot : ∀ z ∈ col.region ×ˢ (univ : Set (Point d)), ContDiffAt ℝ ∞ (fun z => col.foot z.1) z :=
    fun z hz => (col.contDiffAt_foot (region_subset hz.1)).comp z contDiffAt_fst
  have sψ : SmoothNear (col.region ×ˢ (univ : Set (Point d))) ψ := by
    refine ⟨_, hU.prod isOpen_univ, Subset.rfl, fun z hz => ?_⟩
    exact ((hfoot z hz).prodMk contDiffAt_snd).contDiffWithinAt
  have su : SmoothNear (Ω.boundary ×ˢ (univ : Set (Point d))) h :=
    ⟨_, hU.prod isOpen_univ, prod_mono hsub Subset.rfl, hs⟩
  have hder : ∀ i, 1 ≤ i → i ≤ j → ∀ z ∈ col.region ×ˢ (univ : Set (Point d)),
      ‖(iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => ContinuousLinearMap.id ℝ _‖ ≤ D ^ i := by
    intro i hi hij z hz
    have e : ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => ContinuousLinearMap.id ℝ _) =
        iteratedFDeriv ℝ i ψ z := ContinuousMultilinearMap.ext fun _ => rfl
    rw [e]
    have hND : |N i| ≤ D := by
      refine (Finset.single_le_sum (f := fun i => |N i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (show i < j + 1 by omega))).trans ?_
      exact le_add_of_nonneg_left zero_le_one
    have hDi : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    have h3 : ‖iteratedFDeriv ℝ i (fun z : Point d × Point d => col.foot z.1) z‖ ≤ D := by
      have hopen : IsOpen (thickening (2 * col.radius) Ω.boundary) := isOpen_thickening
      have h4 := (ContinuousLinearMap.fst ℝ (Point d) (Point d)).iteratedFDerivWithin_comp_right
        (f := col.foot) (n := ∞) col.smooth.1 hopen.uniqueDiffOn
        (hopen.preimage (ContinuousLinearMap.fst ℝ (Point d) (Point d)).continuous).uniqueDiffOn
        (x := z) (region_subset hz.1) (i := i) (by exact_mod_cast le_top)
      rw [iteratedFDerivWithin_of_isOpen i (hopen.preimage (ContinuousLinearMap.fst ℝ (Point d) (Point d)).continuous)
        (show z ∈ (ContinuousLinearMap.fst ℝ (Point d) (Point d)) ⁻¹' _ from region_subset hz.1),
        iteratedFDerivWithin_of_isOpen i hopen (show (ContinuousLinearMap.fst ℝ (Point d) (Point d)) z ∈ _ from
          region_subset hz.1)] at h4
      change ‖iteratedFDeriv ℝ i (col.foot ∘ ContinuousLinearMap.fst ℝ (Point d) (Point d)) z‖ ≤ D
      rw [h4]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) ((hN i _ hz.1).trans ((le_abs_self _).trans hND))
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ..
    have h5 : ‖iteratedFDeriv ℝ i (Prod.snd : Point d × Point d → Point d) z‖ ≤ D := by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have h7 : fderiv ℝ (Prod.snd : Point d × Point d → Point d) =
          fun _ => ContinuousLinearMap.snd ℝ (Point d) (Point d) := funext fun _ => fderiv_snd
      rw [h7]
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact (ContinuousLinearMap.norm_snd_le ..).trans hD1
      | succ n =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
        simpa using zero_le_one.trans hD1
    rw [hψ, iteratedFDeriv_prodMk (hfoot z hz) contDiffAt_snd (by exact_mod_cast le_top),
      ContinuousMultilinearMap.opNorm_prod]
    exact (max_le h3 h5).trans hDi
  have h8 := hu.comp_smooth_id su sψ (fun z hz => ⟨col.foot_mem_boundary (region_subset hz.1), mem_univ _⟩)
    hD1 hder
  refine ⟨j.factorial * D ^ j * B, fun z hz => ?_⟩
  have e : h =ᶠ[𝓝 z] fun z => h (ψ z) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds hz] with y hy
    exact hh.foot y.1 hy.1 y.2
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
  exact JetBound.id_iff.1 h8 j le_rfl z hz

private theorem weight_le {T t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) (M : ℕ) :
    layerWeight T M t ≤ T ^ M * ((1 + t) ^ M)⁻¹ := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have h1 : 0 < 1 + t / T := add_pos_of_pos_of_nonneg one_pos (div_nonneg ht hT0.le)
  have h2 : 1 + t ≤ T * (1 + t / T) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hT0.ne']
    linarith
  have h3 : (1 + t) ^ M ≤ T ^ M * (1 + t / T) ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 M
  unfold layerWeight
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos h1 _) (pow_pos (by linarith) _), one_mul]
  exact h3

private theorem weight_nonneg {T t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) (M : ℕ) : 0 ≤ layerWeight T M t :=
  inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one (div_nonneg ht (zero_le_one.trans hT))) _)

private theorem defect_zero (ε : ℝ) (ν : Point d) (i : Fin d) (z : Point d × Point d × ℝ) :
    defect col ε ν i (0 : LayerField d m) z = 0 := by
  have h : fderiv ℝ (0 : LayerField d m) = 0 := fderiv_zero
  simp [defect, h]

end BoundaryLayers.LayerFirst

namespace BoundaryLayers

open LayerFirst

public theorem Expansion.LayerFirst.of_inputs (hD : Expansion.HalfDecay.Stmt) : Expansion.LayerFirst.Stmt := by
  intro d m Ω col ell hd hell σ r M
  obtain ⟨kD, hkD⟩ := hD (d := d) (m := m) ell hd hell σ r M
  obtain ⟨c, hc, hbounds⟩ := layer_bounds d m r
  refine ⟨kD + r, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨CD, hCD, hdec⟩ := hkD M₀ H hM₀ hH
  set K : ℝ := 2 ^ r * d * m ^ 2 * M₀ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(1 + K) * c * CD, by positivity, fun A he hs hcA q S ν T hP h Θ hh hb => ?_⟩
  have hν : ‖ν‖ = 1 := hP.unit
  have hT : 1 ≤ T := hP.scale.1
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hU : IsOpen col.region := isOpen_thickening
  have hUo : IsOpen (col.region ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  -- the data
  have hhs : ContDiffOn ℝ ∞ h (col.region ×ˢ univ) := by
    obtain ⟨O, hO, hsub, hsm⟩ := hh.smooth
    exact hsm.mono hsub
  have hz0 : ∀ i : Fin d, SmoothNear (depthSet col.region) ((0 : Fin d → LayerField d m) i) ∧
      (∀ p ∈ col.region, ∀ t ≥ 0, Periodic fun y => (0 : Fin d → LayerField d m) i (p, y, t)) ∧
      LocallyRapid col.region ((0 : Fin d → LayerField d m) i) := by
    intro i
    refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun p _ t _ y k => rfl, ?_⟩
    intro K' _ _ r' M'
    refine ⟨0, fun z _ j _ => ?_⟩
    have e : iteratedFDeriv ℝ j ((0 : Fin d → LayerField d m) i) z = 0 :=
      congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ)) z
    rw [e]
    simp
  obtain ⟨W, sW, hWp, hW⟩ := Expansion.HalfParameter.proof ell A hd he hs ν hν col.region hU h 0 hh.smooth
    hh.periodic hz0
  have F : Family A ν col.region h W :=
    ⟨hhs, hh.periodic, sW, hWp, fun p hp => (hW p hp).1, trace_bounded hh hhs⟩
  -- decay at all orders
  have hall : ∀ r' M', ∃ k' C' MA, 0 ≤ MA ∧ CoefficientBound r' MA A ∧ Decays A ν T k' r' M' C' := by
    intro r' M'
    obtain ⟨k', hk'⟩ := hD (d := d) (m := m) ell hd hell σ r' M'
    obtain ⟨MA, hMA0, hMA⟩ := Decay.exists_coefficientBound hs (max k' r')
    obtain ⟨C', -, h'⟩ := hk' MA H hMA0 hH
    exact ⟨k', C', MA, hMA0, Decay.coefficientBound_mono hMA (le_max_right _ _),
      h' A he hs (Decay.coefficientBound_mono hMA (le_max_left _ _)) ν T hν hT hP.gap⟩
  have hall1 : ∀ r', ∃ k' C', Decays A ν T k' r' 1 C' := fun r' => by
    obtain ⟨k', C', -, -, -, h'⟩ := hall r' 1
    exact ⟨k', C', h'⟩
  have hdecA : Decays A ν T kD r M CD :=
    hdec A he hs (Decay.coefficientBound_mono hcA (Nat.le_add_right _ _)) ν T hν hT hP.gap
  have hβ : ContDiffOn ℝ ∞ (βf ν W) (col.region ×ˢ univ) :=
    contDiffOn_infty.2 fun n => contDiffOn_dfast_beta hd he hs hν hU hT0 hall1 n [] h W F
  obtain ⟨OW, hOW, hsubW, hsW⟩ := sW
  have slice : ∀ p ∈ col.region, SliceDecay ν T r M CD Θ W p := fun p hp =>
    F.sliceDecay hdecA hp (cellJetBound_of hU hhs (hb.of_le (Nat.le_add_right _ _)) hp)
  -- dependence on the foot only, and the support
  have hcyl : ∀ p ∈ col.region, SmoothNear (cylinder d) fun w => W (p, w) := fun p hp =>
    smoothNear_slice F.Ws hp
  have hWfoot : ∀ p ∈ col.region, EqOn (fun w => W (p, w)) (fun w => W (col.foot p, w)) (cylinder d) := by
    intro p hp
    have h2 := F.sol _ (foot_mem_region hp)
    have e : (fun y => h (col.foot p, y)) = fun y => h (p, y) := funext fun y => (hh.foot p hp y).symm
    rw [e] at h2
    exact Expansion.HalfUnique.proof ell A hd he hs ν hν _ 0 _ _
      (fun _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) (F.sol p hp) h2
  have hW0 : ∀ p ∈ col.region, col.foot p ∉ S → EqOn (fun w => W (p, w)) 0 (cylinder d) := by
    intro p hp hpS
    have h2 := F.sol p hp
    have e : (fun y => h (p, y)) = 0 := funext fun y => hh.support p hp hpS y
    rw [e] at h2
    exact Expansion.HalfUnique.proof ell A hd he hs ν hν _ 0 _ _
      (fun _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) h2 (halfSolution_zero A ν)
  have βfoot : ∀ p ∈ col.region, ∀ θ, βf ν W (p, θ) = βf ν W (col.foot p, θ) := by
    intro p hp θ
    unfold βf limUnder
    refine congrArg _ (Filter.map_congr ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hWfoot p hp (show (θ - t • ν, t) ∈ cylinder d from by simpa [cylinder] using ht)
  have β0 : ∀ p ∈ col.region, col.foot p ∉ S → ∀ θ, βf ν W (p, θ) = 0 := by
    intro p hp hpS θ
    refine Tendsto.limUnder_eq (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hW0 p hp hpS (show (θ - t • ν, t) ∈ cylinder d from by simpa [cylinder] using ht)).symm
  have mem_cyl : ∀ z ∈ layerSet col, z.2 ∈ cylinder d := fun z hz => by
    simpa [cylinder] using hz.2
  -- the flux
  set Q : Fin d → LayerField d m := fun i z =>
    act (A z.2.1) (fun j => frozenD ν j W z + defect col (q ^ 4) ν j 0 z) i with hQ
  have eQ : ∀ i, Q i = fun z => act (A z.2.1) (fun j => frozenD ν j W z) i := by
    intro i
    funext z
    simp only [hQ, defect_zero, add_zero]
  have hfD : ∀ j, EqOn (frozenD ν j W) (Df ν j W) OW := fun j z hz =>
    (fderiv_slice hOW hsW hz _).symm
  have sfD : ∀ j, ContDiffOn ℝ ∞ (frozenD ν j W) OW := fun j =>
    (dfast_contDiffOn hOW hsW _).congr (hfD j)
  have sQ : ∀ i, ContDiffOn ℝ ∞ (Q i) OW := by
    intro i
    rw [eQ i]
    exact contDiffOn_act (A := fun z : Point d × Point d × ℝ => A z.2.1)
      (fun i j α β => ((hs.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn) sfD i
  have hQD : ∀ i, EqOn (fun z => act (A z.2.1) (fun j => Df ν j W z) i) (Q i) OW := by
    intro i z hz
    rw [eQ i]
    exact congrArg (fun G => act (A z.2.1) G i) (funext fun j => (hfD j hz).symm)
  have Qcyl : ∀ i, ∀ z ∈ layerSet col, Q i z = act (A z.2.1) (fun j => phaseD ν j (fun w => W (z.1, w)) z.2) i :=
    fun i z hz => (hQD i (hsubW hz)).symm
  -- the remainder
  set O : Set (Point d × Point d × ℝ) := OW ∩ {z | z.1 ∈ col.region} with hOdef
  have hO : IsOpen O := hOW.inter (hU.preimage continuous_fst)
  have hsubO : layerSet col ⊆ O := subset_inter hsubW fun z hz => hz.1
  have sZ : ContDiffOn ℝ ∞ (Zf ν W) O := by
    refine (hsW.mono inter_subset_left).sub ?_
    refine hβ.comp (g := βf ν W)
      (f := fun z : Point d × Point d × ℝ => (z.1, z.2.1 + z.2.2 • ν)) (by fun_prop) ?_
    exact fun z hz => ⟨hz.2, mem_univ _⟩
  have Zlayer : IsLayerField col S (Zf ν W) := by
    refine ⟨⟨O, hO, hsubO, sZ⟩, fun p hp t ht y k => ?_, fun z hz => ?_, fun z hz hzS => ?_⟩
    · have h1 : βf ν W (p, y + t • ν + lattice k) = βf ν W (p, y + t • ν) := (slice p hp).smooth.2 (y + t • ν) k
      have h2 : W (p, y + lattice k, t) = W (p, y, t) := hWp p t y k
      simp only [Zf]
      rw [h2, add_right_comm, h1]
    · have h1 : W z = W (col.foot z.1, z.2) := hWfoot z.1 hz.1 (mem_cyl z hz)
      simp only [Zf, h1, βfoot z.1 hz.1]
    · have h1 : W z = 0 := hW0 z.1 hz.1 hzS (mem_cyl z hz)
      simp only [Zf, h1, β0 z.1 hz.1 hzS, sub_zero]
  have Qlayer : ∀ i, IsLayerField col S (Q i) := by
    intro i
    refine ⟨⟨OW, hOW, hsubW, sQ i⟩, fun p _ t _ y k => ?_, fun z hz => ?_, fun z hz hzS => ?_⟩
    · have h1 : ∀ j, frozenD ν j W (p, y + lattice k, t) = frozenD ν j W (p, y, t) := by
        intro j
        have e : (fun x : Point d × Point d × ℝ => W (x + (0, lattice k, 0))) = W := by
          funext x
          have := hWp x.1 x.2.2 x.2.1 k
          simpa [Prod.add_def] using this
        have h2 := congrArg (fun G => fderiv ℝ G (p, y, t)) e
        simp only [fderiv_comp_add_right] at h2
        have h3 := congrArg (fun L => L ((0, basis j, -ν j) : Point d × Point d × ℝ)) h2
        simpa [Prod.add_def, frozenD] using h3
      simp only [eQ i, h1, hs.1 y k]
    · have hz' : (col.foot z.1, z.2) ∈ layerSet col := ⟨foot_mem_region hz.1, hz.2⟩
      rw [Qcyl i z hz, Qcyl i _ hz']
      refine congrArg (fun G => act (A z.2.1) G i) (funext fun j => ?_)
      exact phaseD_eqOn (hcyl _ hz.1) (hcyl _ (foot_mem_region hz.1)) (hWfoot z.1 hz.1) (mem_cyl z hz)
    · rw [Qcyl i z hz]
      have h1 : ∀ j, phaseD ν j (fun w => W (z.1, w)) z.2 = 0 := by
        intro j
        rw [phaseD_eqOn (hcyl _ hz.1) (v := 0) ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
          (hW0 z.1 hz.1 hzS) (mem_cyl z hz)]
        simp [phaseD]
      simp only [h1]
      ext α
      simp [act, vec]
  -- bounds
  have bounds := hbounds ell A hd he hs ν hν col.region hU T hT0 kD M CD M₀ hdecA hM₀
    (Decay.coefficientBound_mono hcA (Nat.le_add_left _ _)) hall1 h W F (q ^ 3 * T) Θ hb
  obtain ⟨bZ, bD, bQ, bβ⟩ := bounds
  have hΘ : ∀ p ∈ col.region, 0 ≤ Θ := fun p hp => hb.nonneg (z := (p, 0)) ⟨hp, mem_univ _⟩
  have hfinal : ∀ p ∈ col.region, ∀ X : ℝ, 0 ≤ X →
      c * (CD * Θ * X) ≤ (1 + K) * c * CD * Θ * X ∧
      K * (c * (CD * Θ * X)) ≤ (1 + K) * c * CD * Θ * X := by
    intro p hp X hX
    have h0 : 0 ≤ c * (CD * Θ * X) := mul_nonneg hc.le (mul_nonneg (mul_nonneg hCD.le (hΘ p hp)) hX)
    have e : (1 + K) * c * CD * Θ * X = c * (CD * Θ * X) + K * (c * (CD * Θ * X)) := by ring
    rw [e]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hK0 h0), le_add_of_nonneg_left h0⟩
  have gradZ : ∀ i, EqOn (Df ν i W) (frozenD ν i (Zf ν W)) O := by
    intro i z hz
    have hzU : z.1 ∈ col.region := hz.2
    set x : Point d × Point d := (z.1, z.2.1 + z.2.2 • ν) with hx
    let Λ : Point d × Point d × ℝ →L[ℝ] Point d × Point d :=
      (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).comp
          (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))
    have hβd : HasFDerivAt (βf ν W) (fderiv ℝ (βf ν W) x) (Λ z) :=
      ((hβ.contDiffAt (hUo.mem_nhds (show x ∈ col.region ×ˢ (univ : Set (Point d)) from
        ⟨hzU, mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
    have hWd : DifferentiableAt ℝ W z := (hsW.contDiffAt (hOW.mem_nhds hz.1)).differentiableAt (by simp)
    have eZ : Zf ν W = fun z => W z - (βf ν W ∘ Λ) z := rfl
    have hZd := hWd.hasFDerivAt.fun_sub (hβd.comp z Λ.hasFDerivAt)
    set u : Point d := basis i - ν i • ν with hu
    have hΛ : Λ (0, basis i, -ν i) = (0, u) := by
      simp [Λ, hu, sub_eq_add_neg]
    have hinner : inner ℝ ν u = 0 := by
      rw [hu, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]
      simp [basis, EuclideanSpace.inner_single_right]
    have hfree : fderiv ℝ (βf ν W) x (0, u) = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • ((0, u) : Point d × Point d)) (0, u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, u) : Point d × Point d)).const_add x
      have h2 : HasFDerivAt (βf ν W) (fderiv ℝ (βf ν W) x) (x + (0 : ℝ) • ((0, u) : Point d × Point d)) := by
        rw [zero_smul, add_zero]
        exact hβd
      have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
      have h4 : (βf ν W ∘ fun s : ℝ => x + s • ((0, u) : Point d × Point d)) = fun _ => βf ν W x := by
        funext s
        have h5 := (slice z.1 hzU).free (z.2.1 + z.2.2 • ν) (s • u) (by rw [inner_smul_right, hinner, mul_zero])
        have e : x + s • ((0, u) : Point d × Point d) = (z.1, z.2.1 + z.2.2 • ν + s • u) := by
          simp [hx, Prod.add_def]
        change βf ν W (x + s • (0, u)) = βf ν W x
        rw [e]
        exact h5
      rw [h4] at h3
      exact h3.unique (hasDerivAt_const _ _)
    rw [← hfD i hz.1]
    change fderiv ℝ W z (0, basis i, -ν i) = fderiv ℝ (Zf ν W) z (0, basis i, -ν i)
    rw [eZ, hZd.fderiv, _root_.sub_apply, ContinuousLinearMap.comp_apply, hΛ, hfree, sub_zero]
  have stepB : StepBounds col ν (q ^ 3 * T) T r M ((1 + K) * c * CD * Θ) (Zf ν W) Q := by
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · exact bZ.mono fun z hz => (hfinal z.1 hz.1 _ (weight_nonneg hT hz.2 M)).1
    · refine ((bD i).congr_near fun z hz => ?_).mono fun z hz => ?_
      · filter_upwards [hO.mem_nhds (hsubO hz)] with y hy using (gradZ i hy).symm
      · have h1 := (hfinal z.1 hz.1 _ (div_nonneg (weight_nonneg hT hz.2 M) (add_nonneg zero_le_one hz.2))).1
        simpa only [mul_div_assoc] using h1
    · refine ((bQ i).congr_near fun z hz => ?_).mono fun z hz => ?_
      · filter_upwards [hOW.mem_nhds (hsubW hz)] with y hy using (hQD i hy).symm
      · have h1 := (hfinal z.1 hz.1 _ (div_nonneg (weight_nonneg hT hz.2 M) (add_nonneg zero_le_one hz.2))).2
        simpa only [mul_div_assoc, hK] using h1
  -- rapid decay
  have rapid : (∀ r' M' : ℕ, ∃ B : ℝ, JetBound (ContinuousLinearMap.id ℝ _) r' (layerSet col)
        (fun z => B * ((1 + z.2.2) ^ M')⁻¹) (Zf ν W)) ∧
      ∀ i, ∀ r' M' : ℕ, ∃ B : ℝ, JetBound (ContinuousLinearMap.id ℝ _) r' (layerSet col)
        (fun z => B * ((1 + z.2.2) ^ M')⁻¹) (Q i) := by
    have key : ∀ r' M' : ℕ, (∃ B : ℝ, JetBound (ContinuousLinearMap.id ℝ _) r' (layerSet col)
          (fun z => B * ((1 + z.2.2) ^ M')⁻¹) (Zf ν W)) ∧
        ∀ i, ∃ B : ℝ, JetBound (ContinuousLinearMap.id ℝ _) r' (layerSet col)
          (fun z => B * ((1 + z.2.2) ^ M')⁻¹) (Q i) := by
      intro r' M'
      obtain ⟨k', C', MA, hMA0, hMA, hdec'⟩ := hall r' M'
      obtain ⟨c', hc', hbounds'⟩ := layer_bounds d m r'
      obtain ⟨Θ', hΘ'0, hΘ'⟩ := F.exists_bound (k' + r')
      obtain ⟨bZ', -, bQ', -⟩ := hbounds' ell A hd he hs ν hν col.region hU T hT0 k' M' C' MA hdec' hMA0 hMA
        hall1 h W F 1 Θ' hΘ'
      rw [slowScale_one] at bZ' bQ'
      have main : ∀ X : ℝ, 0 ≤ X → ∀ t : ℝ, 0 ≤ t → ∀ Y : ℝ, 0 ≤ Y → Y ≤ layerWeight T M' t →
          X * (c' * (C' * Θ' * Y)) ≤ X * (c' * (|C'| * Θ')) * T ^ M' * ((1 + t) ^ M')⁻¹ := by
        intro X hX t ht Y hY0 hY
        have h1 : C' * Θ' * Y ≤ |C'| * Θ' * (T ^ M' * ((1 + t) ^ M')⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hΘ'0) (hY.trans (weight_le hT ht M'))
            hY0 (mul_nonneg (abs_nonneg _) hΘ'0)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc'.le) hX
        refine h2.trans_eq ?_
        ring
      refine ⟨⟨1 * (c' * (|C'| * Θ')) * T ^ M', bZ'.mono fun z hz => ?_⟩,
        fun i => ⟨(2 ^ r' * d * m ^ 2 * MA) * (c' * (|C'| * Θ')) * T ^ M',
          ((bQ' i).congr_near fun z hz => ?_).mono fun z hz => ?_⟩⟩
      · simpa only [one_mul] using main 1 zero_le_one z.2.2 hz.2 _ (weight_nonneg hT hz.2 M') le_rfl
      · filter_upwards [hOW.mem_nhds (hsubW hz)] with y hy using (hQD i hy).symm
      · have h3 : (1 : ℝ) ≤ 1 + z.2.2 := le_add_of_nonneg_right hz.2
        have h4 := main (2 ^ r' * d * m ^ 2 * MA) (by positivity) z.2.2 hz.2 (layerWeight T M' z.2.2 / (1 + z.2.2))
          (div_nonneg (weight_nonneg hT hz.2 M') (by linarith)) (div_le_self (weight_nonneg hT hz.2 M') h3)
        simpa only [mul_div_assoc] using h4
    exact ⟨fun r' M' => (key r' M').1, fun i r' M' => (key r' M').2 i⟩
  refine ⟨W, Zf ν W, Q, βf ν W, ?_, ⟨Zlayer, rapid.1⟩, fun i => ⟨Qlayer i, rapid.2 i⟩, ?_, ?_, ?_, stepB⟩
  · refine ⟨⟨OW, hOW, hsubW, hsW⟩, hWp, fun p hp i => ?_, fun z i => rfl, fun z hz ht => ?_,
      fun p hp y => (F.sol p hp).trace y, fun p hp θ => (slice p hp).tends θ, fun p y t => rfl⟩
    · have : SFinite (torus d) := by unfold torus; infer_instance
      refine (memLp_congr_ae ?_).1 ((F.sol p hp).energy i)
      have h1 := (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
        (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h1] with w hw
      have hz : (p, w) ∈ layerSet col := ⟨hp, le_of_lt (mem_Ioi.1 hw)⟩
      exact (hfD i (hsubW hz)).symm
    · have hR : ∀ i, defect col (q ^ 4) ν i ((0 : Fin d → LayerField d m) i) z = 0 := fun i =>
        defect_zero _ _ _ _
      simp only [hR, Finset.sum_const_zero, neg_zero]
      obtain ⟨p, y, t⟩ := z
      have hp : p ∈ col.region := hz.1
      have h1 := (F.sol p hp).equation y t ht
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℝ (Q i) (p, y, t) (0, basis i, -ν i) = fderiv ℝ _ (y, t) (basis i, -ν i)
      rw [← fderiv_slice hOW (sQ i) (hsubW hz)]
      refine DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_) ((basis i, -ν i) : Point d × ℝ)
      have hpos : IsOpen {w : Point d × ℝ | 0 < w.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [hpos.mem_nhds (show (y, t) ∈ {w : Point d × ℝ | 0 < w.2} from ht)] with w hw
      rw [Qcyl i (p, w) ⟨hp, le_of_lt hw⟩]
      simp only [Pi.zero_apply, add_zero]
  · refine ⟨⟨_, hUo, Subset.rfl, hβ⟩, fun p hp => (slice p hp).smooth.2, fun p hp y => βfoot p hp y,
      fun p hp hpS y => β0 p hp hpS y⟩
  · exact fun p hp => (slice p hp).free
  · exact bβ.mono fun z hz => by
      have h1 := (hfinal z.1 hz.1 1 zero_le_one).1
      simpa only [mul_one] using h1

end BoundaryLayers
