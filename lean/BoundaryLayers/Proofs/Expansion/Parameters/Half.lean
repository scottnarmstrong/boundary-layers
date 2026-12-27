/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Expansion.Parameters.Estimate
import BoundaryLayers.Proofs.Expansion.Parameters.Extension
import BoundaryLayers.Proofs.Expansion.HalfBasics.Solve
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Half-space problems whose data depend smoothly on a parameter. Expansion paper, (IV) and the rule for
parameters in Section 4.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Parameters

variable {d m : ℕ}

private instance : SFinite (torus d) := by unfold torus; infer_instance

private instance : IsFiniteMeasure (torus d) := by
  refine ⟨?_⟩
  rw [(TorusQuotientMeasure.proof d).2]
  exact ENNReal.one_lt_top

/-! ## The weight in the depth -/

private def weight (t : ℝ) : ℝ := ((1 + t) ^ 2)⁻¹

private theorem ae_cylinder (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, z ∈ cylinder d := by
  have : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
      (ae_restrict_mem measurableSet_Ioi)
  exact this.mono fun z (hz : 0 < z.2) => le_of_lt hz

private theorem weight_memLp (d : ℕ) : MemLp (fun z : Point d × ℝ => weight z.2) 2 (cylinderMeasure d) := by
  have h : MemLp weight 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : AEStronglyMeasurable weight (volume.restrict (Ioi (0 : ℝ))) := by
      refine Measurable.aestronglyMeasurable ?_
      unfold weight
      fun_prop
    rw [memLp_two_iff_integrable_sq hm]
    refine (integrable_inv_one_add_sq.restrict (s := Ioi (0 : ℝ))).mono' (hm.pow 2) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (sq_nonneg _), weight, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
    calc 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      _ = (1 + t) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + t) ^ 2 * (1 + t) ^ 2 := by gcongr
      _ = ((1 + t) ^ 2) ^ 2 := by ring
  exact h.comp_snd (torus d)

private theorem jet_aemeasurable {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) (j : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ j f) (cylinderMeasure d) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ j f) (cylinder d) := fun z hz =>
    (((contDiffAt_of_smoothNear hf hz).iteratedFDeriv_right (m := 0) (i := j)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt).continuousWithinAt
  have hcl : IsClosed (cylinder d) := isClosed_le continuous_const continuous_snd
  have h := hc.aestronglyMeasurable (μ := cylinderMeasure d) hcl.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_cylinder d)] at h

private theorem jet_memLp {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) (j : ℕ) {B : ℝ}
    (hB : ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ j f z‖ ≤ B * weight z.2) :
    MemLp (iteratedFDeriv ℝ j f) 2 (cylinderMeasure d) :=
  ((weight_memLp d).const_mul B).mono' (jet_aemeasurable hf j) ((ae_cylinder d).mono hB)

private theorem momentNorm_le (d m r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Fin d → LiftFunction d m) (B : ℝ),
    0 ≤ B → (∀ i, SmoothNear (cylinder d) (F i)) →
    (∀ i, ∀ j ≤ r, ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ j (F i) z‖ ≤ B * weight z.2) →
    momentNorm 0 r F ≤ c * B := by
  let w : ℝ := (eLpNorm (fun z : Point d × ℝ => weight z.2) 2 (cylinderMeasure d)).toReal
  refine ⟨d * (r + 1) * w, mul_nonneg (by positivity) ENNReal.toReal_nonneg, fun F B hB hF hb => ?_⟩
  have h1 : ∀ i, ∀ j ∈ Finset.range (r + 1),
      normLp 2 (cylinderMeasure d) (fun z => z.2 ^ 0 • iteratedFDeriv ℝ j (F i) z) ≤ B * w := by
    intro i j hj
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [pow_zero, one_smul]
    have hm := jet_aemeasurable (hF i) j
    have he : exponent 2 = 2 := by simp [exponent]
    unfold normLp
    rw [he, ← toReal_eLpNorm]
    have h2 : eLpNorm (iteratedFDeriv ℝ j (F i)) 2 (cylinderMeasure d) ≤
        eLpNorm (B • fun z : Point d × ℝ => weight z.2) 2 (cylinderMeasure d) :=
      eLpNorm_mono_ae_real hm ((ae_cylinder d).mono fun z hz => hb i j hj' z hz)
    rw [eLpNorm_const_smul] at h2
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (weight_memLp d).eLpNorm_ne_top) h2
    rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hB] at h3
    exact h3
  unfold momentNorm
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (h1 i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## The data -/

private structure HalfData (d m : ℕ) (U : Set (Point d)) where
  h : Point d × Point d → Value m
  G : Fin d → LayerField d m
  smoothh : ContDiffOn ℝ ∞ h (U ×ˢ univ)
  periodich : ∀ p ∈ U, Periodic fun y => h (p, y)
  V : Set (Point d × Point d × ℝ)
  openV : IsOpen V
  subV : depthSet U ⊆ V
  smoothG : ∀ i, ContDiffOn ℝ ∞ (G i) V
  periodicG : ∀ i, ∀ p ∈ U, ∀ t ≥ 0, Periodic fun y => G i (p, y, t)
  rapid : ∀ i, LocallyRapid U (G i)

private theorem periodicG_paramD {U : Set (Point d)} (hU : IsOpen U) (q : HalfData d m U) (i : Fin d)
    (v : Point d) : ∀ p ∈ U, ∀ t ≥ 0, Periodic fun y => paramD v (q.G i) (p, y, t) := by
  intro p hp t ht y c
  have pos : ∀ s : ℝ, 0 < s → paramD v (q.G i) (p, y + lattice c, s) = paramD v (q.G i) (p, y, s) := by
    intro s hs
    have he : (fun x => q.G i (x + (0, lattice c, 0))) =ᶠ[𝓝 (p, y, s)] q.G i := by
      have h1 : ∀ᶠ x : Point d × Point d × ℝ in 𝓝 (p, y, s), x.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
      have h2 : ∀ᶠ x : Point d × Point d × ℝ in 𝓝 (p, y, s), 0 < x.2.2 :=
        (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hs)
      filter_upwards [h1, h2] with x h1 h2
      have := q.periodicG i x.1 h1 x.2.2 h2.le x.2.1 c
      simpa [Prod.add_def] using this
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h
    have h' := congrArg (fun L => L (v, (0 : Point d × ℝ))) h
    simpa [paramD, Prod.add_def] using h'
  have cont : ∀ y' : Point d, ContinuousAt (fun s : ℝ => paramD v (q.G i) (p, y', s)) t := by
    intro y'
    have hm : (p, y', t) ∈ q.V := q.subV ⟨hp, ht⟩
    have h := ((contDiffOn_paramD q.openV (q.smoothG i) v).contDiffAt (q.openV.mem_nhds hm)).continuousAt
    exact h.comp (f := fun s : ℝ => (p, y', s))
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
  have l1 : Tendsto (fun s : ℝ => paramD v (q.G i) (p, y + lattice c, s)) (𝓝[>] t)
      (𝓝 (paramD v (q.G i) (p, y + lattice c, t))) := (cont _).tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun s : ℝ => paramD v (q.G i) (p, y, s)) (𝓝[>] t)
      (𝓝 (paramD v (q.G i) (p, y, t))) := (cont _).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (pos s (lt_of_le_of_lt ht hs)).symm

private def HalfData.next {U : Set (Point d)} (hU : IsOpen U) (q : HalfData d m U) (b : Fin d) :
    HalfData d m U where
  h := paramD (basis b) q.h
  G i := paramD (basis b) (q.G i)
  smoothh := contDiffOn_paramD (hU.prod isOpen_univ) q.smoothh _
  periodich := periodic_paramD hU q.periodich _
  V := q.V
  openV := q.openV
  subV := q.subV
  smoothG i := contDiffOn_paramD q.openV (q.smoothG i) _
  periodicG i := periodicG_paramD hU q i _
  rapid i := by
    intro K hKU hK r M
    obtain ⟨B, hB⟩ := q.rapid i K hKU hK (r + 1) M
    refine ⟨‖(basis b : Point d)‖ * B, fun z hz j hj => ?_⟩
    have hzV : z ∈ q.V := q.subV ⟨hKU hz.1, hz.2⟩
    refine (norm_iteratedFDeriv_paramD_le q.openV (q.smoothG i) _ j hzV).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB z hz (j + 1) (Nat.succ_le_succ hj)) (norm_nonneg _)

private theorem slice_h {U : Set (Point d)} (hU : IsOpen U) (q : HalfData d m U) {p : Point d} (hp : p ∈ U) :
    TorusSmooth fun y => q.h (p, y) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, q.periodich p hp⟩
  exact (q.smoothh.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show (p, y) ∈ U ×ˢ univ from ⟨hp, mem_univ _⟩))).comp y (contDiffAt_const.prodMk contDiffAt_id)

private theorem slice_G_smooth {U : Set (Point d)} (q : HalfData d m U) {p : Point d} (hp : p ∈ U)
    (i : Fin d) : SmoothNear (cylinder d) fun z => q.G i (p, z) := by
  refine ⟨(fun z => (p, z)) ⁻¹' q.V, q.openV.preimage (Continuous.prodMk_right p),
    fun z hz => q.subV ⟨hp, hz⟩, ?_⟩
  exact (q.smoothG i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => hz

private theorem slice_G {U : Set (Point d)} (q : HalfData d m U) {p : Point d} (hp : p ∈ U) :
    LiftFluxData fun i z => q.G i (p, z) := by
  intro i
  refine ⟨slice_G_smooth q hp i, q.periodicG i p hp, fun r => ?_⟩
  obtain ⟨B, hB⟩ := q.rapid i {p} (singleton_subset_iff.mpr hp) isCompact_singleton r 2
  refine jet_memLp (slice_G_smooth q hp i) r (B := B) fun z hz => ?_
  have hm : (p, z) ∈ depthSet {p} := ⟨mem_singleton p, hz⟩
  exact (norm_iteratedFDeriv_slice_le q.openV (q.smoothG i) (q.subV ⟨hp, hz⟩) r).trans
    (hB _ hm r le_rfl)

private theorem rapid_taylor {U : Set (Point d)} (hU : IsOpen U) (q : HalfData d m U) (i : Fin d)
    {p : Point d} (hp : p ∈ U) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝 (0 : Point d), p + h ∈ U ∧ ∀ j ≤ N, ∀ z ∈ cylinder d,
      ‖iteratedFDeriv ℝ j (fun z => q.G i (p + h, z)) z - iteratedFDeriv ℝ j (fun z => q.G i (p, z)) z‖ ≤
        B * weight z.2 * ‖h‖ ∧
      ‖iteratedFDeriv ℝ j (fun z => q.G i (p + h, z)) z - iteratedFDeriv ℝ j (fun z => q.G i (p, z)) z -
        iteratedFDeriv ℝ j (fun z => paramD h (q.G i) (p, z)) z‖ ≤ B * weight z.2 * ‖h‖ ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hp
  have hKU : Metric.closedBall p (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨B, hB⟩ := q.rapid i _ hKU (isCompact_closedBall _ _) (N + 2) 2
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Point d) (half_pos hr)] with h hh
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ Metric.closedBall p (r / 2) := by
    intro s hs
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (by simpa using hh)
  refine ⟨hKU (by simpa using hseg 1 (by simp)), fun j hj z hz => ?_⟩
  refine slice_taylor q.openV (q.smoothG i) j (fun s hs => q.subV ⟨hKU (hseg s hs), hz⟩) fun s hs => ?_
  have hm : (p + s • h, z) ∈ depthSet (Metric.closedBall p (r / 2)) := ⟨hseg s hs, hz⟩
  have hw : 0 ≤ weight z.2 := inv_nonneg.mpr (sq_nonneg _)
  have h0 : B * weight z.2 ≤ max 0 B * weight z.2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hw
  exact ⟨(hB _ hm (j + 1) (by omega)).trans h0, (hB _ hm (j + 2) (by omega)).trans h0⟩

/-! ## The estimates -/

private theorem flux_comb {κ : Type} [Fintype κ] (c : κ → ℝ) (G : κ → Fin d → LiftFunction d m)
    (hG : ∀ k, LiftFluxData (G k)) :
    LiftFluxData (fun i z => ∑ k, c k • G k i z) ∧ ∀ i, ∀ x ∈ cylinder d, ∀ j,
      iteratedFDeriv ℝ j (fun z => ∑ k, c k • G k i z) x = ∑ k, c k • iteratedFDeriv ℝ j (G k i) x := by
  have hGat : ∀ i, ∀ x ∈ cylinder d, ∀ j,
      iteratedFDeriv ℝ j (fun z => ∑ k, c k • G k i z) x = ∑ k, c k • iteratedFDeriv ℝ j (G k i) x :=
    fun i x hx j => iteratedFDeriv_comb c (fun k => G k i) x
      (fun k => contDiffAt_of_smoothNear (hG k i).1 hx) j
  refine ⟨fun i => ⟨?_, fun t ht y l => ?_, fun j => ?_⟩, hGat⟩
  · choose O hO hOs hOd using fun k => (hG k i).1
    refine ⟨⋂ k, O k, isOpen_iInter_of_finite hO, subset_iInter hOs, ?_⟩
    exact ContDiffOn.sum fun k _ => ((hOd k).mono (iInter_subset _ k)).const_smul (c k)
  · have h : ∀ k, G k i (y + lattice l, t) = G k i (y, t) := fun k => (hG k i).2.1 t ht y l
    change (∑ k, c k • G k i (y + lattice l, t)) = ∑ k, c k • G k i (y, t)
    simp only [h]
  · have h1 : ∀ k, MemLp (fun x => c k • iteratedFDeriv ℝ j (G k i) x) 2 (cylinderMeasure d) :=
      fun k => MemLp.const_smul (μ := cylinderMeasure d) (p := 2) (f := iteratedFDeriv ℝ j (G k i))
        ((hG k i).2.2 j) (c k)
    have hm := memLp_finsetSum (μ := cylinderMeasure d) (p := 2)
      (f := fun k x => c k • iteratedFDeriv ℝ j (G k i) x) Finset.univ fun k _ => h1 k
    have he : iteratedFDeriv ℝ j (fun z => ∑ k, c k • G k i z) =ᵐ[cylinderMeasure d]
        fun x => ∑ k, c k • iteratedFDeriv ℝ j (G k i) x :=
      (ae_cylinder d).mono fun x hx => hGat i x hx j
    exact (memLp_congr_ae he).mpr hm

private theorem comb_estimate {A : Coeff d m} (hA : SmoothCoefficients A) {ν : Point d}
    (n N : ℕ) (C c0 M : ℝ) (hC : 0 < C) (hM0 : 0 ≤ M)
    (hsest : ∀ (h : Field d m) (G : Fin d → LiftFunction d m) (V : LiftFunction d m) (B : ℝ),
      TorusSmooth h → LiftFluxData G → HalfSolution A ν h G V → CellJetBound N B h →
      ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ n V z‖ ≤ C * (1 + z.2) * (B + momentNorm 0 N G))
    (hmom : ∀ (F : Fin d → LiftFunction d m) (B : ℝ), 0 ≤ B → (∀ i, SmoothNear (cylinder d) (F i)) →
      (∀ i, ∀ j ≤ N, ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ j (F i) z‖ ≤ B * weight z.2) →
      momentNorm 0 N F ≤ c0 * B)
    {κ : Type} [Fintype κ] (c : κ → ℝ) (h : κ → Field d m) (hh : ∀ k, TorusSmooth (h k))
    (G : κ → Fin d → LiftFunction d m) (hG : ∀ k, LiftFluxData (G k)) (V : κ → LiftFunction d m)
    (hV : ∀ k, HalfSolution A ν (h k) (G k) (V k)) (B : ℝ) (hB : 0 ≤ B)
    (hhB : ∀ j ≤ N, ∀ y, ‖∑ k, c k • iteratedFDeriv ℝ j (h k) y‖ ≤ M * B)
    (hGB : ∀ i, ∀ j ≤ N, ∀ z ∈ cylinder d,
      ‖∑ k, c k • iteratedFDeriv ℝ j (G k i) z‖ ≤ M * B * weight z.2)
    (z : Point d × ℝ) (hz : z ∈ cylinder d) :
    ‖∑ k, c k • iteratedFDeriv ℝ n (V k) z‖ ≤ C * (M + c0 * M) * (1 + z.2) * B := by
  have hcomb := halfSolution_comb hA c h G V (fun k i => (hG k i).1) hV
  have hH : TorusSmooth fun y => ∑ k, c k • h k y :=
    ⟨ContDiff.sum fun k _ => (hh k).1.const_smul (c k),
      fun y l => by
        have e : ∀ k, h k (y + lattice l) = h k y := fun k => (hh k).2 y l
        change (∑ k, c k • h k (y + lattice l)) = ∑ k, c k • h k y
        simp only [e]⟩
  obtain ⟨hflux, hGat⟩ := flux_comb c G hG
  have hjet : CellJetBound N (M * B) fun y => ∑ k, c k • h k y := by
    refine cellJet_of_iteratedFDeriv hH.1 fun j hj y => ?_
    rw [iteratedFDeriv_comb c h y (fun k => (hh k).1.contDiffAt) j]
    exact hhB j hj y
  have hm : momentNorm 0 N (fun i z => ∑ k, c k • G k i z) ≤ c0 * (M * B) :=
    hmom (fun i z => ∑ k, c k • G k i z) (M * B) (mul_nonneg hM0 hB) (fun i => (hflux i).1)
      fun i j hj x hx => by
        rw [hGat i x hx j]
        exact hGB i j hj x hx
  have h1 := hsest (fun y => ∑ k, c k • h k y) (fun i z => ∑ k, c k • G k i z)
    (fun z => ∑ k, c k • V k z) (M * B) hH hflux hcomb hjet z hz
  rw [iteratedFDeriv_comb c V z (fun k => contDiffAt_of_smoothNear (hV k).smooth hz) n] at h1
  have hz2 : 0 ≤ z.2 := hz
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hm _)
    (mul_nonneg hC.le (by linarith))).trans_eq ?_)
  ring

private theorem data_estimate (h₁ : Expansion.HalfSolve.Stmt) (h₂ : Expansion.HalfUnique.Stmt) {ell : ℝ}
    {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A) {ν : Point d} (hν : ‖ν‖ = 1)
    {U : Set (Point d)} (hU : IsOpen U) (W : HalfData d m U → Point d × Point d × ℝ → Value m)
    (hW : ∀ q : HalfData d m U, ∀ p ∈ U,
      HalfSolution A ν (fun y => q.h (p, y)) (fun i z => q.G i (p, z)) (fun z => W q (p, z))) :
    ∀ (q : HalfData d m U) (n : ℕ), ∀ p ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : Point d),
      p + h ∈ U ∧ ∀ z ∈ cylinder d,
      ‖iteratedFDeriv ℝ n (fun z => W q (p + h, z)) z - iteratedFDeriv ℝ n (fun z => W q (p, z)) z‖ ≤
        C * (1 + z.2) * ‖h‖ ∧
      ‖iteratedFDeriv ℝ n (fun z => W q (p + h, z)) z - iteratedFDeriv ℝ n (fun z => W q (p, z)) z -
        ∑ b, h b • iteratedFDeriv ℝ n (fun z => W (q.next hU b) (p, z)) z‖ ≤ C * (1 + z.2) * ‖h‖ ^ 2 := by
  intro q n p hp
  obtain ⟨N, C, hC, hsest⟩ := solution_estimate A hd hE hA ν hν h₁ h₂ n
  obtain ⟨c0, hc0, hmom⟩ := momentNorm_le d m N
  choose Mh hMh0 hMh using fun (j : Fin (N + 1)) =>
    periodic_taylor hU q.smoothh q.periodich hp j.val
  choose Bg hBg0 hBg using fun i => rapid_taylor hU q i hp N
  let M := (∑ j, Mh j) + ∑ i, Bg i
  have hMhle : ∀ j, Mh j ≤ M := fun j =>
    (Finset.single_le_sum (fun j _ => hMh0 j) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hBg0 i))
  have hBgle : ∀ i, Bg i ≤ M := fun i =>
    (Finset.single_le_sum (fun i _ => hBg0 i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hMh0 j))
  have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun j _ => hMh0 j)
    (Finset.sum_nonneg fun i _ => hBg0 i)
  refine ⟨C * (M + c0 * M), by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hMh, eventually_all.mpr hBg,
    (show Tendsto (fun h : Point d => p + h) (𝓝 0) (𝓝 p) by
      have h := (continuous_const_add p).tendsto (0 : Point d)
      rwa [add_zero] at h).eventually (hU.mem_nhds hp)] with h h1 h2 (hph : p + h ∈ U)
  refine ⟨hph, fun z hz => ?_⟩
  have key : ∀ {κ : Type} [Fintype κ] (c : κ → ℝ) (r : κ → HalfData d m U) (p' : κ → Point d),
      (∀ k, p' k ∈ U) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ y, ‖∑ k, c k • iteratedFDeriv ℝ j (fun y => (r k).h (p' k, y)) y‖ ≤ M * B) →
      (∀ i, ∀ j ≤ N, ∀ z ∈ cylinder d,
        ‖∑ k, c k • iteratedFDeriv ℝ j (fun z => (r k).G i (p' k, z)) z‖ ≤ M * B * weight z.2) →
      ‖∑ k, c k • iteratedFDeriv ℝ n (fun z => W (r k) (p' k, z)) z‖ ≤
        C * (M + c0 * M) * (1 + z.2) * B := by
    intro κ _ c r p' hp' B hB hhB hGB
    exact comb_estimate hA n N C c0 M hC hM0 hsest hmom c (fun k y => (r k).h (p' k, y))
      (fun k => slice_h hU (r k) (hp' k)) (fun k i z => (r k).G i (p' k, z))
      (fun k => slice_G (r k) (hp' k)) (fun k z => W (r k) (p' k, z)) (fun k => hW (r k) (p' k) (hp' k))
      B hB hhB hGB z hz
  constructor
  · have := key (κ := Fin 2) ![1, -1] (fun _ => q) ![p + h, p]
      (fun k => by fin_cases k; exacts [hph, hp]) ‖h‖ (norm_nonneg _)
      (fun j hj y => by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
          ← sub_eq_add_neg]
        exact ((h1 ⟨j, by omega⟩).2 y).1.trans
          (mul_le_mul_of_nonneg_right (hMhle _) (norm_nonneg _)))
      (fun i j hj x hx => by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
          ← sub_eq_add_neg]
        have hw : 0 ≤ weight x.2 := inv_nonneg.mpr (sq_nonneg _)
        refine ((h2 i).2 j hj x hx).1.trans ?_
        calc Bg i * weight x.2 * ‖h‖ ≤ M * weight x.2 * ‖h‖ := by
              gcongr
              exact hBgle i
          _ = M * ‖h‖ * weight x.2 := by ring)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      ← sub_eq_add_neg] using this
  · let c : Option (Option (Fin d)) → ℝ := fun k => k.elim 1 fun k => k.elim (-1) fun b => -h b
    let r : Option (Option (Fin d)) → HalfData d m U :=
      fun k => k.elim q fun k => k.elim q fun b => q.next hU b
    let p' : Option (Option (Fin d)) → Point d := fun k => k.elim (p + h) fun _ => p
    have hp' : ∀ k, p' k ∈ U := by
      rintro (_ | _ | b)
      exacts [hph, hp, hp]
    have split : ∀ {Y : Type} [AddCommGroup Y] [Module ℝ Y] (X : Option (Option (Fin d)) → Y),
        ∑ k, c k • X k = X none - X (some none) - ∑ b, h b • X (some (some b)) := by
      intro Y _ _ X
      simp only [Fintype.sum_option, c, Option.elim, one_smul, neg_smul, Finset.sum_neg_distrib]
      abel
    have := key c r p' hp' (‖h‖ ^ 2) (sq_nonneg _)
      (fun j hj y => by
        rw [split]
        change ‖iteratedFDeriv ℝ j (fun y => q.h (p + h, y)) y -
          iteratedFDeriv ℝ j (fun y => q.h (p, y)) y -
          ∑ b, h b • iteratedFDeriv ℝ j (fun y => paramD (basis b) q.h (p, y)) y‖ ≤ _
        have e : (fun y => paramD h q.h (p, y)) = fun y => ∑ b, h b • paramD (basis b) q.h (p, y) :=
          funext fun y => paramD_eq_sum h q.h (p, y)
        have e' := iteratedFDeriv_comb (fun b => h b) (fun b y => paramD (basis b) q.h (p, y)) y
          (fun b => (slice_h hU (q.next hU b) hp).1.contDiffAt) j
        rw [← e', ← e]
        exact ((h1 ⟨j, by omega⟩).2 y).2.trans
          (mul_le_mul_of_nonneg_right (hMhle _) (sq_nonneg _)))
      (fun i j hj x hx => by
        rw [split]
        change ‖iteratedFDeriv ℝ j (fun z => q.G i (p + h, z)) x -
          iteratedFDeriv ℝ j (fun z => q.G i (p, z)) x -
          ∑ b, h b • iteratedFDeriv ℝ j (fun z => paramD (basis b) (q.G i) (p, z)) x‖ ≤ _
        have e : (fun z => paramD h (q.G i) (p, z)) =
            fun z => ∑ b, h b • paramD (basis b) (q.G i) (p, z) :=
          funext fun z => paramD_eq_sum h (q.G i) (p, z)
        have e' := iteratedFDeriv_comb (fun b => h b) (fun b z => paramD (basis b) (q.G i) (p, z)) x
          (fun b => contDiffAt_of_smoothNear (slice_G_smooth (q.next hU b) hp i) hx) j
        rw [← e', ← e]
        have hw : 0 ≤ weight x.2 := inv_nonneg.mpr (sq_nonneg _)
        refine ((h2 i).2 j hj x hx).2.trans ?_
        calc Bg i * weight x.2 * ‖h‖ ^ 2 ≤ M * weight x.2 * ‖h‖ ^ 2 := by
              gcongr
              exact hBgle i
          _ = M * ‖h‖ ^ 2 * weight x.2 := by ring)
    rw [split] at this
    exact this

/-! ## The theorem -/

public theorem halfParameter_of_inputs (h₁ : Expansion.HalfSolve.Stmt) (h₂ : Expansion.HalfUnique.Stmt) :
    Expansion.HalfParameter.Stmt := by
  intro d m ell A hd hE hA ν hν U hU h G hh hhp hG
  classical
  have hV : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have hh' : ContDiffOn ℝ ∞ h (U ×ˢ univ) := by
    obtain ⟨O, _, hsub, hs⟩ := hh
    exact hs.mono hsub
  choose O hO hOs hOd using fun i => (hG i).1
  let q₀ : HalfData d m U :=
    { h := h
      G := G
      smoothh := hh'
      periodich := hhp
      V := ⋂ i, O i
      openV := isOpen_iInter_of_finite hO
      subV := subset_iInter hOs
      smoothG := fun i => (hOd i).mono (iInter_subset _ i)
      periodicG := fun i => (hG i).2.1
      rapid := fun i => (hG i).2.2 }
  have hsol : ∀ q : HalfData d m U, ∀ p ∈ U, ∃ W : LiftFunction d m,
      HalfSolution A ν (fun y => q.h (p, y)) (fun i z => q.G i (p, z)) W := by
    intro q p hp
    obtain ⟨k, hk⟩ := h₁ (d := d) (m := m) ell hd hE.1 0
    obtain ⟨M₀, hM₀, hM⟩ := coefficient_bound A hA k
    obtain ⟨C, _, hs⟩ := hk M₀ hM₀
    obtain ⟨W, hW, _⟩ := hs A hE hA hM ν hν _ _ (slice_h hU q hp) (slice_G q hp)
    exact ⟨W, hW⟩
  let W : HalfData d m U → Point d × Point d × ℝ → Value m := fun q x =>
    if hp : x.1 ∈ U then (hsol q x.1 hp).choose x.2 else 0
  have hW : ∀ q : HalfData d m U, ∀ p ∈ U,
      HalfSolution A ν (fun y => q.h (p, y)) (fun i z => q.G i (p, z)) (fun z => W q (p, z)) := by
    intro q p hp
    have he : (fun z => W q (p, z)) = (hsol q p hp).choose := by
      funext z
      exact dite_eq_left hp
    rw [he]
    exact (hsol q p hp).choose_spec
  have est := data_estimate h₁ h₂ hd hE hA hν hU W hW
  have hsmooth : ∀ q : HalfData d m U, ContDiffOn ℝ ∞ (W q) (U ×ˢ cylinder d) := by
    refine contDiffOn_of_estimates (E := Point d × ℝ) hU (uniqueDiffOn_cylinder d) W
      (fun q b => q.next hU b) (fun q p hp => ?_) fun q n p hp z₀ hz₀ => ?_
    · exact fun z hz => (contDiffAt_of_smoothNear (hW q p hp).smooth hz).contDiffWithinAt
    obtain ⟨C, hC, hev⟩ := est q n p hp
    refine ⟨C * (z₀.2 + 2), ?_⟩
    have hz : ∀ᶠ z in 𝓝[cylinder d] z₀, z ∈ cylinder d ∧ z.2 < z₀.2 + 1 := by
      refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
      exact continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one z₀.2))
    filter_upwards [hev.prod_inl _, hz.prod_inr _] with x hx hxz
    obtain ⟨hph, hb⟩ := hx
    obtain ⟨hzc, hzlt⟩ := hxz
    have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have conv : ∀ (r : HalfData d m U), ∀ p' ∈ U,
        iteratedFDerivWithin ℝ n (fun y => W r (p', y)) (cylinder d) x.2 =
          iteratedFDeriv ℝ n (fun y => W r (p', y)) x.2 := fun r p' hp' =>
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cylinder d)
        ((contDiffAt_of_smoothNear (hW r p' hp').smooth hzc).of_le hn) hzc
    rw [conv q _ hph, conv q p hp]
    simp only [conv _ p hp]
    have hz2 : 0 ≤ x.2.2 := hzc
    have hle : C * (1 + x.2.2) ≤ C * (z₀.2 + 2) := mul_le_mul_of_nonneg_left (by linarith) hC
    exact ⟨(hb _ hzc).1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      (hb _ hzc).2.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
  have hsmooth' : ContDiffOn ℝ ∞ (W q₀) (depthSet U) := hsmooth q₀
  obtain ⟨V, hVs, hVp, hVe⟩ := periodic_extension hU (W q₀) hsmooth'
    (fun p hp t ht => (hW q₀ p hp).periodic t ht)
  have hV' : IsOpen (U ×ˢ (univ : Set (Point d × ℝ))) := hU.prod isOpen_univ
  refine ⟨V, ⟨U ×ˢ univ, hV', fun x hx => ⟨hx.1, mem_univ _⟩, hVs⟩, hVp, fun p hp => ?_⟩
  have slice : ∀ f : Point d × Point d × ℝ → Value m, ContDiffOn ℝ ∞ f (U ×ˢ univ) →
      SmoothNear (cylinder d) fun z => f (p, z) := fun f hf =>
    ⟨univ, isOpen_univ, subset_univ _,
      hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hp, mem_univ _⟩⟩
  have heq : EqOn (fun z => V (p, z)) (fun z => W q₀ (p, z)) (cylinder d) :=
    fun z hz => hVe (show (p, z) ∈ depthSet U from ⟨hp, hz⟩)
  refine ⟨halfSolution_congr (hW q₀ p hp) (slice V hVs) heq, fun v => ?_⟩
  have hder : ∀ z ∈ cylinder d, fderiv ℝ V (p, z) (v, 0) = ∑ b, v b • W (q₀.next hU b) (p, z) := by
    intro z hz
    obtain ⟨C, _, hev⟩ := est q₀ 0 p hp
    have d1 : HasFDerivAt (fun x => W q₀ (x, z))
        (∑ b, (EuclideanSpace.proj b : Point d →L[ℝ] ℝ).smulRight (W (q₀.next hU b) (p, z))) p := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine (Asymptotics.IsBigO.of_bound (C * (1 + z.2)) (hev.mono fun h hh => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_norm_pow_id one_lt_two)
      have := (hh.2 z hz).2
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_smul, ← map_sum, ← map_sub,
        LinearIsometryEquiv.norm_map] at this
      simpa [_root_.sum_apply] using this
    have d2 : HasFDerivAt (fun x => W q₀ (x, z))
        ((fderiv ℝ V (p, z)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d × ℝ))) p := by
      have hdiff : DifferentiableAt ℝ V (p, z) :=
        (hVs.contDiffAt (hV'.mem_nhds (show (p, z) ∈ U ×ˢ (univ : Set (Point d × ℝ)) from ⟨hp, mem_univ z⟩))).differentiableAt
          (by simp)
      refine (hdiff.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p z)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hp] with x hx
      exact (hVe (show (x, z) ∈ depthSet U from ⟨hx, hz⟩)).symm
    have := congrArg (fun L => L v) (d2.unique d1)
    simpa [_root_.sum_apply] using this
  have hcomb := halfSolution_comb hA (fun b => v b) (fun b y => (q₀.next hU b).h (p, y))
    (fun b i z => (q₀.next hU b).G i (p, z)) (fun b z => W (q₀.next hU b) (p, z))
    (fun b i => slice_G_smooth (q₀.next hU b) hp i) (fun b => hW (q₀.next hU b) p hp)
  have e1 : (fun y => fderiv ℝ h (p, y) (v, 0)) = fun y => ∑ b, v b • (q₀.next hU b).h (p, y) := by
    funext y
    exact paramD_eq_sum v h (p, y)
  have e2 : (fun (i : Fin d) z => fderiv ℝ (G i) (p, z) (v, 0)) =
      fun i z => ∑ b, v b • (q₀.next hU b).G i (p, z) := by
    funext i z
    exact paramD_eq_sum v (G i) (p, z)
  rw [e1, e2]
  exact halfSolution_congr hcomb (slice (paramD v V) (contDiffOn_paramD hV' hVs v)) hder

end BoundaryLayers.Parameters

namespace BoundaryLayers

public theorem Expansion.HalfParameter.of_inputs (h₁ : Expansion.HalfSolve.Stmt)
    (h₂ : Expansion.HalfUnique.Stmt) : Expansion.HalfParameter.Stmt :=
  Parameters.halfParameter_of_inputs h₁ h₂

public theorem Expansion.HalfParameter.proof : Expansion.HalfParameter.Stmt :=
  Expansion.HalfParameter.of_inputs Expansion.HalfSolve.proof Expansion.HalfUnique.proof

end BoundaryLayers
