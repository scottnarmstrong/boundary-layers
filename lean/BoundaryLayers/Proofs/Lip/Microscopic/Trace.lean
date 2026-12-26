/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.SurfaceGreen
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The microscopic trace estimates of PROOF §3.3, used in the
Neumann boundary comparison of SZ16 L2081–2113. -/

open MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
namespace Microscopic

variable {d m : ℕ}

private theorem two : exponent 2 = 2 := by norm_num [exponent]

private theorem restrict_le (U : Set (Point d)) {V : Set (Point d)} (h : U ⊆ V) :
    volume.restrict U ≤ volume.restrict V :=
  Measure.restrict_mono h le_rfl

private theorem norm_mono {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure (Point d)} {f : Point d → E} (hf : MemLp f 2 ν) (h : μ ≤ ν) :
    normLp 2 μ f ≤ normLp 2 ν f := by
  simp only [normLp, two, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f h)

private theorem on_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set (Point d)} {f : Point d → E} (hf : SmoothNear T f) (h : S ⊆ T) :
    SmoothNear S f := by
  obtain ⟨O, hO, hT, hf⟩ := hf
  exact ⟨O, hO, h.trans hT, hf⟩

public theorem referenceClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun _ _ => by simp⟩

public theorem referenceOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨f, hf, h, _⟩ := Ω.definingFunction
  rw [h]
  exact isOpen_lt hf.continuous continuous_const

/-- A fixed interior ball allows an intermediate center at distance `3*r/2`
from every boundary center, uniformly in the choice of boundary point. -/
private theorem annulus_center (Ω : Domain d) :
    ∃ δ > 0, ∀ q ∈ boundary Ω, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ z ∈ closure Ω.interior, dist q z = 3 * r / 2 := by
  obtain ⟨w, hw⟩ := Ω.nonempty
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp (referenceOpen Ω) w hw
  refine ⟨a / 2, by positivity, ?_⟩
  intro q hq r hr hra
  have hd : a ≤ dist q w := by
    by_contra! h
    exact hq.2 ((referenceOpen Ω).interior_eq.symm ▸ hball h)
  let t := (3 * r / 2) / dist q w
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have hp : 0 < dist q w := ha.trans_le hd
    exact ⟨by dsimp [t]; positivity, (div_le_one hp).2 (by linarith)⟩
  refine ⟨q + t • (w - q), Ω.convex.closure.add_smul_sub_mem
    (frontier_subset_closure hq) (subset_closure hw) ht, ?_⟩
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm w q]
  exact div_mul_cancel₀ _ ((ha.trans_le hd).ne')

private def mass (U : Set (Point d)) : ℝ := Real.sqrt (volume U).toReal

private theorem norm_const {E : Type*} [NormedAddCommGroup E]
    (U : Set (Point d)) (c : E) :
    normLp 2 (volume.restrict U) (fun _ => c) = ‖c‖ * mass U := by
  rw [normLp, two, lpNorm_const' (by norm_num) (by simp)]
  simp [mass, Measure.real, Real.sqrt_eq_rpow]

private theorem mass_of_power {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b ^ d) = Real.sqrt a * b ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow (b ^ d), ← Real.rpow_natCast, ← Real.rpow_mul hb]
  congr 2
  ring

private theorem mass_cap (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ c > 0, ∃ C > 0, ∀ p ∈ closure Ω.interior, ∀ a : ℝ, 0 < a → a ≤ 2 →
      c * a ^ ((d : ℝ) / 2) ≤ mass (lipCap Ω.interior p a) ∧
      mass (lipCap Ω.interior p a) ≤ C * a ^ ((d : ℝ) / 2) := by
  obtain ⟨c, hc, C, hC, hv⟩ := DomainCapVolume.proof Ω hd
  refine ⟨Real.sqrt c, Real.sqrt_pos.2 hc, Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro p hp a ha ha₂
  obtain ⟨hl, hu⟩ := hv Ω.interior Ω.normal (referenceClass Ω) p hp a ha (Or.inl ha₂)
  have hfin := ne_top_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)
  rw [← mass_of_power hc.le ha.le, ← mass_of_power hC.le ha.le]
  unfold mass lipCap
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg ha.le _))] using
      ENNReal.toReal_mono hfin hl
  · simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (pow_nonneg ha.le _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

private theorem norm_le_on {U : Set (Point d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {v : Field d m} (hv : MemLp v 2 (volume.restrict U))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ U, ‖v x‖ ≤ b) :
    normLp 2 (volume.restrict U) v ≤ b * mass U := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  rw [← (Real.norm_of_nonneg hb), ← norm_const U b]
  simp only [normLp, two, ← toReal_eLpNorm]
  refine ENNReal.toReal_mono (memLp_const b (p := 2)).eLpNorm_ne_top
    (eLpNorm_mono_ae hv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem hU] with x hx using (h x hx).trans_eq (Real.norm_of_nonneg hb).symm

private theorem norm_from_subcap {U V : Set (Point d)} (hVU : V ⊆ U)
    (hV : MeasurableSet V) (hbU : Bornology.IsBounded U)
    {u : Field d m} (hu : MemLp u 2 (volume.restrict U)) (c : Value m)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hratio : mass U ≤ D * mass V)
    (href : ∀ x ∈ V, ‖u x‖ ≤ M) :
    normLp 2 (volume.restrict U) u ≤
      (1 + D) * normLp 2 (volume.restrict U) (fun x => u x - c) + D * M * mass V := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  let μ := volume.restrict U
  let ν := volume.restrict V
  let k : Field d m := fun _ => c
  have hk : MemLp k 2 μ := memLp_const c
  have hνμ : ν ≤ μ := restrict_le V hVU
  have hc : normLp 2 ν k ≤ M * mass V + normLp 2 μ (u - k) := by
    have ht := lpNorm_le_lpNorm_add_lpNorm_sub (f := k) (hu.mono_measure hνμ) (by norm_num)
    simp only [← two] at ht
    change normLp 2 ν k ≤ normLp 2 ν u + normLp 2 ν (u - k) at ht
    exact ht.trans (add_le_add (norm_le_on hV (hbU.subset hVU) (hu.mono_measure hνμ) hM href)
      (norm_mono (hu.sub hk) hνμ))
  calc
    _ ≤ normLp 2 μ (u - k) + normLp 2 μ k := by
      have ht := lpNorm_le_lpNorm_add_lpNorm_sub' (f := u) hk (by norm_num)
      simpa only [normLp, two, add_comm] using ht
    _ ≤ normLp 2 μ (u - k) + D * normLp 2 ν k := by
      rw [show normLp 2 μ k = ‖c‖ * mass U from norm_const U c,
        show normLp 2 ν k = ‖c‖ * mass V from norm_const V c]
      nlinarith [mul_le_mul_of_nonneg_left hratio (norm_nonneg c)]
    _ ≤ normLp 2 μ (u - k) + D * (M * mass V + normLp 2 μ (u - k)) := by gcongr
    _ = _ := by change _ = (1 + D) * normLp 2 μ (u - k) + D * M * mass V; ring

private theorem annular_normalization (Ω : Domain d) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (u : Field d m) (B : ℝ), 0 ≤ B →
        SmoothNear (closure Ω.interior) u →
        MemLp u 2 (bulk Ω) →
        LpBound 2 (bulk Ω) (gradVec u) (ε * B) →
        (∀ y ∈ Ω.interior, R * ε ≤ dist q y → dist q y ≤ 2 * R * ε →
          ‖u y‖ ≤ ε ^ (2 - (d : ℝ) / 2) * B) →
        normLp 2 (volume.restrict (lipCap Ω.interior q (2 * R * ε))) u ≤ C * ε ^ 2 * B := by
  obtain ⟨δ, hδ, hcenter⟩ := annulus_center Ω
  obtain ⟨c, hc, M, hM, hvol⟩ := mass_cap Ω hd
  obtain ⟨P, hP, hpoincare⟩ := ConvexMeanPoincare.proof hd
  let a := c * (R / 4) ^ ((d : ℝ) / 2)
  let b := M * (2 * R) ^ ((d : ℝ) / 2)
  let D := b / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : 0 < D := div_pos hb ha
  refine ⟨min (δ / R) (1 / R), lt_min (by positivity) (by positivity),
    (1 + D) * P * (4 * R) + D * b, by positivity, ?_⟩
  intro q hq ε hε hε₀ u B hB hu huLp hg href
  let r := R * ε
  have hr : 0 < r := mul_pos hR hε
  have hrδ : r ≤ δ := by
    simpa only [r, mul_comm R ε] using (le_div_iff₀ hR).mp (hε₀.trans (min_le_left ..))
  have hr₁ : r ≤ 1 := by
    simpa only [r, mul_comm R ε] using (le_div_iff₀ hR).mp (hε₀.trans (min_le_right ..))
  obtain ⟨z, hz, hqz⟩ := hcenter q hq r hr hrδ
  let U := lipCap Ω.interior q (2 * r)
  let V := lipCap Ω.interior z (r / 4)
  have hV (x : Point d) (hx : x ∈ V) : x ∈ Ω.interior ∧ r ≤ dist q x ∧ dist q x < 2 * r := by
    have hxz : dist x z < r / 4 := hx.2
    refine ⟨hx.1, ?_, ?_⟩
    · linarith [dist_triangle q x z]
    · linarith [dist_triangle q z x, dist_comm z x]
  have hVU : V ⊆ U := fun x hx => ⟨(hV x hx).1, by
    rw [mem_ball, dist_comm]; exact (hV x hx).2.2⟩
  have hUΩ : U ⊆ Ω.interior := inter_subset_left
  have hUb : Bornology.IsBounded U := Ω.bounded.subset hUΩ
  have hVm : MeasurableSet V := ((referenceOpen Ω).inter isOpen_ball).measurableSet
  have hUo : IsOpen U := (referenceOpen Ω).inter isOpen_ball
  have hUn : U.Nonempty := by
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp
      (frontier_subset_closure hq) (2 * r) (by positivity)
    exact ⟨x, hx, by rwa [mem_ball, dist_comm]⟩
  have hlow : a * ε ^ ((d : ℝ) / 2) ≤ mass V := by
    have h := (hvol z hz (r / 4) (by positivity) (by linarith)).1
    rw [show r / 4 = (R / 4) * ε by dsimp [r]; ring, Real.mul_rpow (by positivity) hε.le] at h
    simpa only [a, mul_assoc, V, show R / 4 * ε = r / 4 by dsimp [r]; ring] using h
  have hhigh : mass U ≤ b * ε ^ ((d : ℝ) / 2) := by
    have h := (hvol q (frontier_subset_closure hq) (2 * r) (by positivity) (by linarith)).2
    rw [show 2 * r = (2 * R) * ε by dsimp [r]; ring, Real.mul_rpow (by positivity) hε.le] at h
    simpa only [b, mul_assoc] using h
  have hratio : mass U ≤ D * mass V := by
    refine hhigh.trans ?_
    rw [show b * ε ^ ((d : ℝ) / 2) = D * (a * ε ^ ((d : ℝ) / 2)) by
      dsimp [D]; field_simp]
    exact mul_le_mul_of_nonneg_left hlow hD.le
  have hdiam (x : Point d) (hx : x ∈ U) (y : Point d) (hy : y ∈ U) : dist x y ≤ 4 * r := by
    have hxq : dist x q < 2 * r := hx.2
    have hyq : dist y q < 2 * r := hy.2
    linarith [dist_triangle x q y, dist_comm q y]
  have hp := (hpoincare U (4 * r) hUo hUn (Ω.convex.inter (convex_ball q _))
    (by positivity) hdiam u (on_subset hu (closure_mono hUΩ))).2.2.2
  have hg₂ : MemLp (gradVec u) 2 (bulk Ω) := by simpa only [two] using hg.1
  have hgU := (norm_mono hg₂ (restrict_le U hUΩ)).trans hg.2
  have huU := norm_from_subcap hVU hVm hUb (huLp.mono_measure (restrict_le U hUΩ))
    (volumeMean U u) hD.le (show 0 ≤ ε ^ (2 - (d : ℝ) / 2) * B by positivity) hratio
    (fun x hx => href x (hV x hx).1 (hV x hx).2.1 (by simpa only [r, mul_assoc] using (hV x hx).2.2.le))
  have hpow : ε ^ (2 - (d : ℝ) / 2) * ε ^ ((d : ℝ) / 2) = ε ^ (2 : ℕ) := by
    rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_two]
  rw [show 2 * R * ε = 2 * r by dsimp [r]; ring]
  change normLp 2 (volume.restrict U) u ≤ _
  calc
    _ ≤ (1 + D) * (P * (4 * r) * (ε * B)) +
        D * (ε ^ (2 - (d : ℝ) / 2) * B) * (b * ε ^ ((d : ℝ) / 2)) := by
      refine huU.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (hp.trans
          (mul_le_mul_of_nonneg_left hgU (by positivity))) (by positivity)
      · exact mul_le_mul_of_nonneg_left (
          (show mass V ≤ mass U from Real.sqrt_le_sqrt
            (ENNReal.toReal_mono hUb.measure_lt_top.ne (measure_mono hVU))).trans hhigh)
          (by positivity)
    _ = _ := by
      have he : D * (ε ^ (2 - (d : ℝ) / 2) * B) * (b * ε ^ ((d : ℝ) / 2)) =
          D * b * B * (ε ^ (2 - (d : ℝ) / 2) * ε ^ ((d : ℝ) / 2)) := by ring
      rw [he, hpow]
      dsimp [r]
      ring

public def pack (d m : ℕ) : (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun L := vec fun i => L (basis i.1) i.2
  map_add' _ _ := WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.2).comp
      (continuous_id.clm_apply continuous_const))

public theorem smooth_gradient {S : Set (Point d)} {u : Field d m} (hu : SmoothNear S u) :
    SmoothNear S (gradVec u) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact ⟨U, hU, hSU, (pack d m).contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hU (m := ∞) (by simp))⟩

public theorem derivative_gradient {u : Field d m} {x : Point d} (hu : ContDiffAt ℝ ∞ u x) :
    ‖fderiv ℝ (gradVec u) x‖ ≤ ‖pack d m‖ * ‖hessian u x‖ := by
  change ‖fderiv ℝ ((pack d m) ∘ fderiv ℝ u) x‖ ≤ _
  rw [((pack d m).hasFDerivAt.comp x
    ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv]
  simpa only [hessian, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using
    ContinuousLinearMap.opNorm_comp_le (pack d m) (fderiv ℝ (fderiv ℝ u) x)

public theorem derivative_le_gradient (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ ‖gradVec u x‖ := by
  classical
  let A := fderiv ℝ u x
  refine A.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hv : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (A v), EuclideanSpace.real_norm_sq_eq v,
    EuclideanSpace.real_norm_sq_eq (gradVec u x), Fintype.sum_prod_type_right, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hcoord : A v j = ∑ i, v i * A (basis i) j := by
    nth_rw 1 [← hv]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hcoord, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

public theorem norm_compare {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure (Point d)} {f : Point d → E} {g : Point d → F}
    {K : ℝ} (hK : 0 ≤ K) (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ K * ‖g x‖) :
    normLp 2 μ f ≤ K * normLp 2 μ g := by
  simp only [normLp, two]
  calc
    _ ≤ lpNorm (K • g) 2 μ := by
      simp only [← toReal_eLpNorm]
      refine ENNReal.toReal_mono (hg.const_smul K).eLpNorm_ne_top (eLpNorm_mono_ae hf ?_)
      simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK] using h
    _ = _ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hK]

private theorem scaled_trace_bound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {σ : Measure X} {f : X → E} {a b T R ε B U D : ℝ} (k : ℕ)
    (hT : 0 ≤ T) (hR : 0 < R) (hε : 0 < ε) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hD : 0 ≤ D) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : a ≤ U * ε ^ (k + 1) * B) (hb : b ≤ D * ε ^ k * B) (hf : MemLp f 2 σ)
    (ht : normLp 2 σ f ^ 2 ≤ T * (a * b + (2 * R * ε)⁻¹ * a ^ 2)) :
    LpBound 2 σ f (Real.sqrt (T * (U * D + (2 * R)⁻¹ * U ^ 2)) * ε ^ k * Real.sqrt ε * B) := by
  refine ⟨by simpa only [two] using hf, ?_⟩
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  calc
    _ ≤ T * (a * b + (2 * R * ε)⁻¹ * a ^ 2) := ht
    _ ≤ T * (U * ε ^ (k + 1) * B * (D * ε ^ k * B) +
        (2 * R * ε)⁻¹ * (U * ε ^ (k + 1) * B) ^ 2) := by gcongr
    _ = _ := by
      have hC : 0 ≤ T * (U * D + (2 * R)⁻¹ * U ^ 2) := by positivity
      simp only [mul_pow, Real.sq_sqrt hε.le, pow_succ ε k]
      rw [Real.sq_sqrt hC, mul_inv (2 * R) ε]
      field_simp

private theorem smooth_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {u : Point d → E} (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨O, hO, hSO, hu⟩ := hu
  exact hu.contDiffAt (hO.mem_nhds (hSO hx))

private theorem local_hessian_bound (hH2 : LocalSmoothH2.Stmt)
    (hJet : RateCoefficientFinite.Stmt)
    (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (R : ℝ)
    (hd : 2 ≤ d) (hA : Elliptic ell A) (hAs : SmoothCoefficients A) (hR : 1 ≤ R) :
    ∃ H > 0, ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → 8 * R * ε ≤ 2 →
      ∀ (u F : Field d m) (B : ℝ), 0 ≤ B →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) F →
      EqOn (ellipticOp (adjoint (oscillating A ε)) u) F Ω.interior →
      HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint (oscillating A ε)) u 0 →
      LpBound 2 (bulk Ω) F B → LpBound 2 (bulk Ω) (gradVec u) (ε * B) →
      LpBound 2 (volume.restrict (lipCap Ω.interior q (2 * R * ε))) (hessian u) (H * B) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hA' := hadj.1 hA
  have hAs' := hadj.2.1 hAs
  obtain ⟨M, hM, hAM⟩ := hJet (adjoint A) 1 hAs'
  obtain ⟨C, hC, hlocal⟩ := hH2 (m := m) Ω ell ((8 * R) * M) hd hA.1 (by positivity)
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  refine ⟨2 * (C : ℝ), by positivity, ?_⟩
  intro q hq ε hε hε₂ u F B hB hu hF heq hbc hFb hgb
  let r := 8 * R * ε
  let D := Ω.interior
  let P := adjoint (oscillating A ε)
  have hr : 0 < r := by dsimp [r]; positivity
  have hP : P = oscillating (adjoint A) ε := rfl
  have hPe : Elliptic ell P := ⟨hA'.1, fun x => hA'.2 (ε⁻¹ • x)⟩
  have hPs : SmoothCoeffNear (closure D ∩ ball q r) P := by
    rw [hP]
    intro i j α β
    exact ⟨univ, isOpen_univ, subset_univ _, ((hAs'.2 i j α β).comp
      (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩
  have hPb : ScaledCoeffBound 1 r (closure D ∩ ball q r) ((8 * R) * M) P := by
    have h := LipCoefficientRescale.proof 1 M (adjoint A) hM.le hAs' hAM ε r hε hr
    rw [show r / ε = 8 * R by dsimp [r]; exact mul_div_cancel_right₀ _ hε.ne',
      max_eq_right (show 1 ≤ 8 * R by linarith), pow_one] at h
    exact fun i j α β j' hj' x _ => h i j α β j' hj' x (mem_univ _)
  have hsub : closure (D ∩ ball q r) ⊆ closure D := closure_mono inter_subset_left
  have hzero : SmoothNear (closure (D ∩ ball q r)) (0 : FluxField d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  have hbc' : HasBoundaryCondition .conormal (frontier D ∩ ball q r) Ω.normal P u
      (normalFlux Ω.normal (0 : FluxField d m)) := by
    intro x hx
    rw [hbc x hx.1]
    have hz (i : Fin d) : fluxRow (0 : FluxField d m) i x = 0 := by
      apply WithLp.ofLp_injective 2
      rfl
    simp [normalFlux, hz]
  have h := (hlocal D Ω.normal (referenceClass Ω) .conormal q r P F u 0
    (frontier_subset_closure hq) hr hε₂ hPe hPs hPb (on_subset hu hsub)
    (on_subset hF hsub) hzero (heq.mono inter_subset_left) hbc').2.2.2.2
  have hF₂ : MemLp F 2 (bulk Ω) := by simpa only [two] using hFb.1
  have hg₂ : MemLp (gradVec u) 2 (bulk Ω) := by simpa only [two] using hgb.1
  have hle := restrict_le (D ∩ ball q r) (inter_subset_left : D ∩ ball q r ⊆ D)
  have hFcap := (norm_mono hF₂ hle).trans hFb.2
  have hgcap := (norm_mono hg₂ hle).trans hgb.2
  have hs : r⁻¹ * ε ≤ 1 := by
    rw [inv_mul_le_iff₀ hr, mul_one]
    change ε ≤ 8 * R * ε
    exact le_mul_of_one_le_left hε.le (show 1 ≤ (8 : ℝ) * R by linarith)
  have hh : normLp 2 (volume.restrict (D ∩ ball q (r / 2))) (hessian u) ≤ 2 * C * B := by
    have hbd := h.2
    simp only [fderiv_zero, normLp, lpNorm_zero, add_zero, zero_add] at hbd
    exact hbd.trans (by
      change C * (normLp 2 (volume.restrict (D ∩ ball q r)) F +
        r⁻¹ * normLp 2 (volume.restrict (D ∩ ball q r)) (gradVec u)) ≤ _
      calc
        _ ≤ C * (B + r⁻¹ * (ε * B)) := by gcongr
        _ ≤ _ := by
          rw [← mul_assoc, two_mul, add_mul, ← mul_add]
          gcongr
          exact mul_le_of_le_one_left hB hs)
  have hsmall : lipCap D q (2 * R * ε) ⊆ D ∩ ball q (r / 2) :=
    inter_subset_inter_right _ (ball_subset_ball (by dsimp [r]; nlinarith))
  have hhLp : MemLp (hessian u) 2 (volume.restrict (D ∩ ball q (r / 2))) := by
    simpa only [two] using h.1
  exact ⟨h.1.mono_measure (restrict_le _ hsmall), (norm_mono hhLp (restrict_le _ hsmall)).trans hh⟩

end Microscopic
open Microscopic in
public theorem LipMicroscopicTraces.of_inputs (hH2 : LocalSmoothH2.Stmt)
    (hJet : RateCoefficientFinite.Stmt) : LipMicroscopicTraces.Stmt := by
  intro d m Ω ell A R hd hA hAs hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨H, hH, hhessian⟩ := local_hessian_bound hH2 hJet Ω ell A R hd hA hAs hR
  obtain ⟨ε₁, hε₁, U, hU, hu_norm⟩ := annular_normalization (m := m) Ω hd R hR₀
  obtain ⟨T, hT, hTrace⟩ := CapTrace.proof Ω hd
  obtain ⟨_, _, hDomainTrace⟩ := DomainTrace.proof Ω hd
  let Q := ‖pack d m‖ * H
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let C₀ := Real.sqrt ((T : ℝ) * (U * 1 + (2 * R)⁻¹ * U ^ 2))
  let C₁ := Real.sqrt ((T : ℝ) * (1 * Q + (2 * R)⁻¹ * 1 ^ 2))
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hC₁ : 0 ≤ C₁ := Real.sqrt_nonneg _
  refine ⟨min ε₁ (1 / (4 * R)), 1 + C₀ + C₁,
    lt_min hε₁ (by positivity), by positivity, ?_⟩
  intro q hq ε hε hε₀ u F B hB hu hF heq hbc hFb hgb href
  have hεR : ε * (4 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (hε₀.trans (min_le_right _ _))
  have h₈ : 8 * R * ε ≤ 2 := by linarith only [hεR, show 8 * R * ε = 2 * (ε * (4 * R)) by ring]
  let r := 2 * R * ε
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith only [h₈, show 8 * R * ε = 4 * (2 * R * ε) by ring]
  let S := lipCap Ω.interior q r
  let μ := volume.restrict S
  let σ := (surface Ω).restrict (ball q (R * ε))
  have hS : S ⊆ Ω.interior := inter_subset_left
  have hSu := on_subset hu (closure_mono hS)
  have hSg := smooth_gradient hSu
  have hSm : MeasurableSet S := ((referenceOpen Ω).inter isOpen_ball).measurableSet
  have hh := hhessian q hq ε hε h₈ u F B hB hu hF heq hbc hFb hgb
  have htrσ : (domainSurface Ω.interior).restrict (ball q (r / 2)) = σ := by
    rw [show r / 2 = R * ε by dsimp [r]; ring]
    rfl
  obtain ⟨hu₂, hdu₂, htu₂, htu⟩ := hTrace Ω.interior Ω.normal (referenceClass Ω) q hq r hr hr₁ u hSu
  obtain ⟨hg₂, hdg₂, htg₂, htg⟩ :=
    hTrace Ω.interior Ω.normal (referenceClass Ω) q hq r hr hr₁ (gradVec u) hSg
  rw [htrσ] at htu₂ htu htg₂ htg
  have huμ := hu_norm q hq ε hε (hε₀.trans (min_le_left _ _)) u B hB hu
    (hDomainTrace u hu).1 hgb href
  have hgBulk : MemLp (gradVec u) 2 (bulk Ω) := by simpa only [two] using hgb.1
  have hgμ := (norm_mono hgBulk (restrict_le S hS)).trans hgb.2
  have hdμ : normLp 2 μ (fderiv ℝ u) ≤ ε * B := by
    have hc := norm_compare (μ := μ) (K := 1) zero_le_one hdu₂.aestronglyMeasurable hg₂
      (Eventually.of_forall fun x => by simpa only [one_mul] using derivative_le_gradient u x)
    exact (by simpa only [one_mul] using hc : normLp 2 μ (fderiv ℝ u) ≤ normLp 2 μ (gradVec u)).trans hgμ
  have hh₂ : MemLp (hessian u) 2 μ := by simpa only [two] using hh.1
  have hdgμ : normLp 2 μ (fderiv ℝ (gradVec u)) ≤ Q * B := by
    have hc := norm_compare (μ := μ) (norm_nonneg (pack d m)) hdg₂.aestronglyMeasurable hh₂
      (by filter_upwards [ae_restrict_mem hSm] with x hx
          using derivative_gradient (smooth_point hu (subset_closure (hS hx))))
    exact hc.trans (by
      change _ ≤ (‖pack d m‖ * H) * B
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh.2 (norm_nonneg _))
  have huT := scaled_trace_bound 1 hT.le hR₀ hε hB hU.le zero_le_one
    (lpNorm_nonneg (f := u)) (lpNorm_nonneg (f := fderiv ℝ u)) huμ
    (by simpa only [pow_one, one_mul, normLp, μ, S, lipCap] using hdμ) htu₂ htu
  have hgT := scaled_trace_bound 0 hT.le hR₀ hε hB zero_le_one hQ
    (lpNorm_nonneg (f := gradVec u)) (lpNorm_nonneg (f := fderiv ℝ (gradVec u)))
    (by simpa only [zero_add, pow_one, one_mul, normLp, S, lipCap] using hgμ)
    (by simpa only [pow_zero, mul_one, normLp, μ, S, lipCap] using hdgμ) htg₂ htg
  have hsqrt : ε * Real.sqrt ε = ε ^ (3 / 2 : ℝ) := by
    calc
      _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add hε]; norm_num
  refine ⟨⟨huT.1, huT.2.trans ?_⟩, ⟨hgT.1, hgT.2.trans ?_⟩⟩
  · change C₀ * ε ^ (1 : ℕ) * Real.sqrt ε * B ≤ _
    rw [pow_one, mul_assoc C₀, hsqrt]
    gcongr
    linarith
  · change C₁ * ε ^ (0 : ℕ) * Real.sqrt ε * B ≤ _
    simp only [pow_zero, mul_one]
    gcongr
    linarith

namespace MicroscopicAdjointAux
open Microscopic (smooth_gradient)

open WeakNeumannAux (integrableInner integralInnerBound exponentTwo)

variable {d m : ℕ}

public theorem smooth_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem smooth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f g : Point d → E} (hf : SmoothNear S f) (hg : SmoothNear S g) :
    SmoothNear S (f - g) := by
  obtain ⟨U, hU, hSU, hf⟩ := hf
  obtain ⟨V, hV, hSV, hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

public theorem smooth_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {u : Point d → E} (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨O, hO, hSO, hu⟩ := hu
  exact hu.contDiffAt (hO.mem_nhds (hSO hx))

public theorem smooth_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set (Point d)} {u : Point d → E} (hu : SmoothNear T u) (h : S ⊆ T) :
    SmoothNear S u := by
  obtain ⟨O, hO, hTO, hu⟩ := hu
  exact ⟨O, hO, h.trans hTO, hu⟩

public theorem norm_congr {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E} (h : f =ᵐ[μ] g) :
    normLp 2 μ f = normLp 2 μ g := lpNorm_congr_ae h

public theorem norm_toLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : Point d → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm, exponentTwo]

public theorem lp_dist {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = normLp 2 μ (f - g) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp]

public theorem norm_limit {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {v : ℕ → Point d → E} {u : Point d → E}
    (hv : ∀ j, MemLp (v j) 2 μ) (hu : MemLp u 2 μ)
    (h : Tendsto (fun j => normLp 2 μ (v j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => normLp 2 μ (v j)) atTop (𝓝 (normLp 2 μ u)) := by
  have ht : Tendsto (fun j => (hv j).toLp (v j)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [lp_dist] using h)
  simpa only [norm_toLp] using ht.norm

public theorem pair_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {v : ℕ → Point d → E} {u g : Point d → E}
    (hv : ∀ j, MemLp (v j) 2 μ) (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => normLp 2 μ (v j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, inner ℝ (v j x) (g x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (u x) (g x) ∂μ)) := by
  have ht : Tendsto (fun j => (hv j).toLp (v j)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [lp_dist] using h)
  have he {f : Point d → E} (hf : MemLp f 2 μ) :
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  simpa only [he] using ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g))

public theorem cap_approximants (Ω : Domain d) {q : Point d} (hq : q ∈ closure Ω.interior)
    {a : ℝ} (ha : 0 < a) {F : Field d m}
    (hF : MemLp F 2 (bulk Ω)) (hFs : EqOn F 0 (Ω.interior \ ball q a))
    (hFmean : (∫ x, F x ∂bulk Ω) = 0) :
    ∃ f : ℕ → Field d m, (∀ j, EnergyTest .dirichlet (lipCap Ω.interior q a) (f j) ∧
      EqOn (f j) 0 (Ω.interior \ ball q a) ∧ MemLp (f j) 2 (bulk Ω) ∧
      (∫ x, f j x ∂bulk Ω) = 0) ∧
      Tendsto (fun j => normLp 2 (bulk Ω) (f j - F)) atTop (𝓝 0) := by
  let U := lipCap Ω.interior q a
  have hU : IsOpen U := (Microscopic.referenceOpen Ω).inter isOpen_ball
  have hUD : U ⊆ Ω.interior := inter_subset_left
  have hUn : U.Nonempty := by
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hq a ha
    exact ⟨x, hx, by rwa [mem_ball, dist_comm]⟩
  have hdiff : Ω.interior \ U = Ω.interior \ ball q a := by
    ext x; simp [U, lipCap]
  have hμ : bulk Ω = volume.restrict U + volume.restrict (Ω.interior \ U) := by
    unfold bulk
    rw [← Measure.restrict_inter_add_sdiff Ω.interior hU.measurableSet, inter_eq_right.mpr hUD]
  have hzero : F =ᵐ[volume.restrict (Ω.interior \ U)] 0 := by
    rw [hdiff]
    exact (ae_restrict_mem ((Microscopic.referenceOpen Ω).measurableSet.diff isOpen_ball.measurableSet)).mono hFs
  have hFcap := hF.mono_measure (Measure.restrict_mono hUD le_rfl)
  have hFin : Integrable F (bulk Ω) := by
    have := WeakNeumannAux.bulkFinite Ω
    exact hF.integrable (by norm_num)
  have hcapmean : (∫ x in U, F x) = 0 := by
    rw [hμ, integral_add_measure (hFin.mono_measure (Measure.restrict_mono hUD le_rfl))
      (hFin.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)),
      integral_congr_ae hzero] at hFmean
    simpa using hFmean
  obtain ⟨f, hf, hlim⟩ := CompactTestDensity.proof U hU hUn (Ω.bounded.subset hUD)
    true F hFcap (fun _ => hcapmean)
  have hfzero (j : ℕ) : EqOn (f j) 0 (Ω.interior \ ball q a) := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hx.2 ((hf j).1.2.2 rfl ht).2
  have hfoutside (j : ℕ) : f j =ᵐ[volume.restrict (Ω.interior \ U)] 0 := by
    rw [hdiff]
    exact (ae_restrict_mem ((Microscopic.referenceOpen Ω).measurableSet.diff isOpen_ball.measurableSet)).mono
      (hfzero j)
  have hfinite (j : ℕ) : MemLp (f j) 2 (bulk Ω) :=
    by
      have := WeakNeumannAux.bulkFinite Ω
      exact (hf j).1.1.continuous.memLp_of_hasCompactSupport (hf j).1.2.1
  refine ⟨f, fun j => ⟨(hf j).1, hfzero j, hfinite j, ?_⟩, ?_⟩
  · have := WeakNeumannAux.bulkFinite Ω
    have hi := (hfinite j).integrable (by norm_num)
    rw [hμ, integral_add_measure (hi.mono_measure (Measure.restrict_mono hUD le_rfl))
      (hi.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)),
      integral_congr_ae (hfoutside j)]
    simpa using (hf j).2.2 rfl
  have he (j : ℕ) : normLp 2 (bulk Ω) (f j - F) = normLp 2 (volume.restrict U) (f j - F) := by
    have hZ : U.indicator (f j - F) =ᵐ[bulk Ω] f j - F := by
      rw [hμ, Filter.EventuallyEq, ae_add_measure_iff]
      refine ⟨(ae_restrict_mem hU.measurableSet).mono (fun x hx => indicator_of_mem hx _), ?_⟩
      have hout := (ae_restrict_mem (μ := volume) hU.measurableSet.compl).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (sdiff_subset_compl Ω.interior U)))
      filter_upwards [hout, hfoutside j, hzero] with x hx hy hz
      simp [indicator_of_notMem hx, hy, hz]
    simp only [normLp, ← toReal_eLpNorm]
    rw [← eLpNorm_congr_ae hZ, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
      bulk, Measure.restrict_restrict_of_subset hUD]
  simpa only [he] using hlim

public theorem continuous_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {u : Point d → E} (h : SmoothNear S u) : ContinuousOn u S := by
  obtain ⟨O, _, hSO, hu⟩ := h
  exact hu.continuousOn.mono hSO

public theorem weak_sub {D : Set (Point d)} {u v : Field d m} {W V : FluxField d m}
    (hu : HasWeakGradientOn D u W) (hv : HasWeakGradientOn D v V) :
    HasWeakGradientOn D (u - v) (W - V) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_⟩
  intro i ψ hψ
  obtain ⟨hui, hWi, huEq⟩ := hu.2.2 i ψ hψ
  obtain ⟨hvi, hVi, hvEq⟩ := hv.2.2 i ψ hψ
  have hrow : fluxRow (W - V) i = fluxRow W i - fluxRow V i := by
    funext x
    apply WithLp.ofLp_injective 2
    funext α
    rfl
  simp only [hrow, Pi.sub_apply, inner_sub_left]
  refine ⟨hui.sub hvi, hWi.sub hVi, ?_⟩
  rw [integral_sub hui hvi, integral_sub hWi hVi, huEq, hvEq]
  ring

public theorem full_weak (Ω : Domain d) {u : Field d m} {W : FluxField d m}
    (h : LocalEnergyRepresentative .conormal Ω.interior u W) :
    HasWeakGradientOn Ω.interior u W := by
  obtain ⟨r, hr⟩ := Ω.bounded.subset_ball (0 : Point d)
  have hr' : Ω.interior ⊆ ball 0 (max r 1) := hr.trans (ball_subset_ball (le_max_left _ _))
  have h' := (h 0 (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).1
  rwa [inter_eq_left.mpr hr'] at h'

public theorem mean_continuous (Ω : Domain d) {u : Field d m} {v : ℕ → Field d m}
    (hu : MemLp u 2 (bulk Ω)) (hv : ∀ j, MemLp (v j) 2 (bulk Ω))
    (h : Tendsto (fun j => normLp 2 (bulk Ω) (v j - u)) atTop (𝓝 0)) :
    Tendsto (fun j => volumeMean Ω.interior (v j)) atTop (𝓝 (volumeMean Ω.interior u)) := by
  have := WeakNeumannAux.bulkFinite Ω
  have hnorm (j : ℕ) : ‖volumeMean Ω.interior (v j) - volumeMean Ω.interior u‖ ≤
      (volume Ω.interior).toReal⁻¹ * normLp 2 (bulk Ω) (fun _ => (1 : ℝ)) *
        normLp 2 (bulk Ω) (v j - u) := by
    unfold volumeMean
    rw [← smul_sub, ← integral_sub (μ := volume.restrict Ω.interior)
      ((hv j).integrable (by norm_num)) (hu.integrable (by norm_num)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
      mul_assoc]
    gcongr
    have hle := norm_integral_le_integral_norm (μ := bulk Ω) (v j - u)
    have hpair := integralInnerBound (μ := bulk Ω) (memLp_const (1 : ℝ) (p := 2))
      (( (hv j).sub hu).norm)
    simp only [Real.inner_apply, one_mul] at hpair
    have hn : normLp 2 (bulk Ω) (fun x => ‖(v j - u) x‖) = normLp 2 (bulk Ω) (v j - u) :=
      lpNorm_norm ((hv j).sub hu).aestronglyMeasurable _
    rw [hn] at hpair
    exact hle.trans ((le_abs_self _).trans hpair)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := h.const_mul ((volume Ω.interior).toReal⁻¹ * normLp 2 (bulk Ω) (fun _ => (1 : ℝ)))
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by simpa only [mul_zero] using ht)
  rw [dist_eq_norm]
  exact hnorm j

public theorem weak_poincare (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (u : Field d m) (W : FluxField d m), HasWeakGradientOn Ω.interior u W →
      normLp 2 (bulk Ω) (u - fun _ => volumeMean Ω.interior u) ≤ C * normLp 2 (bulk Ω) W := by
  obtain ⟨P, hP, hp⟩ := ConvexMeanPoincare.proof hd
  obtain ⟨L, hL⟩ := Ω.bounded.subset_ball (0 : Point d)
  let R := max L 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiam (x : Point d) (hx : x ∈ Ω.interior) (y : Point d) (hy : y ∈ Ω.interior) :
      dist x y ≤ 2 * R := by
    have hx' := mem_ball.mp (hL hx)
    have hy' := mem_ball.mp (hL hy)
    dsimp [R]
    linarith [dist_triangle x 0 y, dist_comm (0 : Point d) y, le_max_left L 1]
  refine ⟨P * (2 * R), by positivity, fun u W hw => ?_⟩
  obtain ⟨v, hv, hval, hgrad⟩ := RateSmoothHOneDense.proof Ω u W hd hw
  have hm := mean_continuous Ω hw.1 (fun j => (hv j).2.1) hval
  have := WeakNeumannAux.bulkFinite Ω
  let mean (f : Field d m) := fun _ : Point d => volumeMean Ω.interior f
  have hmeanlp (f : Field d m) : MemLp (mean f) 2 (bulk Ω) := memLp_const _
  have hmeannorm : Tendsto (fun j => normLp 2 (bulk Ω) (mean (v j) - mean u)) atTop (𝓝 0) := by
    have h := (tendsto_iff_dist_tendsto_zero.mp hm)
    simp only [dist_eq_norm] at h
    have he (j : ℕ) : normLp 2 (bulk Ω) (mean (v j) - mean u) =
        ‖volumeMean Ω.interior (v j) - volumeMean Ω.interior u‖ *
        (bulk Ω).real univ ^ (1/2 : ℝ) := by
      change normLp 2 (bulk Ω) (fun _ => volumeMean Ω.interior (v j) - volumeMean Ω.interior u) = _
      rw [normLp, exponentTwo, lpNorm_const' (by norm_num) (by norm_num)]
      norm_num
    simpa only [he, zero_mul] using h.mul_const ((bulk Ω).real univ ^ (1/2 : ℝ))
  have hdiff : Tendsto (fun j => normLp 2 (bulk Ω) ((v j - mean (v j)) - (u - mean u))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => lpNorm_nonneg) (fun j => ?_)
      (by simpa only [add_zero] using hval.add hmeannorm)
    have he : (v j - mean (v j)) - (u - mean u) = (v j - u) - (mean (v j) - mean u) := by abel
    rw [he]
    exact lpNorm_sub_le (by simpa only [exponentTwo] using (hv j).2.1.sub hw.1)
      (by rw [exponentTwo]; norm_num)
  have hnorm := norm_limit (fun j => (hv j).2.1.sub (hmeanlp (v j))) (hw.1.sub (hmeanlp u)) hdiff
  have hgradient := norm_limit (fun j => (hv j).2.2) hw.2.1 hgrad
  exact le_of_tendsto_of_tendsto' hnorm (hgradient.const_mul (P * (2 * R))) fun j =>
    (hp Ω.interior (2 * R) (Microscopic.referenceOpen Ω) Ω.nonempty Ω.convex
      (by positivity) hdiam (v j) (smooth_global (hv j).1)).2.2.2

public theorem surface_mem (Ω : Domain d) (hd : 2 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {v : Point d → E} (h : ContinuousOn v (boundary Ω)) : MemLp v 2 (surface Ω) := by
  obtain ⟨_,_,htrace⟩ := DomainTrace.proof Ω hd
  have hon := (htrace (fun _ : Point d => (1 : ℝ)) (smooth_global contDiff_const)).2.2.1
  have hfinite : IsFiniteMeasure (surface Ω) := by
    refine ⟨?_⟩
    simpa [memLp_const_iff (p := 2) (by norm_num) (by norm_num)] using hon
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨B,hB⟩ := hc.bddAbove_image h.norm
  have hm : AEStronglyMeasurable v (surface Ω) :=
    (aemeasurable_restrict_of_measurable_subtype isClosed_frontier.measurableSet
      h.domRestrict.measurable).aestronglyMeasurable
  apply (memLp_const (μ := surface Ω) (p := 2) (max B 0)).of_le hm
  filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d-1))
    (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with x hx
  exact (hB (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans_eq (Real.norm_of_nonneg (le_max_right _ _)).symm)

public theorem surface_div_cont (Ω : Domain d) {X : Point d → Point d}
    (hX : SmoothNear (boundary Ω) X) : ContinuousOn (surfaceDiv Ω X) (boundary Ω) := by
  have hn := continuous_on Ω.smoothNormal
  have hd : ContinuousOn (fderiv ℝ X) (boundary Ω) := by
    obtain ⟨O,hO,hSO,hC⟩ := hX
    exact (hC.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.mono hSO
  unfold surfaceDiv
  apply continuousOn_finsetSum _ fun i _ => ?_
  apply ContinuousOn.inner
  · unfold project
    exact continuousOn_const.sub ((hn.inner (𝕜 := ℝ) (g := fun _ => basis i) continuousOn_const).smul hn)
  · exact hd.clm_apply continuousOn_const

public theorem tangent_pair (X : Point d → Point d) (φ : Field d m) (V : FluxField d m) (x : Point d) :
    inner ℝ (∑ i, X x i • fluxRow V i x) (φ x) =
    inner ℝ (V x) (vec fun i : Fin d × Fin m => X x i.1 * φ x i.2) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Real.inner_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    fluxRow, vec, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by ring

public theorem tangent_grad (u : Field d m) (X : Point d → Point d) (x : Point d) :
    (∑ i, X x i • fluxRow (gradVec u) i x) = fderiv ℝ u x (X x) := by
  have he : (∑ i, X x i • basis i) = X x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (X x)
  conv_rhs => rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1

public theorem surface_identity (Ω : Domain d) (hd : 2 ≤ d) {t : Field d m}
    {v : ℕ → Field d m} {V : FluxField d m}
    (hv : ∀ j, SmoothNear (closure Ω.interior) (v j))
    (ht : MemLp t 2 (surface Ω)) (hV : MemLp V 2 (surface Ω))
    (hlim : Tendsto (fun j => normLp 2 (surface Ω) (v j - t)) atTop (𝓝 0))
    (hlimG : Tendsto (fun j => normLp 2 (surface Ω) (gradVec (v j) - V)) atTop (𝓝 0))
    (X : Point d → Point d) (φ : Field d m)
    (hX : SmoothNear (boundary Ω) X) (hφ : SmoothNear (boundary Ω) φ)
    (htan : ∀ x ∈ boundary Ω, inner ℝ (Ω.normal x) (X x) = 0) :
    let f := fun y => inner ℝ (∑ i, X y i • fluxRow V i y) (φ y)
    let g := fun y => inner ℝ (t y) (surfaceDiv Ω X y • φ y + fderiv ℝ φ y (X y))
    Integrable f (surface Ω) ∧ Integrable g (surface Ω) ∧
      (∫ y, f y ∂surface Ω) = -(∫ y, g y ∂surface Ω) := by
  let G : FluxField d m := fun y => vec fun i => X y i.1 * φ y i.2
  let H : Field d m := fun y => surfaceDiv Ω X y • φ y + fderiv ℝ φ y (X y)
  have hG : MemLp G 2 (surface Ω) := surface_mem Ω hd
    ((PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr fun i => ((PiLp.continuous_apply 2 _ i.1).comp_continuousOn (continuous_on hX)).mul
        ((PiLp.continuous_apply 2 _ i.2).comp_continuousOn (continuous_on hφ))))
  have hdφ : ContinuousOn (fderiv ℝ φ) (boundary Ω) := by
    obtain ⟨O,hO,hSO,hC⟩ := hφ
    exact (hC.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.mono hSO
  have hH : MemLp H 2 (surface Ω) := surface_mem Ω hd
    (((surface_div_cont Ω hX).smul (continuous_on hφ)).add (hdφ.clm_apply (continuous_on hX)))
  have hvS (j : ℕ) := smooth_subset (hv j) (frontier_subset_closure (s := Ω.interior))
  have hv₂ (j : ℕ) := surface_mem Ω hd (continuous_on (hvS j))
  have hg₂ (j : ℕ) := surface_mem Ω hd (continuous_on (smooth_gradient (hvS j)))
  have hid (j : ℕ) : (∫ y, inner ℝ (gradVec (v j) y) (G y) ∂surface Ω) =
      -(∫ y, inner ℝ (v j y) (H y) ∂surface Ω) := by
    let f := fun x => inner ℝ (v j x) (φ x)
    have hf : SmoothNear (boundary Ω) f := by
      obtain ⟨U,hU,hSU,hC⟩ := hvS j
      obtain ⟨V,hV,hSV,hD⟩ := hφ
      exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
        (hC.mono inter_subset_left).inner ℝ (hD.mono inter_subset_right)⟩
    have h := SurfaceGreen.proof Ω hd f X hf hX (fun x hx => by rw [real_inner_comm]; exact htan x hx)
    have ha : (fun x => fderiv ℝ f x (X x)) =ᵐ[surface Ω] fun x =>
        inner ℝ (gradVec (v j) x) (G x) + inner ℝ (v j x) (fderiv ℝ φ x (X x)) := by
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d-1))
        (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with x hx
      rw [fderiv_inner_apply (𝕜 := ℝ) ((smooth_point (hvS j) hx).differentiableAt (by simp))
        ((smooth_point hφ hx).differentiableAt (by simp)), ← tangent_pair, tangent_grad, add_comm]
    have hb : (fun x => inner ℝ (v j x) (H x)) = fun x =>
        f x * surfaceDiv Ω X x + inner ℝ (v j x) (fderiv ℝ φ x (X x)) := by
      funext x
      simp [H, f, inner_add_right, real_inner_smul_right, mul_comm]
    have hI : Integrable (fun x => inner ℝ (v j x) (fderiv ℝ φ x (X x))) (surface Ω) :=
      integrableInner (hv₂ j) (surface_mem Ω hd (hdφ.clm_apply (continuous_on hX)))
    have hEq := h.2.2
    dsimp at hEq
    rw [integral_congr_ae ha, integral_add (integrableInner (hg₂ j) hG) hI] at hEq
    rw [hb, integral_add h.1 hI]
    linarith
  have hl := pair_limit hg₂ hV hG hlimG
  have hr := (pair_limit hv₂ ht hH hlim).neg
  refine ⟨?_, integrableInner ht hH, ?_⟩
  · simpa only [tangent_pair] using integrableInner hV hG
  · simp only [tangent_pair]
    exact tendsto_nhds_unique hl (hr.congr fun j => (hid j).symm)

public theorem norm_mono {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure (Point d)} {v : Point d → E} (hv : MemLp v 2 ν) (h : μ ≤ ν) :
    normLp 2 μ v ≤ normLp 2 ν v := by
  simp only [normLp, exponentTwo, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_measure v h)

public theorem norm_cauchy {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    {v : ℕ → Point d → E} {u : Point d → E} (hv : ∀ j, MemLp (v j) 2 μ)
    (hu : MemLp u 2 μ) (h : Tendsto (fun j => normLp 2 μ (v j-u)) atTop (𝓝 0)) :
    ∀ b > (0 : ℝ), ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → normLp 2 μ (v i-v j) < b := by
  have ht : Tendsto (fun j => (hv j).toLp (v j)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [lp_dist] using h)
  intro b hb
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq b hb
  exact ⟨N,fun i j hi hj => by simpa only [lp_dist] using hN i hi j hj⟩

public theorem pair_transpose (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) W V x = gradientPair A V W x := by
  let a (i j : Fin d × Fin m) := V x i * A x j.1 i.1 j.2 i.2 * W x j
  calc
    _ = ∑ i, ∑ j, a i j := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, vec, Finset.mul_sum, mul_assoc, a]
    _ = ∑ j, ∑ i, a i j := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, vec, Finset.mul_sum, a]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by ring

public theorem trace_limit (Ω : Domain d) (hd : 2 ≤ d)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℕ → Point d → E} {u : Point d → E}
    (hv : ∀ j, SmoothNear (closure Ω.interior) (v j))
    (hu : MemLp u 2 (bulk Ω))
    (hlim : Tendsto (fun j => normLp 2 (bulk Ω) (v j - u)) atTop (𝓝 0))
    (hder : ∀ b > (0 : ℝ), ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      normLp 2 (bulk Ω) (fderiv ℝ (v i) - fderiv ℝ (v j)) < b) :
    ∃ t : Point d → E, LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t ∧
      Tendsto (fun j => normLp 2 (surface Ω) (v j - (t : Point d → E))) atTop (𝓝 0) := by
  obtain ⟨C,hC,htrace⟩ := DomainTrace.proof Ω hd
  have hV (j : ℕ) := htrace (v j) (hv j)
  let f (j : ℕ) : Lp E 2 (surface Ω) := (hV j).2.2.1.toLp (v j)
  have hbulkC : CauchySeq (fun j => (hV j).1.toLp (v j)) :=
    (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [lp_dist] using hlim) :
      Tendsto (fun j => (hV j).1.toLp (v j)) atTop (𝓝 (hu.toLp u))).cauchySeq
  have hCau : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro b hb
    let δ := b / (2 * Real.sqrt (2*C))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hbulkC δ hδ
    obtain ⟨M,hM⟩ := hder δ hδ
    refine ⟨max N M, fun i hi j hj => ?_⟩
    have hn := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    rw [lp_dist] at hn
    have hm := hM i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
    have hdEq : fderiv ℝ (v i - v j) =ᵐ[bulk Ω] fderiv ℝ (v i) - fderiv ℝ (v j) := by
      have hmem := ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet
      filter_upwards [hmem] with x hx
      exact fderiv_sub ((smooth_point (hv i) (subset_closure hx)).differentiableAt (by simp))
        ((smooth_point (hv j) (subset_closure hx)).differentiableAt (by simp))
    have ht := (htrace (v i - v j) (smooth_sub (hv i) (hv j))).2.2.2
    rw [show normLp 2 (bulk Ω) (fun x => fderiv ℝ (v i - v j) x) =
      normLp 2 (bulk Ω) (fderiv ℝ (v i) - fderiv ℝ (v j)) from lpNorm_congr_ae hdEq] at ht
    have hs : normLp 2 (surface Ω) (v i - v j) ^ 2 ≤ C * (δ * δ + δ ^ 2) :=
      ht.trans (by gcongr <;> exact lpNorm_nonneg)
    have he : C * (δ * δ + δ ^ 2) = b ^ 2 / 4 := by
      calc
        _ = (2*C) * b ^ 2 / (4 * (Real.sqrt (2*C)) ^ 2) := by dsimp [δ]; ring
        _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2*C)]; field_simp
    rw [he] at hs
    change dist ((hV i).2.2.1.toLp (v i)) ((hV j).2.2.1.toLp (v j)) < b
    rw [lp_dist]
    nlinarith [lpNorm_nonneg (f := v i - v j) (p := exponent 2) (μ := surface Ω)]
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hCau
  have ht₂ : MemLp (t : Point d → E) 2 (surface Ω) := Lp.memLp t
  have hlimt : Tendsto (fun j => normLp 2 (surface Ω) (v j - (t : Point d → E))) atTop (𝓝 0) := by
    have ht' := tendsto_iff_dist_tendsto_zero.mp ht
    have he : ht₂.toLp (t : Point d → E) = t  := Lp.toLp_coeFn t ht₂
    change Tendsto (fun j => dist ((hV j).2.2.1.toLp (v j)) t) atTop (𝓝 0) at ht'
    rw [← he] at ht'
    simpa only [lp_dist] using ht'
  exact ⟨t, ⟨subset_rfl, hu, ht₂, v, fun j => ⟨hv j, (hV j).1.sub hu,
    (hV j).2.2.1.sub ht₂, (hV j).2.1⟩, hlim, hlimt, hder⟩, hlimt⟩

public theorem ae_limit_on {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {S : Set (Point d)} (hS : MeasurableSet S)
    {v : ℕ → Point d → E} {t u : Point d → E}
    (hv : ∀ j, MemLp (v j) 2 μ) (ht : MemLp t 2 μ)
    (hlim : Tendsto (fun j => normLp 2 μ (v j - t)) atTop (𝓝 0))
    (hp : ∀ y ∈ S, Tendsto (fun j => v j y) atTop (𝓝 (u y))) :
    t =ᵐ[μ.restrict S] u := by
  have h := tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
    (f := v) (g := t) (by
      have ht' := hlim
      simp only [normLp, exponentTwo, ← toReal_eLpNorm] at ht'
      exact ENNReal.tendsto_toReal_zero_iff (fun j => ((hv j).sub ht).eLpNorm_ne_top) |>.1 ht')
  obtain ⟨ns,hns,hae⟩ := h.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS] with y hy hyS
  exact tendsto_nhds_unique hy ((hp y hyS).comp hns.tendsto_atTop)

public theorem pass_bound {E : Type*} [NormedAddCommGroup E] (Ω : Domain d) {σ : Measure (Point d)} (hσ : σ ≤ surface Ω)
      {f : ℕ → Field d m} {F : Field d m} (hF₂ : ∀ j, MemLp (f j) 2 (bulk Ω))
      (hF : MemLp F 2 (bulk Ω)) (hfLim : Tendsto (fun j => normLp 2 (bulk Ω) (f j-F)) atTop (𝓝 0))
      {w' : ℕ → Point d → E} {s : Point d → E}
      (hw' : ∀ j, MemLp (w' j) 2 (surface Ω)) (hs : MemLp s 2 (surface Ω))
      (hlim : Tendsto (fun j => normLp 2 (surface Ω) (w' j-s)) atTop (𝓝 0))
      (L : ℝ) (hb : ∀ j, LpBound 2 σ (w' j) (L*normLp 2 (bulk Ω) (f j))) :
      LpBound 2 σ s (L*normLp 2 (bulk Ω) F) := by
    have hlim' : Tendsto (fun j => normLp 2 σ (w' j-s)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) (fun j => norm_mono ((hw' j).sub hs) hσ) hlim
    refine ⟨by simpa only [WeakNeumannAux.exponentTwo] using hs.mono_measure hσ,?_⟩
    exact le_of_tendsto_of_tendsto' (norm_limit (fun j => (hw' j).mono_measure hσ) (hs.mono_measure hσ) hlim')
      ((norm_limit hF₂ hF hfLim).const_mul L) (fun j => (hb j).2)

end MicroscopicAdjointAux

end BoundaryLayers
