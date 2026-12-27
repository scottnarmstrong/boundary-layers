/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Family
public import BoundaryLayers.Proofs.Expansion.LayerNext.Weights
public import BoundaryLayers.Proofs.Expansion.LayerNext.Gradient
import BoundaryLayers.Proofs.Expansion.LayerNext.Interior
import BoundaryLayers.Proofs.Expansion.LayerNext.Value
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Expansion.Parameters.Estimate

/-! The source of the half-space problem of one step, with the term of order zero written as a divergence, and
the equation of the remainder. Expansion paper, Section 6.4, Step 1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {U : Set (Point d)} {A : Coeff d m} {ν : Point d}

/-! ## The coefficient -/

private theorem coeff_near (hA : SmoothCoefficients A) (S : Set (Point d × Point d × ℝ)) (i j α β) :
    SmoothNear S fun z => A z.2.1 i j α β :=
  ⟨univ, isOpen_univ, subset_univ _, ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn⟩

private theorem coeff_jets (hA : SmoothCoefficients A) {k : ℕ} {M₀ : ℝ} (hAb : CoefficientBound k M₀ A) (lam : ℝ)
    (S : Set (Point d × Point d × ℝ)) (i j α β) :
    JetBound (slowScale d (Point d × ℝ) lam) k S (fun _ => M₀) fun z => A z.2.1 i j α β := by
  let P : Point d × Point d × ℝ →L[ℝ] Point d :=
    (ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))
  have h : JetBound (ContinuousLinearMap.id ℝ (Point d)) k univ (fun _ => M₀) fun y => A y i j α β :=
    JetBound.id_iff.2 fun n hn x _ => CenterGradient.coefficient_bound_all hA hAb n hn x i j α β
  have hP : ‖P.comp (slowScale d (Point d × ℝ) lam)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    change ‖z.2.1‖ ≤ ‖z‖
    exact (norm_fst_le z.2).trans (norm_snd_le z)
  exact ((h.comp_dir_of_norm_le_one _ hP).comp_linear ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩
    P (slowScale d (Point d × ℝ) lam) (ContinuousLinearMap.id_comp _).symm).mono_set fun _ _ => mem_univ _

/-- The flux of a gradient. -/
public theorem jet_act (hA : SmoothCoefficients A) {k : ℕ} {M₀ : ℝ} (hAb : CoefficientBound k M₀ A) {lam : ℝ}
    {S : Set (Point d × Point d × ℝ)} {B : Point d × Point d × ℝ → ℝ} {H : Fin d → LayerField d m}
    (h : ∀ j, JetBound (slowScale d (Point d × ℝ) lam) k S B (H j)) (hs : ∀ j, SmoothNear S (H j)) (i : Fin d) :
    JetBound (slowScale d (Point d × ℝ) lam) k S (fun z => 2 ^ k * d * m ^ 2 * M₀ * B z)
      fun z => act (A z.2.1) (fun j => H j z) i :=
  JetBound.act (fun i j α β => coeff_jets hA hAb lam S i j α β) h (fun i j α β => coeff_near hA S i j α β) hs i

public theorem smoothNear_act (hA : SmoothCoefficients A) {S : Set (Point d × Point d × ℝ)}
    {H : Fin d → LayerField d m} (hs : ∀ j, SmoothNear S (H j)) (i : Fin d) :
    SmoothNear S fun z => act (A z.2.1) (fun j => H j z) i := by
  choose O hO hsub hH using hs
  exact ⟨⋂ j, O j, isOpen_iInter_of_finite hO, subset_iInter hsub,
    contDiffOn_act (B := fun z : Point d × Point d × ℝ => A z.2.1)
      (fun i j α β => ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun j => (hH j).mono (iInter_subset _ j)) i⟩

public theorem Rapid.act (hU : IsOpen U) (hA : SmoothCoefficients A) {H : Fin d → LayerField d m}
    (hH : ∀ j, Rapid U (H j)) (i : Fin d) : Rapid U fun z => act (A z.2.1) (fun j => H j z) i := by
  refine rapid_of_bounds (contDiffOn_act (B := fun z : Point d × Point d × ℝ => A z.2.1)
    (fun i j α β => ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn) (fun j => (hH j).1) i)
    fun r M => ?_
  obtain ⟨M₀, _, hAb⟩ := Parameters.coefficient_bound A hA r
  choose B hB0 hB using fun j => (hH j).2 r M
  have h : ∀ j, JetBound (slowScale d (Point d × ℝ) 1) r (depthSet U)
      (fun z => (∑ j, B j) * ((1 + z.2.2) ^ M)⁻¹) (H j) := fun j => by
    rw [slowScale_one]
    refine (hB j).mono fun z hz => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j)) ?_
    have : 0 ≤ z.2.2 := hz.2
    positivity
  have h1 := jet_act hA hAb h (fun j => (hH j).smoothNear hU) i
  rw [slowScale_one] at h1
  exact ⟨2 ^ r * d * m ^ 2 * M₀ * ∑ j, B j, h1.mono fun z _ => le_of_eq (by ring)⟩

/-! ## The source -/

/-- The integral over larger depths loses the factor `1 + t`, up to a small power. -/
public theorem jet_tail (hU : IsOpen U) {T : ℝ} (hT : 1 ≤ T) {Y : LayerField d m} (hY : Rapid U Y) {lam K : ℝ}
    {k M : ℕ} (hK : 0 ≤ K)
    (h : JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
      (fun z => K * layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) Y) (ν : Point d) :
    JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U) (fun z => 4 * K * srcWeight T M z.2.2)
      (tailInt (depthDir ν) Y) := by
  intro n hn z hz
  have hz2 : 0 ≤ z.2.2 := hz.2
  obtain ⟨hint, hb⟩ := tail_weight hT M hz2
  refine (norm_iteratedFDeriv_tailInt_le (isOpen_slab hU) hY.1 (hY.tailBounded hU ν) _ n
    (depthSet_subset_slab hz) (hint.const_mul K) fun u hu => ?_).trans ?_
  · rw [add_smul_depthDir]
    refine (h n hn _ (show ((z.1, z.2.1 - u • ν, z.2.2 + u) : Point d × Point d × ℝ) ∈ depthSet U from
      ⟨hz.1, add_nonneg hz2 hu.le⟩)).trans (le_of_eq ?_)
    exact mul_div_assoc _ _ _
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb hK).trans (le_of_eq (by ring))

/-- The source `A X + ν ∫ Y`, whose divergence is that of `A X` plus `Y`. -/
@[expose] public def source (A : Coeff d m) (ν : Point d) (X : Fin d → LayerField d m) (Y : LayerField d m)
    (i : Fin d) (z : Point d × Point d × ℝ) : Value m :=
  act (A z.2.1) (fun j => X j z) i + ν i • tailInt (depthDir ν) Y z

public theorem rapid_source (hU : IsOpen U) (hA : SmoothCoefficients A) {X : Fin d → LayerField d m}
    {Y : LayerField d m} (hX : ∀ j, Rapid U (X j)) (hY : Rapid U Y) (i : Fin d) : Rapid U (source A ν X Y i) :=
  (Rapid.act hU hA hX i).add hU ((hY.tailInt hU ν).clm hU (ν i • ContinuousLinearMap.id ℝ (Value m)))

public theorem periodic_source (hA : SmoothCoefficients A) {X : Fin d → LayerField d m} {Y : LayerField d m}
    (hX : ∀ j p t, Periodic fun y => X j (p, y, t)) (hY : ∀ p t, Periodic fun y => Y (p, y, t)) (i : Fin d)
    (p : Point d) (t : ℝ) : Periodic fun y => source A ν X Y i (p, y, t) := by
  intro y c
  have h1 : tailInt (depthDir ν) Y (p, y + lattice c, t) = tailInt (depthDir ν) Y (p, y, t) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [add_smul_depthDir]
    rw [add_sub_right_comm]
    exact hY p (t + u) (y - u • ν) c
  have h2 : (fun j => X j (p, y + lattice c, t)) = fun j => X j (p, y, t) := funext fun j => hX j p t y c
  change act (A (y + lattice c)) (fun j => X j (p, y + lattice c, t)) i + ν i • tailInt (depthDir ν) Y _ = _
  rw [h1, h2, hA.1 y c]
  rfl

public theorem jet_source (hU : IsOpen U) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1) {k M : ℕ} {M₀ T lam K : ℝ}
    (hM₀ : 0 ≤ M₀) (hT : 1 ≤ T) (hK : 0 ≤ K) (hAb : CoefficientBound k M₀ A) {X : Fin d → LayerField d m}
    {Y : LayerField d m} (hXr : ∀ j, Rapid U (X j)) (hYr : Rapid U Y)
    (hX : ∀ j, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
      (fun z => K * layerWeight T (M + 4) z.2.2) (X j))
    (hY : JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
      (fun z => K * layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) Y) (i : Fin d) :
    JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
      (fun z => (2 ^ k * d * m ^ 2 * M₀ + 4) * K * srcWeight T M z.2.2) (source A ν X Y i) := by
  have h1 := jet_act hA hAb hX (fun j => (hXr j).smoothNear hU) i
  have h2 := (jet_tail hU hT hYr hK hY ν).const_smul ((hYr.tailInt hU ν).smoothNear hU) (ν i)
  have h3 := h1.add h2 (smoothNear_act hA (fun j => (hXr j).smoothNear hU) i)
    (((hYr.tailInt hU ν).clm hU (ν i • ContinuousLinearMap.id ℝ (Value m))).smoothNear hU)
  refine h3.mono fun z hz => ?_
  have hz2 : 0 ≤ z.2.2 := hz.2
  have hw := weight_le_src hT M hz2
  have hs := srcWeight_nonneg hT M hz2
  have hνi : |ν i| ≤ 1 := by
    rw [← hν]
    exact PiLp.norm_apply_le ν i
  have h4 : |ν i| * (4 * K * srcWeight T M z.2.2) ≤ 4 * K * srcWeight T M z.2.2 :=
    mul_le_of_le_one_left (by positivity) hνi
  have h5 : 2 ^ k * d * m ^ 2 * M₀ * (K * layerWeight T (M + 4) z.2.2) ≤
      2 ^ k * d * m ^ 2 * M₀ * (K * srcWeight T M z.2.2) := by gcongr
  linear_combination h4 + h5

/-! ## The equation of the remainder -/

public theorem remainder_equation (hU : IsOpen U) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1)
    {X : Fin d → LayerField d m} {Y W Z : LayerField d m} {b : Point d × Point d → Value m}
    (hX : ∀ j, Rapid U (X j)) (hY : Rapid U Y) (hW : Family A ν U (source A ν X Y) W) (hZ : Rapid U Z)
    (hb : ContDiffOn ℝ ∞ b (U ×ˢ univ)) (hbf : ∀ p ∈ U, IsFree ν fun y => b (p, y))
    (hs : ∀ z ∈ slab U, W z = Z z + b (z.1, z.2.1 + z.2.2 • ν)) :
    (∀ i, EqOn (frozenD ν i W) (frozenD ν i Z) (slab U)) ∧ Remainder A ν U Z X Y := by
  have hO := isOpen_slab hU
  have hD : ∀ i, EqOn (frozenD ν i W) (frozenD ν i Z) (slab U) := by
    rintro i ⟨p, z⟩ hz
    have hp : p ∈ U := mem_slab.1 hz
    have hbd : Differentiable ℝ fun y => b (p, y) := by
      have : ContDiff ℝ ∞ fun y => b (p, y) := by
        rw [← contDiffOn_univ]
        exact hb.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨hp, mem_univ _⟩
      exact this.differentiable (by simp)
    obtain ⟨h1, h2⟩ := phaseD_free hν (hbf p hp) hbd i z
    have h3 := (((slice_smooth hZ.1 hp).differentiable (by simp)) z).hasFDerivAt
    have h4 : (fun z => W (p, z)) = fun z => Z (p, z) + b (p, z.1 + z.2 • ν) :=
      funext fun z => hs (p, z) (mem_slab.2 hp)
    rw [frozenD_slice hU hW.smooth hp, frozenD_slice hU hZ.1 hp]
    unfold phaseD
    rw [h4, (h3.fun_add h1).fderiv]
    change fderiv ℝ (fun z => Z (p, z)) z (basis i, -ν i) + fderiv ℝ (fun z : Point d × ℝ => b (p, z.1 + z.2 • ν)) z
      (basis i, -ν i) = _
    rw [h2, add_zero]
  refine ⟨hD, hZ.1, fun j => (hX j).1, hY.1, ?_⟩
  rintro ⟨p, z⟩ hz ht
  have hp : p ∈ U := mem_slab.1 hz
  let F : Fin d → LayerField d m := fun i z => act (A z.2.1) (fun j => frozenD ν j Z z + X j z) i
  have hF : ∀ i, ContDiffOn ℝ ∞ (F i) (slab U) := fun i =>
    contDiffOn_act (B := fun z : Point d × Point d × ℝ => A z.2.1)
      (fun i j α β => ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun j => (contDiffOn_dir hO hZ.1 _).add (hX j).1) i
  let V : LayerField d m := tailInt (depthDir ν) Y
  have hV : ContDiffOn ℝ ∞ V (slab U) := (hY.tailInt hU ν).1
  have heq := (hW.solution 1 [] p hp).equation z.1 z.2 ht
  have hrow : ∀ i, phaseD ν i (fun z => act (A z.1) (fun j => phaseD ν j (fun z => W (p, z)) z) i +
      source A ν X Y i (p, z)) z = frozenD ν i (F i) (p, z) + ν i • frozenD ν i V (p, z) := by
    intro i
    have e : (fun z : Point d × ℝ => act (A z.1) (fun j => phaseD ν j (fun z => W (p, z)) z) i +
        source A ν X Y i (p, z)) = fun z => F i (p, z) + ν i • V (p, z) := by
      funext z
      have h1 : (fun j => phaseD ν j (fun z => W (p, z)) z) = fun j => frozenD ν j Z (p, z) :=
        funext fun j => (frozenD_slice hU hW.smooth hp j z).symm.trans (hD j (mem_slab.2 hp))
      simp only [h1, F, act_add, source, V, add_assoc]
    rw [e, frozenD_slice hU (hF i) hp, frozenD_slice hU hV hp]
    have h1 := (((slice_smooth (hF i) hp).differentiable (by simp)) z).hasFDerivAt
    have h2 := (((slice_smooth hV hp).differentiable (by simp)) z).hasFDerivAt
    exact congrArg (fun L => L (basis i, -ν i)) (h1.fun_add (h2.const_smul (ν i))).fderiv
  have hsum : ∑ i, ν i • frozenD ν i V (p, z) = Y (p, z) := by
    have h1 : ∑ i, ν i • frozenD ν i V (p, z) = -fderiv ℝ V (p, z) (depthDir ν) := by
      rw [← map_neg, ← sum_dir hν, map_sum]
      simp only [map_smul]
      rfl
    rw [h1, fderiv_tailInt hO hY.1 (hY.tailBounded hU ν) hz (hY.tendsto hU ν hz), neg_neg]
  simp only [List.map_nil, word_nil] at heq
  have heq' : ∑ i, (frozenD ν i (F i) (p, z) + ν i • frozenD ν i V (p, z)) = 0 :=
    (Finset.sum_congr rfl fun i _ => (hrow i).symm).trans heq
  rw [Finset.sum_add_distrib, hsum] at heq'
  exact eq_neg_of_add_eq_zero_left heq'

/-! ## Uniqueness for two values of the slow variable -/

private theorem source_congr {G G' : Fin d → LiftFunction d m} {W : LiftFunction d m}
    (h : HalfSolution A ν 0 G W) (he : ∀ i, EqOn (G i) (G' i) (cylinder d)) : HalfSolution A ν 0 G' W := by
  refine ⟨h.smooth, h.periodic, h.energy, fun y t ht => ?_, h.trace⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.equation y t ht)
  have hev : (fun z => act (A z.1) (fun j => phaseD ν j W z) i + G' i z) =ᶠ[𝓝 (y, t)]
      fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
    rw [he i (show z ∈ cylinder d from le_of_lt hz)]
  unfold phaseD
  exact congrArg (fun L => L (basis i, -ν i)) (hev.fderiv_eq (𝕜 := ℝ))

public theorem Family.eq_of_source {ell : ℝ} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hν : ‖ν‖ = 1) {G : Fin d → LayerField d m} {W : LayerField d m} (hW : Family A ν U G W) {p p' : Point d}
    (hp : p ∈ U) (hp' : p' ∈ U) (h : ∀ i, ∀ z ∈ cylinder d, G i (p, z) = G i (p', z)) :
    ∀ z ∈ cylinder d, W (p, z) = W (p', z) := by
  have h1 := hW.solution 1 [] p hp
  have h2 := hW.solution 1 [] p' hp'
  simp only [List.map_nil, word_nil] at h1 h2
  exact Expansion.HalfUnique.proof ell A hd hE hA ν hν 0 _ _ _ (fun i => slice_near (hW.rapid i).1 hp')
    (source_congr h1 h) h2

public theorem Family.eq_zero {ell : ℝ} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hν : ‖ν‖ = 1) {G : Fin d → LayerField d m} {W : LayerField d m} (hW : Family A ν U G W) {p : Point d}
    (hp : p ∈ U) (h : ∀ i, ∀ z ∈ cylinder d, G i (p, z) = 0) : ∀ z ∈ cylinder d, W (p, z) = 0 := by
  have h1 := hW.solution 1 [] p hp
  simp only [List.map_nil, word_nil] at h1
  have hc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) (z : Point d × ℝ),
      fderiv ℝ (fun _ : Point d × ℝ => (0 : F)) z (basis i, -ν i) = 0 := by simp
  have h0 : HalfSolution A ν 0 (fun _ _ => 0) (fun _ => (0 : Value m)) := by
    have e : ∀ i, phaseD ν i (fun _ => (0 : Value m)) = fun _ => 0 := fun i => funext fun z => hc i z
    refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl, fun i => ?_,
      fun y t _ => ?_, fun _ => rfl⟩
    · rw [e]
      exact MemLp.zero'
    · refine Finset.sum_eq_zero fun i _ => ?_
      have e2 : (fun z : Point d × ℝ => act (A z.1) (fun j => phaseD ν j (fun _ => (0 : Value m)) z) i + 0) =
          fun _ => 0 := by
        funext z
        simp only [e, add_zero]
        ext α
        simp [act, vec]
      rw [e2, e]
  exact Expansion.HalfUnique.proof ell A hd hE hA ν hν 0 _ _ _
    (fun i => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) (source_congr h1 h) h0

end BoundaryLayers.LayerNext
