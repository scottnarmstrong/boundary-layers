/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Family
public import BoundaryLayers.Proofs.Expansion.LayerNext.Weights
import BoundaryLayers.Proofs.Expansion.LayerNext.Interior
import BoundaryLayers.Proofs.Expansion.LayerNext.Value
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.CenterGradient.Main

/-! The gradient of the remainder with the factor `1/(1+t)`. Expansion paper, Section 6.4, Steps 3 and 4. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {U : Set (Point d)} {A : Coeff d m} {ν : Point d}

/-- The equation `D · A(y)(D Z + X) = -Y` at positive depth. Expansion paper, (6.12). -/
public structure Remainder (A : Coeff d m) (ν : Point d) (U : Set (Point d)) (Z : LayerField d m)
    (X : Fin d → LayerField d m) (Y : LayerField d m) : Prop where
  smooth : ContDiffOn ℝ ∞ Z (slab U)
  smooth_source : ∀ j, ContDiffOn ℝ ∞ (X j) (slab U)
  smooth_zero : ContDiffOn ℝ ∞ Y (slab U)
  equation : ∀ z ∈ slab U, 0 < z.2.2 →
    ∑ i, frozenD ν i (fun z => act (A z.2.1) (fun j => frozenD ν j Z z + X j z) i) z = -Y z

private theorem smooth_coeff (hA : SmoothCoefficients A) (i j α β) :
    ContDiffOn ℝ ∞ (fun z : Point d × Point d × ℝ => A z.2.1 i j α β) (slab U) :=
  ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn

/-- The coefficient acts linearly. -/
private def actL (T : Tensor d m) (i j : Fin d) : Value m →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vec fun α => ∑ β, T i j α β * v β
      map_add' := fun v w => by
        ext α
        simp [vec, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext α
        simp only [vec, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring }

private theorem act_eq_sum (T : Tensor d m) (G : Fin d → Value m) (i : Fin d) :
    act T G i = ∑ j, actL T i j (G j) := by
  ext α
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- A derivative without phase component passes the coefficient. -/
private theorem dir_act (hU : IsOpen U) (hA : SmoothCoefficients A) {H : Fin d → LayerField d m}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (slab U)) (v : Point d × Point d × ℝ) (hv : v.2.1 = 0) (i : Fin d) :
    EqOn (fun z => fderiv ℝ (fun z => act (A z.2.1) (fun j => H j z) i) z v)
      (fun z => act (A z.2.1) (fun j => fderiv ℝ (H j) z v) i) (slab U) := by
  intro z hz
  have hO := isOpen_slab hU
  have hd : ∀ {f : LayerField d m}, ContDiffOn ℝ ∞ f (slab U) →
      HasDerivAt (fun s : ℝ => f (z + s • v)) (fderiv ℝ f z v) 0 := by
    intro f hf
    have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h2 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h1 := hd (contDiffOn_act (B := fun z : Point d × Point d × ℝ => A z.2.1) (smooth_coeff hA) hH i)
  have h2 : HasDerivAt (fun s : ℝ => act (A (z + s • v).2.1) (fun j => H j (z + s • v)) i)
      (∑ j, actL (A z.2.1) i j (fderiv ℝ (H j) z v)) 0 := by
    have e : (fun s : ℝ => act (A (z + s • v).2.1) (fun j => H j (z + s • v)) i) =
        fun s => ∑ j, actL (A z.2.1) i j (H j (z + s • v)) := by
      funext s
      rw [act_eq_sum]
      simp [hv]
    rw [e]
    exact HasDerivAt.fun_sum fun j _ => (actL (A z.2.1) i j).hasFDerivAt.comp_hasDerivAt 0 (hd (hH j))
  exact (h1.unique h2).trans (act_eq_sum _ _ _).symm

private theorem isOpen_pos (hU : IsOpen U) : IsOpen (slab U ∩ {z | 0 < z.2.2}) :=
  (isOpen_slab hU).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

/-- The equation holds for the derivatives in the slow variable and in the depth. -/
private theorem Remainder.dir (hU : IsOpen U) (hA : SmoothCoefficients A) {Z : LayerField d m}
    {X : Fin d → LayerField d m} {Y : LayerField d m} (h : Remainder A ν U Z X Y) (v : Point d × Point d × ℝ)
    (hv : v.2.1 = 0) : Remainder A ν U (fun z => fderiv ℝ Z z v) (fun j z => fderiv ℝ (X j) z v)
      (fun z => fderiv ℝ Y z v) := by
  have hO := isOpen_slab hU
  have hO' := isOpen_pos hU
  have hsub : slab U ∩ {z | 0 < z.2.2} ⊆ slab U := inter_subset_left
  refine ⟨contDiffOn_dir hO h.smooth v, fun j => contDiffOn_dir hO (h.smooth_source j) v,
    contDiffOn_dir hO h.smooth_zero v, fun z hz ht => ?_⟩
  let H : Fin d → LayerField d m := fun j z => frozenD ν j Z z + X j z
  have hH : ∀ j, ContDiffOn ℝ ∞ (H j) (slab U) := fun j => (contDiffOn_dir hO h.smooth _).add (h.smooth_source j)
  let F : Fin d → LayerField d m := fun i z => act (A z.2.1) (fun j => H j z) i
  have hF : ∀ i, ContDiffOn ℝ ∞ (F i) (slab U) := fun i => contDiffOn_act (smooth_coeff hA) hH i
  have hFv : ∀ i, EqOn (fun z => act (A z.2.1)
      (fun j => frozenD ν j (fun z => fderiv ℝ Z z v) z + fderiv ℝ (X j) z v) i) (fun z => fderiv ℝ (F i) z v)
      (slab U) := by
    intro i x hx
    refine Eq.trans ?_ (dir_act hU hA hH v hv i hx).symm
    have : ∀ j, frozenD ν j (fun z => fderiv ℝ Z z v) x + fderiv ℝ (X j) x v = fderiv ℝ (H j) x v := by
      intro j
      have h1 := (((contDiffOn_dir hO h.smooth (0, basis j, -ν j)).contDiffAt
        (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have h2 := (((h.smooth_source j).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have h3 : fderiv ℝ (H j) x = _ := (h1.fun_add h2).fderiv
      rw [h3]
      change fderiv ℝ (fun z => fderiv ℝ Z z v) x (0, basis j, -ν j) + _ = _
      rw [show fderiv ℝ (fun z => fderiv ℝ Z z v) x (0, basis j, -ν j) = _ from dir_comm hO h.smooth v _ hx]
      rfl
    simp only [this]
  have h1 : ∑ i, frozenD ν i (fun z => act (A z.2.1)
      (fun j => frozenD ν j (fun z => fderiv ℝ Z z v) z + fderiv ℝ (X j) z v) i) z =
      ∑ i, fderiv ℝ (fun x => frozenD ν i (F i) x) z v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := dir_congr hO (hFv i) (0, basis i, -ν i) hz
    change fderiv ℝ (fun z => act (A z.2.1) _ i) z (0, basis i, -ν i) = _
    exact h2.trans (dir_comm hO (hF i) v _ hz)
  have h2 : fderiv ℝ (fun x => ∑ i, frozenD ν i (F i) x) z v = ∑ i, fderiv ℝ (fun x => frozenD ν i (F i) x) z v := by
    have h3 := (HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (((contDiffOn_dir hO (hF i) (0, basis i, -ν i)).contDiffAt
        (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => ∑ i, fderiv ℝ (F i) x (0, basis i, -ν i)) z v = _
    rw [h3, sum_apply]
    rfl
  have h4 : EqOn (fun x => ∑ i, frozenD ν i (F i) x) (fun x => -Y x) (slab U ∩ {z | 0 < z.2.2}) :=
    fun x hx => h.equation x hx.1 hx.2
  have h5 := dir_congr hO' h4 v (show z ∈ slab U ∩ {z | 0 < z.2.2} from ⟨hz, ht⟩)
  simp only at h5
  rw [h1, ← h2, h5, fderiv_fun_neg]
  rfl

private theorem Remainder.word (hU : IsOpen U) (hA : SmoothCoefficients A) {Z : LayerField d m}
    {X : Fin d → LayerField d m} {Y : LayerField d m} (h : Remainder A ν U Z X Y)
    (w : List (Point d × Point d × ℝ)) (hw : ∀ v ∈ w, v.2.1 = 0) :
    Remainder A ν U (word w Z) (fun j => word w (X j)) (word w Y) := by
  induction w with
  | nil => exact h
  | cons v w ih =>
    exact (ih fun u hu => hw u (List.mem_cons_of_mem _ hu)).dir hU hA v (hw v List.mem_cons_self)

/-! ## The physical variable -/

/-- The linear part of the map `x ↦ (p, y + x, t - ν · x)`. Expansion paper, (4.8). -/
private def line (ν : Point d) : Point d →L[ℝ] Point d × Point d × ℝ :=
  (0 : Point d →L[ℝ] Point d).prod ((ContinuousLinearMap.id ℝ (Point d)).prod (-innerSL ℝ ν))

private theorem line_apply (ν x : Point d) : line ν x = (0, x, -inner ℝ ν x) := rfl

private theorem add_line (ν : Point d) (z : Point d × Point d × ℝ) (x : Point d) :
    z + line ν x = (z.1, z.2.1 + x, z.2.2 - inner ℝ ν x) := by
  rw [line_apply]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp [sub_eq_add_neg]))

private theorem line_basis (ν : Point d) (i : Fin d) : line ν (basis i) = (0, basis i, -ν i) := by
  rw [line_apply, inner_basis]

private theorem add_line_mem {z : Point d × Point d × ℝ} (hz : z ∈ slab U) (x : Point d) : z + line ν x ∈ slab U := by
  rw [add_line]
  exact mem_slab.2 (mem_slab.1 hz)

private theorem smooth_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × Point d × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (slab U)) {z : Point d × Point d × ℝ} (hz : z ∈ slab U) :
    ContDiff ℝ ∞ fun x => f (z + line ν x) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.add (line ν).contDiff).contDiffOn fun x _ => add_line_mem hz x

private theorem derivCoord_line (hU : IsOpen U) {f : LayerField d m} (hf : ContDiffOn ℝ ∞ f (slab U))
    {z : Point d × Point d × ℝ} (hz : z ∈ slab U) (i : Fin d) (x : Point d) :
    derivCoord i (fun x => f (z + line ν x)) x = frozenD ν i f (z + line ν x) := by
  have hd := ((hf.contDiffAt ((isOpen_slab hU).mem_nhds (add_line_mem (ν := ν) hz x))).differentiableAt
    (by simp)).hasFDerivAt
  have h1 := (hd.comp x ((line ν).hasFDerivAt.const_add z)).fderiv
  unfold derivCoord frozenD
  change fderiv ℝ (f ∘ fun x => z + line ν x) x (basis i) = _
  rw [h1, ← line_basis]
  rfl

private theorem jets_line {f : LayerField d m} (z : Point d × Point d × ℝ) (n : ℕ) (x : Point d) :
    iteratedFDeriv ℝ n (fun x => f (z + line ν x)) x =
      iteratedFDeriv ℝ n (fun x' => f (z + line ν x + line ν x')) 0 := by
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x => f (z + line ν x)) n x 0
  rw [add_zero] at h
  rw [← h]
  simp only [map_add, add_assoc]

private theorem equation_line (hU : IsOpen U) (hA : SmoothCoefficients A) {Z : LayerField d m}
    {X : Fin d → LayerField d m} {Y : LayerField d m} (h : Remainder A ν U Z X Y) {z : Point d × Point d × ℝ}
    (hz : z ∈ slab U) (x : Point d) (hx : 0 < (z + line ν x).2.2) :
    ∑ i, derivCoord i (fun x => act (A (x + z.2.1))
      (fun j => derivCoord j (fun x => Z (z + line ν x)) x + X j (z + line ν x)) i) x = -Y (z + line ν x) := by
  rw [← h.equation _ (add_line_mem hz x) hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hF : ContDiffOn ℝ ∞ (fun z => act (A z.2.1) (fun j => frozenD ν j Z z + X j z) i) (slab U) :=
    contDiffOn_act (smooth_coeff hA)
      (fun j => (contDiffOn_dir (isOpen_slab hU) h.smooth _).add (h.smooth_source j)) i
  rw [← derivCoord_line hU hF hz i x]
  congr 1
  funext x
  have e : (z + line ν x).2.1 = x + z.2.1 := by rw [add_line]; exact add_comm _ _
  simp only [derivCoord_line hU h.smooth hz, e]

/-- Bounds for the remainder and the source of the equation, for one function. -/
private structure Sizes (ν : Point d) (U : Set (Point d)) (T : ℝ) (M k : ℕ) (K : ℝ) (Z : LayerField d m)
    (X : Fin d → LayerField d m) (Y : LayerField d m) : Prop where
  value : ∀ z ∈ depthSet U, ‖Z z‖ ≤ K * T * layerWeight T M z.2.2
  source : ∀ z ∈ depthSet U, ∀ j, ∀ n ≤ k,
    ‖iteratedFDeriv ℝ n (fun x => X j (z + line ν x)) 0‖ ≤ K * layerWeight T (M + 3) z.2.2
  source_grad : ∀ z ∈ depthSet U, ∀ j l, ‖frozenD ν l (X j) z‖ ≤ K * layerWeight T (M + 3) z.2.2 / (1 + z.2.2)
  zero : ∀ z ∈ depthSet U, ∀ n ≤ k,
    ‖iteratedFDeriv ℝ n (fun x => Y (z + line ν x)) 0‖ ≤ K * layerWeight T (M + 3) z.2.2 / (1 + z.2.2)

private theorem abs_inner_le (hν : ‖ν‖ = 1) (x : Point d) : |inner ℝ ν x| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm ν x
  rwa [hν, one_mul] at this

/-- The step from the depth `t` to a depth of at least `t/2`. -/
private theorem shift_bound {T t s K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (N : ℕ) (ht : 0 ≤ t) (hs : t / 2 ≤ s) :
    K * layerWeight T N s ≤ 2 ^ N * K * layerWeight T N t ∧
      K * layerWeight T N s / (1 + s) ≤ 2 ^ (N + 1) * K * layerWeight T N t / (1 + t) := by
  have h1 := weight_half hT N ht hs
  have hw := (weight_pos hT N ht).le
  have h2 : K * layerWeight T N s ≤ 2 ^ N * K * layerWeight T N t := by
    refine (mul_le_mul_of_nonneg_left h1 hK).trans (le_of_eq (by ring))
  refine ⟨h2, ?_⟩
  have h3 : 0 < 1 + s := by linarith
  have h4 : 0 < 1 + t := by linarith
  rw [div_le_div_iff₀ h3 h4]
  have h5 : 1 + t ≤ 2 * (1 + s) := by linarith
  have h6 : 0 ≤ 2 ^ N * K * layerWeight T N t := by positivity
  calc K * layerWeight T N s * (1 + t) ≤ 2 ^ N * K * layerWeight T N t * (2 * (1 + s)) :=
        mul_le_mul h2 h5 h4.le h6
    _ = 2 ^ (N + 1) * K * layerWeight T N t * (1 + s) := by ring

/-- The gradient at depth at least 16. Expansion paper, Section 6.4, Step 4. -/
private theorem large_depth (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (M : ℕ) : ∃ k : ℕ, ∀ M₀ : ℝ,
    0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ∀ U : Set (Point d), IsOpen U →
    ∀ (Z : LayerField d m) (X : Fin d → LayerField d m) (Y : LayerField d m) (K : ℝ), 0 ≤ K →
      Remainder A ν U Z X Y → Sizes ν U T M k K Z X Y → ∀ z ∈ depthSet U, 16 ≤ z.2.2 → ∀ i,
      ‖frozenD ν i Z z‖ ≤ C * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2) := by
  obtain ⟨k, hk⟩ := Expansion.CenterGradient.proof (d := d) hd
  refine ⟨k, fun M₀ hM₀ => ?_⟩
  obtain ⟨C, hC, hcenter⟩ := hk (m := m) ell hell M₀ hM₀
  refine ⟨C * (8 * 2 ^ M + d + (d + 1) * 2 ^ (M + 4) + 2 ^ (M + 4)), by positivity, ?_⟩
  intro A hE hA hAb ν T hν hT U hU Z X Y K hK hR hS z hz ht i
  have hT0 : 0 < T := by linarith
  have hzO : z ∈ slab U := depthSet_subset_slab hz
  set t := z.2.2 with htdef
  have ht0 : 0 ≤ t := hz.2
  let s := t / 4
  have hs4 : 4 ≤ s := by dsimp only [s]; linarith
  -- points of the ball
  have hpt : ∀ x ∈ Metric.closedBall (0 : Point d) s, z + line ν x ∈ depthSet U ∧ t / 2 ≤ (z + line ν x).2.2 := by
    intro x hx
    have h1 := (abs_le.1 (abs_inner_le hν x)).2
    have h2 := mem_closedBall_zero_iff.1 hx
    have h3 : t / 2 ≤ (z + line ν x).2.2 := by
      rw [add_line]
      change t / 2 ≤ t - inner ℝ ν x
      dsimp only [s] at h2
      linarith
    refine ⟨⟨mem_slab.1 (add_line_mem hzO x), ?_⟩, h3⟩
    linarith
  set w0 := layerWeight T M t with hw0
  set w3 := layerWeight T (M + 3) t with hw3
  have hw0p : 0 < w0 := weight_pos hT M ht0
  have hw3p : 0 < w3 := weight_pos hT (M + 3) ht0
  have hall (f : LayerField d m) (hf : ContDiffOn ℝ ∞ f (slab U)) (S : Set (Point d)) :
      SmoothNear S fun x => f (z + line ν x) :=
    ⟨univ, isOpen_univ, subset_univ _, (smooth_line hf hzO).contDiffOn⟩
  have h1t : 0 < 1 + t := by linarith
  let N := (d + 1) * (2 ^ (M + 4) * K * w3 / (1 + t))
  have hN0 : 0 ≤ 2 ^ (M + 4) * K * w3 / (1 + t) := by positivity
  let N' := 2 ^ (M + 4) * K * w3
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hball : ∀ x ∈ Metric.ball (0 : Point d) 2, x ∈ Metric.closedBall (0 : Point d) s := fun x hx =>
    mem_closedBall_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hx])
  have hbound := hcenter A hE hA hAb s z.2.1 hs4 (fun x => Z (z + line ν x)) (fun j x => X j (z + line ν x))
    (fun x => Y (z + line ν x)) (2 ^ M * (K * T) * w0) N N' (hall Z hR.smooth _)
    (fun j => hall (X j) (hR.smooth_source j) _) (hall Y hR.smooth_zero _)
    (fun x hx => equation_line hU hA hR hzO x (by
      have := (hpt x (Metric.ball_subset_closedBall hx)).2
      linarith))
    (fun x hx => by
      obtain ⟨hmem, hdep⟩ := hpt x hx
      refine ⟨(hS.value _ hmem).trans (shift_bound hT (by positivity) M ht0 hdep).1, ?_, fun j => ?_⟩
      · have h1 := hS.zero _ hmem 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero, map_zero, add_zero] at h1
        refine (h1.trans (shift_bound hT hK (M + 3) ht0 hdep).2).trans ?_
        exact le_mul_of_one_le_left hN0 (by linarith)
      · refine (norm_fderiv_le_coord _ x hN0 fun l => ?_).trans
          (mul_le_mul_of_nonneg_right (by linarith) hN0)
        rw [derivCoord_line hU (hR.smooth_source j) hzO]
        exact (hS.source_grad _ hmem j l).trans (shift_bound hT hK (M + 3) ht0 hdep).2)
    (fun n hn x hx => by
      obtain ⟨hmem, hdep⟩ := hpt x (hball x hx)
      have hp : (2 : ℝ) ^ (M + 3) * K * w3 ≤ N' := by
        have : (2 : ℝ) ^ (M + 3) ≤ 2 ^ (M + 4) := pow_le_pow_right₀ one_le_two (by omega)
        dsimp only [N']
        gcongr
      constructor
      · rw [jets_line]
        refine (hS.zero _ hmem n hn).trans ?_
        have h2 := hmem.2
        refine (div_le_self (mul_nonneg hK (weight_pos hT _ h2).le) (by linarith)).trans ?_
        exact (shift_bound hT hK (M + 3) ht0 hdep).1.trans hp
      · intro j
        rw [jets_line]
        exact ((hS.source _ hmem j n hn).trans (shift_bound hT hK (M + 3) ht0 hdep).1).trans hp) i
  have hleft := derivCoord_line (ν := ν) hU hR.smooth hzO i 0
  rw [map_zero, add_zero] at hleft
  rw [hleft] at hbound
  refine hbound.trans ?_
  -- the four terms
  have hwT : K * w3 ≤ K * T * w0 / (1 + t) := by
    have h1 : w3 / T ≤ w0 / (1 + t) :=
      (div_le_div_of_nonneg_right (weight_mono_order hT ht0 (by omega)) hT0.le).trans (weight_div hT M ht0)
    calc K * w3 = K * T * (w3 / T) := by field_simp
      _ ≤ K * T * (w0 / (1 + t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * T * w0 / (1 + t) := by ring
  set Q := K * T * w0 / (1 + t) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have t1 : 2 ^ M * (K * T) * w0 / s ≤ 8 * 2 ^ M * Q := by
    have h1 : (1 : ℝ) / s ≤ 8 / (1 + t) := by
      rw [div_le_div_iff₀ (by linarith) h1t]
      dsimp only [s]
      linarith
    calc 2 ^ M * (K * T) * w0 / s = 2 ^ M * (K * T) * w0 * (1 / s) := by ring
      _ ≤ 2 ^ M * (K * T) * w0 * (8 / (1 + t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * 2 ^ M * Q := by rw [hQ]; ring
  have t2 : ∑ j, ‖X j (z + line ν 0)‖ ≤ d * Q := by
    refine (Finset.sum_le_card_nsmul _ _ Q fun j _ => ?_).trans (by simp)
    have h1 := hS.source z hz j 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h1
    exact h1.trans hwT
  have t3 : s * N ≤ (d + 1) * 2 ^ (M + 4) * Q := by
    have h1 : s / (1 + t) ≤ 1 := by
      rw [div_le_one h1t]
      dsimp only [s]
      linarith
    calc s * N = (d + 1) * 2 ^ (M + 4) * (K * w3) * (s / (1 + t)) := by dsimp only [N]; ring
      _ ≤ (d + 1) * 2 ^ (M + 4) * (K * w3) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (d + 1) * 2 ^ (M + 4) * Q := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hwT (by positivity)
  have t4 : N' ≤ 2 ^ (M + 4) * Q := by
    calc N' = 2 ^ (M + 4) * (K * w3) := by dsimp only [N']; ring
      _ ≤ 2 ^ (M + 4) * Q := mul_le_mul_of_nonneg_left hwT (by positivity)
  calc C * (2 ^ M * (K * T) * w0 / s + ∑ j, ‖X j (z + line ν 0)‖ + s * N + N')
      ≤ C * (8 * 2 ^ M * Q + d * Q + (d + 1) * 2 ^ (M + 4) * Q + 2 ^ (M + 4) * Q) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        linarith
    _ = C * (8 * 2 ^ M + d + (d + 1) * 2 ^ (M + 4) + 2 ^ (M + 4)) * (K * T) * w0 / (1 + t) := by
        rw [hQ]; ring

/-- All derivatives along the physical variable at depth at least 32. -/
private theorem large_depth_jets (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (r M : ℕ) : ∃ k : ℕ, ∀ M₀ : ℝ,
    0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ∀ U : Set (Point d), IsOpen U →
    ∀ (Z : LayerField d m) (X : Fin d → LayerField d m) (Y : LayerField d m) (K : ℝ), 0 ≤ K →
      Remainder A ν U Z X Y → Sizes ν U T M k K Z X Y → ∀ z ∈ depthSet U, 32 ≤ z.2.2 → ∀ i, ∀ n ≤ r,
      ‖iteratedFDeriv ℝ n (fun x => frozenD ν i Z (z + line ν x)) 0‖ ≤
        C * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2) := by
  obtain ⟨k₁, h₁⟩ := large_depth d m ell hd hell M
  obtain ⟨k₂, h₂⟩ := interior_jets d m ell hd hell r
  refine ⟨k₁ + k₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨C₁, hC₁, hgrad⟩ := h₁ M₀ hM₀
  obtain ⟨C₂, hC₂, hjets⟩ := h₂ M₀ hM₀
  refine ⟨C₂ * (2 ^ (M + 1) * C₁ + 2 ^ (M + 4)), by positivity, ?_⟩
  intro A hE hA hAb ν T hν hT U hU Z X Y K hK hR hS z hz ht i n hn
  have hT0 : 0 < T := by linarith
  have hzO : z ∈ slab U := depthSet_subset_slab hz
  have hS₁ : Sizes ν U T M k₁ K Z X Y :=
    ⟨hS.value, fun z hz j n hn => hS.source z hz j n (by omega), hS.source_grad,
      fun z hz n hn => hS.zero z hz n (by omega)⟩
  set t := z.2.2 with htdef
  have ht0 : 0 ≤ t := hz.2
  have h1t : 0 < 1 + t := by linarith
  have hpt : ∀ x ∈ Metric.ball (0 : Point d) 1, z + line ν x ∈ depthSet U ∧ t / 2 ≤ (z + line ν x).2.2 := by
    intro x hx
    have h1 := (abs_le.1 (abs_inner_le hν x)).2
    have h2 := mem_ball_zero_iff.1 hx
    have h3 : t / 2 ≤ (z + line ν x).2.2 := by
      rw [add_line]
      change t / 2 ≤ t - inner ℝ ν x
      linarith
    refine ⟨⟨mem_slab.1 (add_line_mem hzO x), ?_⟩, h3⟩
    linarith
  have hall (f : LayerField d m) (hf : ContDiffOn ℝ ∞ f (slab U)) (S : Set (Point d)) :
      SmoothNear S fun x => f (z + line ν x) :=
    ⟨univ, isOpen_univ, subset_univ _, (smooth_line hf hzO).contDiffOn⟩
  set w0 := layerWeight T M t with hw0
  set w3 := layerWeight T (M + 3) t with hw3
  have hw0p : 0 < w0 := weight_pos hT M ht0
  have hw3p : 0 < w3 := weight_pos hT (M + 3) ht0
  have hCKT : 0 ≤ C₁ * (K * T) := by positivity
  have h := hjets A hE hA (fun j hj => hAb j (by omega)) z.2.1 (fun x => Z (z + line ν x))
    (fun j x => X j (z + line ν x)) (fun x => Y (z + line ν x))
    (2 ^ (M + 1) * (C₁ * (K * T)) * w0 / (1 + t)) (2 ^ (M + 3) * K * w3) (hall Z hR.smooth _)
    (fun j => hall (X j) (hR.smooth_source j) _) (hall Y hR.smooth_zero _)
    (fun x hx => equation_line hU hA hR hzO x (by linarith [(hpt x hx).2]))
    (fun x hx j => by
      obtain ⟨hmem, hdep⟩ := hpt x hx
      rw [derivCoord_line hU hR.smooth hzO]
      exact (hgrad A hE hA (fun j hj => hAb j (by omega)) ν T hν hT U hU Z X Y K hK hR hS₁ _ hmem
        (by linarith) j).trans (shift_bound hT hCKT M ht0 hdep).2)
    (fun n hn x hx => by
      obtain ⟨hmem, hdep⟩ := hpt x hx
      constructor
      · rw [jets_line]
        refine (hS.zero _ hmem n (by omega)).trans ?_
        have h2 := hmem.2
        refine (div_le_self (mul_nonneg hK (weight_pos hT _ h2).le) (by linarith)).trans ?_
        exact (shift_bound hT hK (M + 3) ht0 hdep).1
      · intro j
        rw [jets_line]
        exact (hS.source _ hmem j n (by omega)).trans (shift_bound hT hK (M + 3) ht0 hdep).1)
    (n + 1) (by omega) (by omega)
  have he : (fun x => frozenD ν i Z (z + line ν x)) = derivCoord i fun x => Z (z + line ν x) :=
    funext fun x => (derivCoord_line hU hR.smooth hzO i x).symm
  rw [he]
  refine (CenterGradient.norm_iteratedFDeriv_derivCoord (smooth_line hR.smooth hzO).contDiffAt i n).trans
    (h.trans ?_)
  have hwT : K * w3 ≤ K * T * w0 / (1 + t) := by
    have h1 : w3 / T ≤ w0 / (1 + t) :=
      (div_le_div_of_nonneg_right (weight_mono_order hT ht0 (by omega)) hT0.le).trans (weight_div hT M ht0)
    calc K * w3 = K * T * (w3 / T) := by field_simp
      _ ≤ K * T * (w0 / (1 + t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * T * w0 / (1 + t) := by ring
  have h5 : (2 : ℝ) ^ (M + 3) * K * w3 ≤ 2 ^ (M + 4) * (K * T * w0 / (1 + t)) := by
    have h6 : (2 : ℝ) ^ (M + 3) ≤ 2 ^ (M + 4) := pow_le_pow_right₀ one_le_two (by omega)
    rw [mul_assoc]
    exact mul_le_mul h6 hwT (by positivity) (by positivity)
  calc C₂ * (2 ^ (M + 1) * (C₁ * (K * T)) * w0 / (1 + t) + 2 ^ (M + 3) * K * w3)
      ≤ C₂ * (2 ^ (M + 1) * (C₁ * (K * T)) * w0 / (1 + t) + 2 ^ (M + 4) * (K * T * w0 / (1 + t))) := by gcongr
    _ = C₂ * (2 ^ (M + 1) * C₁ + 2 ^ (M + 4)) * (K * T) * w0 / (1 + t) := by ring

/-! ## All variables -/

/-- The directions which commute with the operator: slow directions and the depth. -/
private def param (lam : ℝ) : Option (Fin d) → Point d × Point d × ℝ
  | none => (0, 0, 1)
  | some l => slow lam l

private def paramUnit : Option (Fin d) → Point d × Point d × ℝ
  | none => (0, 0, 1)
  | some l => (basis l, 0)

private theorem param_eq (lam : ℝ) (o : Option (Fin d)) :
    param lam o = slowScale d (Point d × ℝ) lam (paramUnit o) := by
  cases o <;> simp [param, paramUnit, slowScale, slow]

private theorem norm_paramUnit (o : Option (Fin d)) : ‖(paramUnit o : Point d × Point d × ℝ)‖ ≤ 1 := by
  cases o <;> simp [paramUnit, Prod.norm_def, norm_basis]

private theorem param_phase (lam : ℝ) (o : Option (Fin d)) : (param lam o : Point d × Point d × ℝ).2.1 = 0 := by
  cases o <;> simp [param, slow]

private theorem jet_param (hU : IsOpen U) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U)) {lam : ℝ} {r : ℕ}
    {B : Point d × Point d × ℝ → ℝ} (w : List (Option (Fin d)))
    (h : JetBound (slowScale d (Point d × ℝ) lam) (r + w.length) (depthSet U) B f) :
    JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) B (word (w.map (param lam)) f) := by
  have hm : w.map (param lam) = (w.map paramUnit).map (slowScale d (Point d × ℝ) lam) := by
    rw [List.map_map]
    exact List.map_congr_left fun o _ => param_eq lam o
  rw [hm]
  refine jet_word (isOpen_slab hU) depthSet_subset_slab hf _ (fun v hv => ?_) (by rwa [List.length_map])
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 hv
  exact norm_paramUnit o

private theorem norm_line_le (hν : ‖ν‖ = 1) : ‖line ν‖ ≤ 1 := by
  refine (line ν).opNorm_le_bound zero_le_one fun x => ?_
  rw [line_apply, one_mul]
  refine norm_prod_le_iff.2 ⟨by simp, norm_prod_le_iff.2 ⟨le_rfl, ?_⟩⟩
  rw [norm_neg]
  exact abs_inner_le hν x

private theorem scale_line (lam : ℝ) (x : Point d) : slowScale d (Point d × ℝ) lam (line ν x) = line ν x := by
  simp [line_apply, slowScale]

private theorem jet_along (hU : IsOpen U) (hν : ‖ν‖ = 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U)) {lam : ℝ} {r : ℕ}
    {B : Point d × Point d × ℝ → ℝ} (h : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) B f)
    {z : Point d × Point d × ℝ} (hz : z ∈ depthSet U) {n : ℕ} (hn : n ≤ r) :
    ‖iteratedFDeriv ℝ n (fun x => f (z + line ν x)) 0‖ ≤ B z := by
  have := jet_line h (line ν) (norm_line_le hν) hz
    (hf.contDiffAt ((isOpen_slab hU).mem_nhds (depthSet_subset_slab hz))) hn
  simpa only [scale_line] using this

/-- The gradient of the remainder in all norms. Expansion paper, Section 6.4, Steps 3 and 4. -/
public theorem gradient_bound (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (r M : ℕ) : ∃ k : ℕ, ∀ M₀ : ℝ,
    0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ∀ U : Set (Point d), IsOpen U →
    ∀ (Z : LayerField d m) (X : Fin d → LayerField d m) (Y : LayerField d m) (lam K : ℝ), 0 ≤ K →
      Remainder A ν U Z X Y →
      JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U) (fun z => K * T * layerWeight T M z.2.2) Z →
      (∀ j, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
        (fun z => K * layerWeight T (M + 3) z.2.2) (X j)) →
      (∀ j l, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
        (fun z => K * layerWeight T (M + 3) z.2.2 / (1 + z.2.2)) (frozenD ν l (X j))) →
      JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U)
        (fun z => K * layerWeight T (M + 3) z.2.2 / (1 + z.2.2)) Y →
      ∀ i, JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
        (fun z => C * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2)) (frozenD ν i Z) := by
  classical
  obtain ⟨k, hk⟩ := large_depth_jets d m ell hd hell r M
  refine ⟨k + r + 1, fun M₀ hM₀ => ?_⟩
  obtain ⟨C, hC, hlarge⟩ := hk M₀ hM₀
  set Kd := (JetBound.basisConstant (allBasis d) * (1 + Fintype.card (Option (Fin d)))) ^ r with hKd
  have hKd0 : 0 < Kd := by
    have h0 : 0 < JetBound.basisConstant (allBasis d) := zero_lt_one.trans_le (JetBound.one_le_basisConstant _)
    positivity
  refine ⟨33 + Kd * C, by positivity, ?_⟩
  intro A hE hA hAb ν T hν hT U hU Z X Y lam K hK hR hZ hX hDX hY i
  have hT0 : 0 < T := by linarith
  have hO := isOpen_slab hU
  have hKT : 0 ≤ K * T := by positivity
  -- bounded depth
  have hsmall : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) (fun z => K * T * layerWeight T M z.2.2)
      (frozenD ν i Z) := by
    have h1 := (hZ.of_le (show r + 1 ≤ k + r + 1 by omega)).fderiv_apply
      (smoothNear_of_open hO depthSet_subset_slab hR.smooth) (line ν (basis i))
    rw [scale_line, line_basis] at h1
    refine h1.mono fun z hz => mul_le_of_le_one_left ?_ ?_
    · exact mul_nonneg hKT (weight_pos hT M hz.2).le
    · rw [← line_basis]
      exact ((line ν).le_opNorm _).trans (by rw [norm_basis, mul_one]; exact norm_line_le hν)
  -- large depth
  have hbig : JetBound (slowScale d (Point d × ℝ) lam) r {z | z ∈ depthSet U ∧ 32 ≤ z.2.2}
      (fun z => Kd * (C * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2))) (frozenD ν i Z) := by
    refine jet_of_words (allBasis d) (slowScale d (Point d × ℝ) lam) (line ν) (param lam)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => basis j) fun _ => 0))
      (Sum.elim (fun l o => if o = some l then 1 else 0)
        (Sum.elim (fun j o => if o = none then ν j else 0) fun _ o => if o = none then 1 else 0))
      ?_ ?_ ?_ hO (fun z hz => depthSet_subset_slab hz.1) r _ (contDiffOn_dir hO hR.smooth _) ?_
    · rintro (l | j | u) <;> simp [norm_basis]
    · rintro (l | j | u) o
      · by_cases ho : o = some l <;> simp [ho]
      · have hj : |ν j| ≤ 1 := by
          rw [← hν]
          exact PiLp.norm_apply_le ν j
        by_cases ho : o = none <;> simp [ho, hj]
      · by_cases ho : o = none <;> simp [ho]
    · rintro (l | j | u)
      · rw [allBasis_slow]
        simp [slowScale, slow, param]
      · rw [allBasis_phase]
        simp [slowScale, param, line_basis]
      · rw [show u = () from rfl, allBasis_depth]
        simp [slowScale, param]
    · intro w hw z hz n hn
      have hRw := hR.word hU hA (w.map (param lam)) fun v hv => by
        obtain ⟨o, _, rfl⟩ := List.mem_map.1 hv
        exact param_phase lam o
      have hlen : k + w.length ≤ k + r + 1 := by omega
      have hS : Sizes ν U T M k K (word (w.map (param lam)) Z) (fun j => word (w.map (param lam)) (X j))
          (word (w.map (param lam)) Y) := by
        refine ⟨fun z hz => ?_, fun z hz j n hn => ?_, fun z hz j l => ?_, fun z hz n hn => ?_⟩
        · exact (jet_param hU hR.smooth w (hZ.of_le hlen)).norm_apply hz
        · exact jet_along hU hν (contDiffOn_word hO (hR.smooth_source j) _)
            (jet_param hU (hR.smooth_source j) w ((hX j).of_le hlen)) hz hn
        · have h1 := (jet_param hU (contDiffOn_dir hO (hR.smooth_source j) _) w ((hDX j l).of_le hlen)).norm_apply hz
          have h2 := word_dir hO (hR.smooth_source j) (0, basis l, -ν l) (w.map (param lam)) (depthSet_subset_slab hz)
          change ‖word (w.map (param lam)) (fun z => fderiv ℝ (X j) z (0, basis l, -ν l)) z‖ ≤ _ at h1
          rw [h2] at h1
          exact h1
        · exact jet_along hU hν (contDiffOn_word hO hR.smooth_zero _)
            (jet_param hU hR.smooth_zero w (hY.of_le hlen)) hz hn
      have h1 := hlarge A hE hA (fun j hj => hAb j (by omega)) ν T hν hT U hU _ _ _ K hK hRw hS z hz.1 hz.2 i n hn
      have h2 : (fun x => word (w.map (param lam)) (frozenD ν i Z) (z + line ν x)) =
          fun x => frozenD ν i (word (w.map (param lam)) Z) (z + line ν x) := by
        funext x
        exact word_dir hO hR.smooth (0, basis i, -ν i) _ (add_line_mem (depthSet_subset_slab hz.1) x)
      rw [h2]
      exact h1
  intro n hn z hz
  have hz2 : 0 ≤ z.2.2 := hz.2
  have hw : 0 ≤ layerWeight T M z.2.2 := (weight_pos hT M hz2).le
  have h1 : 0 < 1 + z.2.2 := by linarith
  have hQ : 0 ≤ K * T * layerWeight T M z.2.2 / (1 + z.2.2) := by positivity
  have hsplit : (33 + Kd * C) * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2) =
      33 * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) +
        Kd * C * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by ring
  refine le_of_le_of_eq ?_ hsplit.symm
  rcases le_total z.2.2 32 with ht | ht
  · refine (hsmall n hn z hz).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    rw [← mul_div_assoc, le_div_iff₀ h1, mul_comm (33 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · refine (hbig n hn z ⟨hz, ht⟩).trans (le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity)))
    ring

end BoundaryLayers.LayerNext
