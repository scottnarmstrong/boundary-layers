/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.WeightedEnergy
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! NOTE §3; SZ17 L565–605. The imaginary normal frequency does not
contribute to the derivative of the squared modal norm. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

local notation "depthMeasure" => volume.restrict (Ioi (0 : ℝ))

private def contractMap (n : Point d) : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseContract n
      map_add' := by
        intro x y
        ext j
        simp [phaseContract, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext j
        simp [phaseContract, mul_left_comm, Finset.mul_sum] }

private theorem contract_norm (n : Point d) (q : PhaseGrad d m) :
    ‖phaseContract n q‖ ≤ ‖n‖ * ‖q‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ q,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖∑ i : Fin d, (n i : ℂ) * q (i,j)‖^2 ≤ _
  calc
    _ ≤ (∑ i : Fin d, ‖n i‖ * ‖q (i,j)‖)^2 := by
      gcongr
      simpa [norm_mul] using norm_sum_le Finset.univ (fun i : Fin d => (n i : ℂ) * q (i,j))
    _ ≤ _ := by rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) n]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem contract_normal (a b : Point d) (f : PhaseVec (Fin m)) :
    phaseContract a (phaseNormal b f) = (inner ℝ a b : ℂ) • f := by
  ext j
  simp only [phaseContract, phaseNormal, PiLp.toLp_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem contract_grad (a b n : Point d) (f u : PhaseVec (Fin m)) :
    phaseContract a (Complex.I • phaseNormal b f - phaseNormal n u) =
      Complex.I • ((inner ℝ a b : ℂ) • f) - (inner ℝ a n : ℂ) • u := by
  change contractMap a _ = _
  rw [map_sub, map_smul]
  change Complex.I • phaseContract a (phaseNormal b f) - phaseContract a (phaseNormal n u) = _
  rw [contract_normal, contract_normal]

private theorem project_inner_zero (n l : Point d) (hn : ‖n‖ = 1) :
    inner ℝ n (project n l) = 0 := by
  simp [project, inner_sub_right, inner_smul_right, hn]

private theorem project_inner_self (n l : Point d) (hn : ‖n‖ = 1) :
    inner ℝ (project n l) l = ‖project n l‖^2 := by
  calc
    _ = inner ℝ (project n l) (project n l + inner ℝ n l • n) := by rw [project, sub_add_cancel]
    _ = _ := by rw [inner_add_right, real_inner_smul_right, real_inner_comm n (project n l),
      project_inner_zero n l hn, mul_zero, add_zero, real_inner_self_eq_norm_sq]

private theorem smooth_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : SmoothNear (Ici (0 : ℝ)) f) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ f t := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  exact hf.contDiffAt (hU.mem_nhds (hsub ht))

/-- Integrate the derivative of the squared norm. The imaginary scalar term
is the same cancellation as differentiation in the original, unrotated frame. -/
private theorem trace_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {g : ℝ → F} {e : ℝ → ℝ} (hg : SmoothNear (Ici (0 : ℝ)) g)
    {p a : ℝ} (_hp : 0 ≤ p) (he : Integrable (fun t => e t ^ 2) depthMeasure)
    (hb : ∀ t > 0, ‖g t‖ ≤ e t ∧
      ‖deriv g t - (Complex.I * (a : ℂ)) • g t‖ ≤ p * e t) :
    ‖g 0‖^2 ≤ 2 * p * ∫ t, e t ^ 2 ∂depthMeasure := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  let f := fun t => ‖g t‖^2
  let df := fun t => 2 * (inner ℂ (g t) (deriv g t)).re
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt f (df t) t := by
    have h := ((smooth_at hg ht).differentiableAt (by simp)).hasDerivAt.norm_sq
    simpa [f, df, real_inner_eq_re_inner] using h
  have hfm : ContinuousOn f (Ici (0 : ℝ)) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hdfm : ContinuousOn df (Ioi (0 : ℝ)) := by
    intro t ht
    have h := smooth_at hg ht.le
    have h' : ContinuousAt (deriv g) t := by
      exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).continuous.continuousAt.comp
        (h.continuousAt_fderiv (by simp)))
    exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (h.continuousAt.inner h'))).continuousWithinAt
  have hbound (t : ℝ) (ht : 0 < t) : |df t| ≤ 2 * p * e t ^ 2 := by
    have hcancel : (inner ℂ (g t) (deriv g t)).re =
        (inner ℂ (g t) (deriv g t - (Complex.I * (a : ℂ)) • g t)).re := by
      simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    change |2 * (inner ℂ (g t) (deriv g t)).re| ≤ _
    rw [hcancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : 0 ≤ e t := (norm_nonneg _).trans (hb t ht).1
    calc
      _ ≤ 2 * ‖inner ℂ (g t) (deriv g t - (Complex.I * (a : ℂ)) • g t)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ ≤ 2 * (‖g t‖ * ‖deriv g t - (Complex.I * (a : ℂ)) • g t‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (by norm_num)
      _ ≤ 2 * (e t * (p * e t)) := by gcongr; exacts [(hb t ht).1, (hb t ht).2]
      _ = _ := by ring
  have hfint : Integrable f depthMeasure := he.mono'
    ((hfm.mono (Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have h0 : 0 ≤ e t := (norm_nonneg _).trans (hb t ht).1
      simpa only [f, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖g t‖))] using
        pow_le_pow_left₀ (norm_nonneg _) (hb t ht).1 2)
  have hdfint : Integrable df depthMeasure := (he.const_mul (2 * p)).mono'
    (hdfm.aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact hbound t ht)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hD t ht.le) hdfint hfint
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hD hdfint hlim
  have hm := integral_mono_ae hdfint.neg (he.const_mul (2 * p)) (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (neg_le_abs (df t)).trans (hbound t ht))
  change (∫ t, -df t ∂depthMeasure) ≤ ∫ t, (2*p) * e t^2 ∂depthMeasure at hm
  rw [integral_neg, hFTC, integral_const_mul] at hm
  simpa [f] using hm

open TailAux (Arg nearAt nearDirection directionPeriodic sliceSmooth)

-- Slice derivative lemmas from BoundaryLayers/Proofs/Lift/TailEnergy/TailAux.lean.
private theorem cellDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (θ a : Point d) {t : ℝ}
    (ht : 0 ≤ t) :
    fderiv ℝ (fun x => f (x, t)) θ a = fderiv ℝ f (θ, t) (a, 0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x : Point d => (x, t)) L θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  exact congrArg (fun D : Point d →L[ℝ] E => D a)
    (((nearAt hf (z := (θ, t)) ht).differentiableAt (by simp)).hasFDerivAt.comp θ hL).fderiv

private theorem phaseWord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t)
    (w : List (Fin d)) (θ : Point d) :
    cellDerivs w (fun x => f (x, t)) θ =
      iteratedFDeriv ℝ w.length f (θ, t) (fun i => (basis (w.get i), 0)) := by
  induction w generalizing θ with
  | nil => simp [cellDerivs]
  | cons i w ih =>
    let g := fun z : Arg d =>
      iteratedFDeriv ℝ w.length f z (fun j => (basis (w.get j), 0))
    have hg : SmoothNear (cylinder d) g := by
      obtain ⟨U, hU, hsub, h⟩ := hf
      refine ⟨U, hU, hsub, ?_⟩
      intro z hz
      have h' := (h.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
        (i := w.length) (m := ∞) (by simp)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Arg d) E
        (fun j => (basis (w.get j), 0))).contDiff.contDiffAt.comp z h').contDiffWithinAt
    have he : cellDerivs w (fun x => f (x, t)) = fun x => g (x, t) := funext ih
    rw [cellDerivs, derivCoord, he, cellDerivative hg θ _ ht]
    have hd := (nearAt hf (z := (θ, t)) ht).differentiableAt_iteratedFDeriv
      (m := w.length) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    simp only [List.length_cons]
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

private theorem phaseWordBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t)
    (w : List (Fin d)) (θ : Point d) :
    ‖cellDerivs w (fun x => f (x, t)) θ‖ ≤ ‖iteratedFDeriv ℝ w.length f (θ, t)‖ := by
  rw [phaseWord hf ht]
  simpa [Prod.norm_def, basis] using
    (iteratedFDeriv ℝ w.length f (θ, t)).le_opNorm
      (fun i => ((basis (w.get i)), (0 : ℝ)))

-- Coordinate word identities from BoundaryLayers/Proofs/Cell/CellColumns/CellColumns.lean.
private theorem cellDerivs_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) (x : Point d) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (fun j => basis (w.get j)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    simp only [cellDerivs, List.length_cons, derivCoord]
    rw [show cellDerivs w u = (fun y =>
      iteratedFDeriv ℝ w.length u y (fun j => basis (w.get j))) from funext ih]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length u) x :=
      (hu.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).differentiableAt
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    rfl


private theorem cellDerivs_proj {ι : Type} [Fintype ι]
    {u : Point d → Vec ι} (hu : ContDiff ℝ ∞ u) (w : List (Fin d))
    (x : Point d) (a : ι) : cellDerivs w u x a = cellDerivs w (fun y => u y a) x := by
  let p : Vec ι →L[ℝ] ℝ := EuclideanSpace.proj a
  have hp : ContDiff ℝ ∞ (fun y => u y a) := p.contDiff.comp hu
  rw [cellDerivs_eq_iterated hu, cellDerivs_eq_iterated hp]
  have h := p.iteratedFDeriv_comp_left (x := x) hu.contDiffAt
    (i := w.length) (WithTop.coe_le_coe.mpr (le_of_lt (ENat.natCast_lt_top _)))
  exact (congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => Point d) ℝ =>
    f (fun j => basis (w.get j))) h).symm

private def movingGrad (n : Point d) (v : LiftFunction d m) (t : ℝ)
    (y : Point d) : Vec (Fin d × Fin m) :=
  vec fun a => liftDeriv n a.1 v (y + t • n, t) a.2

private theorem row_smooth (n : Point d) (v : LiftFunction d m) (hv : LiftClass n v)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun y => liftDeriv n i v (y,t)) :=
  sliceSmooth (nearDirection hv.1 _) (directionPeriodic hv.1 hv.2.1 _) ht

private theorem movingGrad_smooth (n : Point d) (v : LiftFunction d m) (hv : LiftClass n v)
    {t : ℝ} (ht : 0 ≤ t) : TorusSmooth (movingGrad n v t) := by
  refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
  · rintro ⟨i, α⟩
    exact (EuclideanSpace.proj α).contDiff.comp ((row_smooth n v hv i ht).1.comp
      (contDiff_id.add contDiff_const))
  · intro y k
    ext a
    change liftDeriv n a.1 v (y + lattice k + t • n,t) a.2 =
      liftDeriv n a.1 v (y + t • n,t) a.2
    rw [add_right_comm y]
    exact congrArg (fun x : Value m => x a.2) ((row_smooth n v hv a.1 ht).2 _ k)

private theorem phaseQ_slice (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (t : ℝ) :
    phaseQ A n v t = phaseSlice (actOnGradient A (movingGrad n v t)) := by
  funext k
  apply PiLp.ext
  intro a
  change cellCoeff (fun y => (liftFlux A n v a.1 (y+t • n,t) a.2 : ℂ)) k =
    cellCoeff (fun y => (actOnGradient A (movingGrad n v t) y a : ℂ)) k
  apply congrArg (fun g => cellCoeff g k)
  funext y
  change (↑(∑ j, ∑ β, A ((y+t • n)-t • n) a.1 j a.2 β * liftDeriv n j v (y+t • n,t) β) : ℂ) =
    ↑(∑ j, ∑ β, A y a.1 j a.2 β * liftDeriv n j v (y+t • n,t) β)
  rw [add_sub_cancel_right]

private theorem smooth_flux_slice (A : Coeff d m) (hA : SmoothCoefficients A)
    (n : Point d) (v : LiftFunction d m) (hv : LiftClass n v) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (actOnGradient A (movingGrad n v t)) := by
  have hg := movingGrad_smooth n v hv ht
  refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
  · rintro ⟨i, α⟩
    change ContDiff ℝ ∞ (fun y => ∑ j, ∑ β, A y i j α β * movingGrad n v t y (j,β))
    exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul ((EuclideanSpace.proj (𝕜 := ℝ) (j,β)).contDiff.comp hg.1)
  · intro y k
    ext a
    simp [actOnGradient, hA.1 y k, hg.2 y k]

private theorem gradient_jet_control (hi : PhaseInputSizes.Stmt)
    (n : Point d) (v : LiftFunction d m) (hv : LiftClass n v) (s : ℤ) :
    ∃ B : ℝ → ℝ, MemLp B 2 depthMeasure ∧ ∀ t > 0, phaseNorm s (phaseE n v t) ≤ B t := by
  obtain ⟨r, hr⟩ := hi d s
  obtain ⟨C, hC, hsize⟩ := hr (ι := Fin d × Fin m)
  let S (i : Fin d) (j : Fin (r+1)) (t : ℝ) :=
    sSup (range fun θ => ‖iteratedFDeriv ℝ j.val (liftDeriv n i v) (θ,t)‖)
  have hsup (i : Fin d) (j : Fin (r+1)) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ j.val (liftDeriv n i v) (θ,t)‖ ≤ S i j t := by
    obtain ⟨K, _, hK⟩ := LiftGradSlab.proof d j.val m
    exact le_csSup ⟨_, by rintro _ ⟨y, rfl⟩; exact (hK n v hv).1 i y t ht⟩ (mem_range_self θ)
  have hSmem (i : Fin d) (j : Fin (r+1)) :
      MemLp (fun t => |S i j t|) 2 depthMeasure := by
    obtain ⟨K, _, hK⟩ := LiftGradSlab.proof d j.val m
    have h := ((hK n v hv).2 i).1
    have heq : (fun t => |S i j t|) = fun t => Real.sqrt ((S i j t)^2) := by
      funext t
      rw [Real.sqrt_sq_eq_abs]
    apply (memLp_two_iff_integrable_sq_norm ?_).2
    · simpa only [Real.norm_eq_abs, abs_abs, sq_abs] using h
    · rw [heq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  let B : ℝ → ℝ := fun t => ∑ i, ∑ j : Fin (r+1), |S i j t|
  have hB : MemLp B 2 depthMeasure := by
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hSmem i j
  refine ⟨fun t => C * ((d*m : ℕ) : ℝ) * B t, hB.const_mul _, ?_⟩
  intro t ht
  have hg := movingGrad_smooth n v hv ht.le
  have hjet : CellJetBound r (((d*m : ℕ) : ℝ) * B t) (movingGrad n v t) := by
    intro w hw y
    have hB0 : 0 ≤ B t := by positivity
    have hcoord (a : Fin d × Fin m) : ‖cellDerivs w (movingGrad n v t) y a‖ ≤ B t := by
      rw [cellDerivs_proj hg.1]
      let f := fun θ => liftDeriv n a.1 v (θ,t)
      have hf := (row_smooth n v hv a.1 ht.le).1
      have he : (fun z => movingGrad n v t z a) = fun z => f (z + t • n) a.2 := rfl
      have hfs : ContDiff ℝ ∞ (fun z => f z a.2) := (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp hf
      have hft : ContDiff ℝ ∞ (fun z => f (z + t • n) a.2) :=
        hfs.comp (contDiff_id.add contDiff_const)
      rw [he, cellDerivs_eq_iterated hft, iteratedFDeriv_comp_add_right (f := fun z => f z a.2),
        ← cellDerivs_eq_iterated hfs, ← cellDerivs_proj hf]
      refine (PiLp.norm_apply_le _ _).trans ((phaseWordBound (nearDirection hv.1 _) ht.le w
        (y + t • n)).trans ?_)
      let j : Fin (r+1) := ⟨w.length, by omega⟩
      exact (hsup a.1 j (y + t • n) ht.le).trans ((le_abs_self _).trans
        ((Finset.single_le_sum (fun j _ => abs_nonneg (S a.1 j t)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (S i j t))
            (Finset.mem_univ a.1))))
    have hnrm : ‖cellDerivs w (movingGrad n v t) y‖ ≤
        ∑ a : Fin d × Fin m, ‖cellDerivs w (movingGrad n v t) y a‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    refine hnrm.trans ((Finset.sum_le_sum fun a _ => hcoord a).trans ?_)
    simp
  exact (hsize _ hg).1 _ hjet |>.trans_eq (by ring)

private def normalMap (n : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseNormal n
      map_add' := by
        intro x y
        ext a
        simp [phaseNormal, mul_add]
      map_smul' := by
        intro c x
        ext a
        simp [phaseNormal, mul_left_comm] }

private theorem deriv_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    ContinuousOn (deriv f) (Ici (0 : ℝ)) := by
  intro t ht
  exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).continuous.continuousAt.comp
    ((smooth_at hf ht).continuousAt_fderiv (by simp))).continuousWithinAt

private theorem smooth_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    ContinuousOn f (Ici (0 : ℝ)) :=
  fun _ ht => (smooth_at hf ht).continuousAt.continuousWithinAt

private theorem E_continuous {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hm : PhaseMovingCalculus.Stmt) (hA : SmoothCoefficients A) (hn : ‖n‖ = 1)
    (hv : LiftClass n v) (he : LiftEquation A n v) (k : PhaseMode d) :
    ContinuousOn (fun t => phaseE n v t k) (Ici (0 : ℝ)) := by
  obtain ⟨hU, _, hE, _, _, _⟩ := hm A n v hA hn hv he k
  refine ContinuousOn.congr ?_ (fun t ht => hE t ht)
  exact ((normalMap (phaseFreq k) : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m).continuous.comp_continuousOn
    (smooth_continuous hU)).const_smul Complex.I |>.sub
      ((normalMap n : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m).continuous.comp_continuousOn
        (deriv_continuous hU))

private theorem norm_measurable {F : Type*} [NormedAddCommGroup F]
    {u : ℝ → PhaseMode d → F} (hu : ∀ k, ContinuousOn (fun t => u t k) (Ici (0 : ℝ)))
    (s : ℤ) : AEStronglyMeasurable (fun t => phaseNorm s (u t)) depthMeasure := by
  have h (k : PhaseMode d) : AEMeasurable (fun t => (phaseWeight 1 s k * ‖u t k‖)^2) depthMeasure :=
    (((continuousOn_const.mul (hu k).norm).pow 2).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi |>.aemeasurable
  exact (Real.continuous_sqrt.measurable.comp_aemeasurable (AEMeasurable.tsum h)).aestronglyMeasurable

private theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem weight_succ (s : ℤ) (k : PhaseMode d) :
    phaseWeight 1 (s+1) k = phaseWeight 1 s k * (1 + ‖lattice k‖) := by
  simp only [phaseWeight, one_mul]
  rw [zpow_add₀ (by positivity : 1 + ‖lattice k‖ ≠ 0), zpow_one]

private theorem slice_summable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℤ} {u : PhaseMode d → F} (hx : ∃ x : PhaseSeq d F, PhaseRep 1 s u x) :
    Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2) := by
  obtain ⟨x, hx⟩ := hx
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  unfold PhaseRep at hx
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hx, norm_smul,
    Real.norm_eq_abs, abs_of_pos (weight_pos s _)] using h

private theorem finite_energy_le {F : Type*} [NormedAddCommGroup F]
    {u : PhaseMode d → F} {s : ℤ}
    (hs : Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2)) (J : Finset (PhaseMode d)) :
    ∑ k ∈ J, (phaseWeight 1 s k * ‖u k‖)^2 ≤ (phaseNorm s u)^2 := by
  rw [phaseNorm, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact hs.sum_le_tsum J (fun _ _ => sq_nonneg _)

private theorem mode_integrable {F : Type*} [NormedAddCommGroup F]
    {u : ℝ → PhaseMode d → F} {s : ℤ}
    (hu : ∀ k, ContinuousOn (fun t => u t k) (Ici (0 : ℝ)))
    (hs : ∀ t > 0, Summable (fun k => (phaseWeight 1 s k * ‖u t k‖)^2))
    (he : MemLp (fun t => phaseNorm s (u t)) 2 depthMeasure) (k : PhaseMode d) :
    Integrable (fun t => ‖u t k‖^2) depthMeasure := by
  have hpos := weight_pos s k
  refine (he.integrable_sq.const_mul ((phaseWeight 1 s k)^2)⁻¹).mono'
    (((hu k).norm.pow 2).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have H := finite_energy_le (hs t ht) {k}
  rw [Finset.sum_singleton, mul_pow] at H
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hpos)]
  rwa [mul_comm]

private theorem mode_trace (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d)
    {U : ℝ → PhaseVec (Fin m)} {E : ℝ → PhaseGrad d m}
    (hU : SmoothNear (Ici (0 : ℝ)) U)
    (hE : ∀ t ≥ 0, E t = Complex.I • phaseNormal (phaseFreq k) (U t) -
      phaseNormal n (deriv U t))
    (he : Integrable (fun t => ‖E t‖^2) depthMeasure) :
    ‖phaseP n k • U 0‖^2 ≤ 2 * phaseP n k * ∫ t, ‖E t‖^2 ∂depthMeasure := by
  let p := phaseP n k
  let a := phaseA n k
  let b := project n (phaseFreq k)
  have hpn : 0 ≤ p := norm_nonneg _
  rcases hpn.eq_or_lt with hz | hp
  · change ‖p • U 0‖^2 ≤ 2*p*_
    simp [← hz]
  let g : ℝ → PhaseVec (Fin m) := fun t => (p : ℂ) • U t
  have hg : SmoothNear (Ici (0 : ℝ)) g := by
    obtain ⟨V, hV, hsub, hdiff⟩ := hU
    exact ⟨V, hV, hsub, hdiff.const_smul (p : ℂ)⟩
  have hb (t : ℝ) (ht : 0 < t) :
      ‖g t‖ ≤ ‖E t‖ ∧ ‖deriv g t - (Complex.I * (a : ℂ)) • g t‖ ≤ p * ‖E t‖ := by
    have hnE : phaseContract n (E t) = (Complex.I * (a : ℂ)) • U t - deriv U t := by
      rw [hE t ht.le, contract_grad, real_inner_self_eq_norm_sq, hn]
      simp [a, phaseA]
      ext j
      simp [Complex.real_smul, mul_assoc]
    have hbE : phaseContract b (E t) = Complex.I • (((p^2 : ℝ) : ℂ) • U t) := by
      have ho : inner ℝ b n = 0 := by
        rw [real_inner_comm n b]
        exact project_inner_zero n (phaseFreq k) hn
      rw [hE t ht.le, contract_grad, ho, project_inner_self n (phaseFreq k) hn]
      simp [p, phaseP]
    have h1 := contract_norm b (E t)
    rw [hbE, norm_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p)] at h1
    change p^2 * ‖U t‖ ≤ p * ‖E t‖ at h1
    have h2 := contract_norm n (E t)
    rw [hnE, hn, one_mul, norm_sub_rev] at h2
    have hd : deriv g t = (p : ℂ) • deriv U t :=
      ((((smooth_at hU ht.le).differentiableAt (by simp)).hasDerivAt).const_smul (p : ℂ)).deriv
    constructor
    · change ‖(p : ℂ) • U t‖ ≤ ‖E t‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      exact (mul_le_mul_iff_right₀ hp).1 (by nlinarith)
    · rw [hd]
      change ‖(p : ℂ) • deriv U t - (Complex.I * (a : ℂ)) • ((p : ℂ) • U t)‖ ≤ _
      rw [smul_comm (Complex.I * (a : ℂ)) (p : ℂ), ← smul_sub, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left h2 hp.le
  have h := trace_sq hg hpn he hb
  exact h

private theorem mode_flux (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d)
    {Q : ℝ → PhaseGrad d m} (hQ : SmoothNear (Ici (0 : ℝ)) Q)
    (hd : ∀ t > 0, Complex.I • phaseContract (phaseFreq k) (Q t) =
      phaseContract n (deriv Q t))
    (hq : Integrable (fun t => ‖Q t‖^2) depthMeasure) :
    ‖phaseContract n (Q 0)‖^2 ≤ 2 * phaseP n k * ∫ t, ‖Q t‖^2 ∂depthMeasure := by
  let g : ℝ → PhaseVec (Fin m) := fun t => phaseContract n (Q t)
  let a := phaseA n k
  let b := project n (phaseFreq k)
  let L := (contractMap n : PhaseGrad d m →L[ℂ] PhaseVec (Fin m)).restrictScalars ℝ
  have hg : SmoothNear (Ici (0 : ℝ)) g := by
    obtain ⟨V, hV, hsub, hdiff⟩ := hQ
    exact ⟨V, hV, hsub, L.contDiff.comp_contDiffOn hdiff⟩
  apply trace_sq hg (norm_nonneg _) hq
  intro t ht
  have hder : deriv g t = phaseContract n (deriv Q t) :=
    (L.hasFDerivAt.comp_hasDerivAt t
      ((smooth_at hQ ht.le).differentiableAt (by simp)).hasDerivAt).deriv
  refine ⟨by simpa [g, hn] using contract_norm n (Q t), ?_⟩
  have hb : phaseContract b (Q t) =
      phaseContract (phaseFreq k) (Q t) - (a : ℂ) • phaseContract n (Q t) := by
    ext j
    simp [b, project, a, phaseA, phaseContract, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hder, ← hd t ht]
  change ‖Complex.I • phaseContract (phaseFreq k) (Q t) -
    (Complex.I * (a : ℂ)) • phaseContract n (Q t)‖ ≤ _
  rw [← smul_smul, ← smul_sub, ← hb, norm_smul, Complex.norm_I, one_mul]
  exact contract_norm b (Q t)

private theorem sum_face {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (n : Point d) (hn : ‖n‖ = 1) (s : ℤ) {u : ℝ → PhaseMode d → F}
    (f : PhaseMode d → G)
    (hs : ∀ t > 0, Summable (fun k => (phaseWeight 1 (s+1) k * ‖u t k‖)^2))
    (hu : ∀ k, ContinuousOn (fun t => u t k) (Ici (0 : ℝ)))
    (he : MemLp (fun t => phaseNorm (s+1) (u t)) 2 depthMeasure)
    (hf : ∀ k, ‖f k‖^2 ≤ 2 * phaseP n k * ∫ t, ‖u t k‖^2 ∂depthMeasure) :
    phaseNorm s f ≤ Real.sqrt (8 * Real.pi) * normLp 2 depthMeasure
      (fun t => phaseNorm (s+1) (u t)) := by
  classical
  have hi (k : PhaseMode d) := mode_integrable hu hs he k
  have hsum (J : Finset (PhaseMode d)) :
      ∑ k ∈ J, (phaseWeight 1 s k * ‖f k‖)^2 ≤
        (8 * Real.pi) * ∫ t, (phaseNorm (s+1) (u t))^2 ∂depthMeasure := by
    calc
      _ ≤ ∑ k ∈ J, (8 * Real.pi) * ∫ t, (phaseWeight 1 (s+1) k * ‖u t k‖)^2 ∂depthMeasure := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hpos := integral_nonneg (μ := depthMeasure) (fun t => sq_nonneg ‖u t k‖)
        simp only [mul_pow, integral_const_mul, weight_succ]
        calc
          _ ≤ phaseWeight 1 s k ^ 2 *
              (2 * phaseP n k * ∫ t, ‖u t k‖^2 ∂depthMeasure) :=
            mul_le_mul_of_nonneg_left (hf k) (sq_nonneg _)
          _ ≤ phaseWeight 1 s k ^ 2 *
              (2 * ((4 * Real.pi) * (1 + ‖lattice k‖)^2) * ∫ t, ‖u t k‖^2 ∂depthMeasure) := by
            gcongr
            exact phaseEnergy_p_bound n hn k
          _ = _ := by ring
      _ = (8 * Real.pi) * ∫ t, ∑ k ∈ J, (phaseWeight 1 (s+1) k * ‖u t k‖)^2 ∂depthMeasure := by
        rw [← Finset.mul_sum, integral_finsetSum]
        intro k _
        simpa only [mul_pow] using (hi k).const_mul ((phaseWeight 1 (s+1) k)^2)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine integral_mono_ae (integrable_finsetSum _ fun k _ => ?_) he.integrable_sq ?_
        · simpa only [mul_pow] using (hi k).const_mul ((phaseWeight 1 (s+1) k)^2)
        · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
          exact finite_energy_le (hs t ht) J
  have hb := Real.tsum_le_of_sum_le (fun k => sq_nonneg (phaseWeight 1 s k * ‖f k‖)) hsum
  have hnorm := TailAux.normLpTwoSq he
  rw [show (∫ t, (phaseNorm (s+1) (u t))^2 ∂depthMeasure) =
      normLp 2 depthMeasure (fun t => phaseNorm (s+1) (u t))^2 by
        simpa only [Real.norm_eq_abs, sq_abs] using hnorm.symm] at hb
  conv_lhs => unfold phaseNorm
  calc
    _ ≤ Real.sqrt ((8 * Real.pi) *
        normLp 2 depthMeasure (fun t => phaseNorm (s+1) (u t))^2) := Real.sqrt_le_sqrt hb
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (show 0 ≤ normLp 2 depthMeasure (fun t => phaseNorm (s+1) (u t)) from ENNReal.toReal_nonneg)]


private theorem gradient_norm_mem (hm : PhaseMovingCalculus.Stmt) (hi : PhaseInputSizes.Stmt)
    (A : Coeff d m) (hA : SmoothCoefficients A) (n : Point d) (v : LiftFunction d m)
    (hn : ‖n‖ = 1) (hv : LiftClass n v) (he : LiftEquation A n v) (s : ℤ) :
    MemLp (fun t => phaseNorm s (phaseE n v t)) 2 depthMeasure := by
  have hEc := E_continuous hm hA hn hv he
  have hEm := norm_measurable hEc s
  obtain ⟨B, hBm, hbound⟩ := gradient_jet_control hi n v hv s
  refine hBm.mono' hEm ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ phaseNorm s (phaseE n v t) from Real.sqrt_nonneg _)]
  exact hbound t ht

private theorem grad_summable (hp : PhaseSpectrumParseval.Stmt) (n : Point d)
    (v : LiftFunction d m) (hv : LiftClass n v) (s : ℤ) (t : ℝ) (ht : 0 < t) :
    Summable (fun k => (phaseWeight 1 s k * ‖phaseE n v t k‖)^2) := by
  obtain ⟨x, hx, _⟩ := (hp (movingGrad n v t) (movingGrad_smooth n v hv ht.le)).2.2 1 s one_pos
  exact slice_summable (s := s) (u := phaseE n v t) ⟨x, hx⟩

private theorem gradient_trace_bound (hm : PhaseMovingCalculus.Stmt)
    (hp : PhaseSpectrumParseval.Stmt) (A : Coeff d m) (hA : SmoothCoefficients A)
    (n : Point d) (v : LiftFunction d m) (hn : ‖n‖ = 1) (hv : LiftClass n v)
    (he : LiftEquation A n v) (s : ℤ)
    (hE : MemLp (fun t => phaseNorm (s+1) (phaseE n v t)) 2 depthMeasure) :
    phaseNorm s (fun k => phaseP n k • phaseU n v 0 k) ≤
      Real.sqrt (8 * Real.pi) * normLp 2 depthMeasure (fun t => phaseNorm (s+1) (phaseE n v t)) := by
  have hEc := E_continuous hm hA hn hv he
  have hEs := grad_summable hp n v hv (s+1)
  refine sum_face n hn s (u := phaseE n v) (fun k => phaseP n k • phaseU n v 0 k)
    hEs hEc hE ?_
  intro k
  obtain ⟨hU, _, hEq, _, _, _⟩ := hm A n v hA hn hv he k
  have hI := mode_integrable (u := phaseE n v) hEc hEs hE k
  exact mode_trace n hn k (U := fun t => phaseU n v t k)
    (E := fun t => phaseE n v t k) hU hEq hI

private theorem flux_norm_mem (hm : PhaseMovingCalculus.Stmt)
    (A : Coeff d m) (hA : SmoothCoefficients A)
    (n : Point d) (v : LiftFunction d m) (hn : ‖n‖ = 1) (hv : LiftClass n v)
    (he : LiftEquation A n v) (s : ℤ) (K : ℝ)
    (hE : MemLp (fun t => phaseNorm s (phaseE n v t)) 2 depthMeasure)
    (hb : ∀ t > 0, phaseNorm s (phaseQ A n v t) ≤ K * phaseNorm s (phaseE n v t)) :
    MemLp (fun t => phaseNorm s (phaseQ A n v t)) 2 depthMeasure := by
  have hQc (k : PhaseMode d) := smooth_continuous (hm A n v hA hn hv he k).2.1
  have hQm := norm_measurable hQc s
  refine (hE.const_mul K).mono' hQm ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ phaseNorm s (phaseQ A n v t) from Real.sqrt_nonneg _)]
  exact hb t ht

private theorem flux_summable (hp : PhaseSpectrumParseval.Stmt)
    (A : Coeff d m) (hA : SmoothCoefficients A) (n : Point d) (v : LiftFunction d m)
    (hv : LiftClass n v) (s : ℤ) (t : ℝ) (ht : 0 < t) :
    Summable (fun k => (phaseWeight 1 s k * ‖phaseQ A n v t k‖)^2) := by
  rw [phaseQ_slice]
  obtain ⟨x, hx, _⟩ := (hp _ (smooth_flux_slice A hA n v hv ht.le)).2.2 1 s one_pos
  exact slice_summable (s := s) (u := phaseSlice (actOnGradient A (movingGrad n v t))) ⟨x, hx⟩

private theorem flux_trace_bound (hm : PhaseMovingCalculus.Stmt)
    (hp : PhaseSpectrumParseval.Stmt) (A : Coeff d m) (hA : SmoothCoefficients A)
    (n : Point d) (v : LiftFunction d m) (hn : ‖n‖ = 1) (hv : LiftClass n v)
    (he : LiftEquation A n v) (s : ℤ)
    (hQ : MemLp (fun t => phaseNorm (s+1) (phaseQ A n v t)) 2 depthMeasure) :
    phaseNorm s (phaseSlice (traceFlux A n v)) ≤
      Real.sqrt (8 * Real.pi) * normLp 2 depthMeasure (fun t => phaseNorm (s+1) (phaseQ A n v t)) := by
  have hQc (k : PhaseMode d) := smooth_continuous (hm A n v hA hn hv he k).2.1
  have hQs := flux_summable hp A hA n v hv (s+1)
  refine sum_face n hn s (u := phaseQ A n v) (phaseSlice (traceFlux A n v)) hQs hQc hQ ?_
  intro k
  obtain ⟨_, hQsm, _, hEq, hzero, _⟩ := hm A n v hA hn hv he k
  rw [← hzero]
  have hI := mode_integrable (u := phaseQ A n v) hQc hQs hQ k
  exact mode_flux n hn k (Q := fun t => phaseQ A n v t k) hQsm hEq hI

private theorem normLp_le_of_pointwise {f g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : MemLp f 2 depthMeasure) (hg : MemLp g 2 depthMeasure)
    (hb : ∀ t > 0, 0 ≤ f t ∧ f t ≤ K * g t) :
    normLp 2 depthMeasure f ≤ K * normLp 2 depthMeasure g := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hK ENNReal.toReal_nonneg)
  change normLp 2 depthMeasure f ^ 2 ≤ (K * normLp 2 depthMeasure g)^2
  rw [mul_pow, TailAux.normLpTwoSq hf, TailAux.normLpTwoSq hg, ← integral_const_mul]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).const_mul _) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  simp only [Real.norm_eq_abs, sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (hb t ht).1 (hb t ht).2 2

public theorem PhaseFaceEnergy.of_inputs (hm : PhaseMovingCalculus.Stmt)
    (hmul : PhaseMultiplier.Stmt) (hp : PhaseSpectrumParseval.Stmt)
    (hi : PhaseInputSizes.Stmt) : PhaseFaceEnergy.Stmt := by
  intro d s
  obtain ⟨r, hr⟩ := hmul d (s+1)
  refine ⟨r, ?_⟩
  intro m M hM
  obtain ⟨K, hK, hmult⟩ := hr m M hM
  refine ⟨Real.sqrt (8 * Real.pi) * (K+1), by positivity, ?_⟩
  intro A hA hB n v hn hv he
  have hE := gradient_norm_mem hm hi A hA n v hn.1 hv he (s+1)
  have hmult' (t : ℝ) (ht : 0 < t) : phaseNorm (s+1) (phaseQ A n v t) ≤
      K * phaseNorm (s+1) (phaseE n v t) := by
    rw [phaseQ_slice]
    exact hmult A hA hB _ (movingGrad_smooth n v hv ht.le)
  have hQ := flux_norm_mem hm A hA n v hn.1 hv he (s+1) K hE hmult'
  have hbE := gradient_trace_bound hm hp A hA n v hn.1 hv he s hE
  have hbQ := flux_trace_bound hm hp A hA n v hn.1 hv he s hQ
  have hQbound := normLp_le_of_pointwise hK.le hQ hE
    (fun t ht => ⟨Real.sqrt_nonneg _, hmult' t ht⟩)
  have hh := hbQ.trans (mul_le_mul_of_nonneg_left hQbound (Real.sqrt_nonneg _))
  exact (add_le_add hh hbE).trans_eq (by ring)

end BoundaryLayers
