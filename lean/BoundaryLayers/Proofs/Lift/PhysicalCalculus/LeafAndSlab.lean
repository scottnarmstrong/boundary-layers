/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Physical
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The affine leaf identities with inward depth as in SZ17 L565–585 and
SZ16 L2252–2266. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal

namespace BoundaryLayers

variable {d m : ℕ}

private def leafLinear (n : Point d) : Point d →L[ℝ] Point d × ℝ :=
  (ContinuousLinearMap.id ℝ (Point d) - (innerSL ℝ n).smulRight n).prod (-innerSL ℝ n)

private theorem leafLinear_apply (n w : Point d) :
    leafLinear n w = (project n w, -inner ℝ n w) := rfl

private theorem leafLinear_norm (n : Point d) (hn : ‖n‖ = 1) :
    ‖leafLinear n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, leafLinear_apply, Prod.norm_def, max_le_iff]
  constructor
  · have horth : inner ℝ (project n w) (inner ℝ n w • n) = 0 := by
      rw [real_inner_smul_right, project, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm w n,
        sub_self, mul_zero]
    have h := congrArg (fun v : Point d => ‖v‖ ^ 2)
      (sub_add_cancel w (inner ℝ n w • n))
    change ‖project n w + inner ℝ n w • n‖ ^ 2 = ‖w‖ ^ 2 at h
    rw [norm_add_sq_real, horth, mul_zero, add_zero] at h
    nlinarith [sq_nonneg ‖inner ℝ n w • n‖, norm_nonneg (project n w), norm_nonneg w]
  · simpa [Real.norm_eq_abs, hn] using abs_real_inner_le_norm n w

private theorem leafLinear_basis (n : Point d) (i : Fin d) :
    leafLinear n (basis i) = (project n (basis i), -n i) := by
  simp [leafLinear_apply, basis, EuclideanSpace.inner_single_right]

private theorem leaf_affine (n s : Point d) (a : ℝ) (x : Point d) :
    (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n) =
      leafLinear n x + (a • n + s, a) := by
  rw [leafLinear_apply]
  congr 1
  · change x + (a - inner ℝ x n) • n + s = project n x + (a • n + s)
    rw [project, ← real_inner_comm x n, sub_smul]
    abel
  · change a - inner ℝ x n = -inner ℝ n x + a
    rw [real_inner_comm x n]
    ring

private theorem coordinate_derivative_norm {u : Field d m} {U : Set (Point d)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) {x : Point d} (hx : x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) u x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ j (derivCoord i u) x‖ := by
  have hf : ContDiffAt ℝ j (fderiv ℝ u) x :=
    ((hu x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)
  have heval (i : Fin d) (w : Fin j → Point d) :
      iteratedFDeriv ℝ j (derivCoord i u) x w =
        iteratedFDeriv ℝ j (fderiv ℝ u) x w (basis i) := by
    exact congrArg (fun T : (Point d) [×j]→L[ℝ] (Value m) => T w)
      ((ContinuousLinearMap.apply ℝ (Value m) (basis i)).iteratedFDeriv_comp_left hf le_rfl)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∑ i : Fin d, v i • basis i = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, norm_smul, ← heval]
  rw [mul_comm ‖v i‖]
  exact mul_le_mul (ContinuousMultilinearMap.le_opNorm _ _) (PiLp.norm_apply_le v i)
    (norm_nonneg _) (by positivity)

private theorem affine_jet_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (b : F) {f : F → G}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : L x + b ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (L y + b)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (L x + b)‖ := by
  let V := (fun y : F => y + b) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hLV : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hcomp : ContDiffOn ℝ ∞ (fun y => f (y + b)) V :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hy => hy)
  change ‖iteratedFDeriv ℝ j ((fun y => f (y + b)) ∘ L) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen j hLV hx,
    L.iteratedFDerivWithin_comp_right hcomp hV.uniqueDiffOn hLV.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen j hV hx, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_one₀ (n := j) (norm_nonneg L) hL)

private theorem liftDeriv_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Point d × ℝ → F} {U : Set (Point d × ℝ)} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (n : Point d) (i : Fin d) :
    ContDiffOn ℝ ∞ (liftDeriv n i v) U := by
  intro z hz
  have hv' := (hv z hz).contDiffAt (hU.mem_nhds hz)
  exact ((ContinuousLinearMap.apply ℝ F (project n (basis i), -n i)).contDiff.contDiffAt.comp z
    (hv'.fderiv_right (by simp))).contDiffWithinAt

private theorem liftFlux_smoothOn {A : Coeff d m} (hA : SmoothCoefficients A)
    {v : LiftFunction d m} {U : Set (Point d × ℝ)} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (n : Point d) (i : Fin d) :
    ContDiffOn ℝ ∞ (liftFlux A n v i) U := by
  apply contDiffOn_piLp' 2
  intro α
  change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β,
    A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β) U
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro β _
  have hshift : ContDiff ℝ ∞ (fun z : Point d × ℝ => z.1 - z.2 • n) :=
    contDiff_fst.sub (contDiff_snd.smul contDiff_const)
  exact ((hA.2 i j α β).comp hshift).contDiffOn.mul
    ((contDiffOn_piLp 2).mp (liftDeriv_smoothOn hU hv n j) β)

/-- The affine leaf transports the gradient, flux, and boundary signs. -/
private theorem liftLeafCalculus : LiftLeafCalculus.Stmt := by
  intro d m A hA n s a hn v hv
  let b : Point d × ℝ := (a • n + s, a)
  let z : Point d → Point d × ℝ := fun x =>
    (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n)
  let B : Coeff d m := fun x => A (x + s)
  have hz (x : Point d) : z x = leafLinear n x + b := leaf_affine n s a x
  have hzDiff : ContDiff ℝ ∞ z := by
    simp only [show z = fun x => leafLinear n x + b from funext hz]
    exact (leafLinear n).contDiff.add contDiff_const
  obtain ⟨U, hU, hC, hv⟩ := hv
  let V := z ⁻¹' U
  have hV : IsOpen V := hU.preimage hzDiff.continuous
  have hclosed : {x | inner ℝ x n ≤ a} ⊆ V := fun _ hx => hC (sub_nonneg.mpr hx)
  have hu : ContDiffOn ℝ ∞ (liftLeaf n a s v) V :=
    hv.comp hzDiff.contDiffOn fun _ hx => hx
  have hchain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f U) {x : Point d}
      (hx : x ∈ V) (i : Fin d) :
      derivCoord i (f ∘ z) x = liftDeriv n i f (z x) := by
    have hz' : HasFDerivAt z (leafLinear n) x := by
      rw [show z = fun y => leafLinear n y + b from funext hz]
      exact (leafLinear n).hasFDerivAt.add_const b
    have hf' := ((hf (z x) hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [derivCoord, (hf'.hasFDerivAt.comp x hz').fderiv, ContinuousLinearMap.comp_apply,
      leafLinear_basis, liftDeriv]
  have hgrad (i : Fin d) : EqOn (derivCoord i (liftLeaf n a s v))
      (liftDeriv n i v ∘ z) V := fun _ hx => hchain hv hx i
  have hflux (i : Fin d) : EqOn (flux B (liftLeaf n a s v) i)
      (liftFlux A n v i ∘ z) V := by
    intro x hx
    have hshift : (z x).1 - (z x).2 • n = x + s := by
      change x + (a - inner ℝ x n) • n + s - (a - inner ℝ x n) • n = x + s
      abel
    simp only [flux, Function.comp_apply, liftFlux, hshift, B, fun j => hgrad j hx]
  refine ⟨⟨V, hV, hclosed, hu⟩, fun i x hx => hgrad i (hclosed hx),
    fun i x hx => hflux i (hclosed hx), ?_, ?_, ?_⟩
  · intro x hx
    have hxV : x ∈ V := hclosed (show inner ℝ x n ≤ a from le_of_lt hx)
    unfold ellipticOp
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : flux B (liftLeaf n a s v) i =ᶠ[𝓝 x] liftFlux A n v i ∘ z :=
      Filter.mem_of_superset (hV.mem_nhds hxV) fun _ hy => hflux i hy
    unfold derivCoord
    rw [he.fderiv_eq]
    exact hchain (liftFlux_smoothOn hA hU hv n i) hxV i
  · intro x hx
    have hzx : z x = (x + s, 0) := by simp [z, hx]
    refine ⟨?_, ?_⟩
    · exact congrArg v hzx
    · change (∑ i, n i • flux B (liftLeaf n a s v) i x) =
        ∑ i, n i • liftFlux A n v i (x + s, 0)
      simp only [fun i => hflux i (hclosed hx.le), Function.comp_apply, hzx]
  · intro j x hx
    have hxV := hclosed hx
    have hd : 0 < d := by
      by_contra! he
      have : Subsingleton (Point d) := by rw [Nat.eq_zero_of_le_zero he]; infer_instance
      simp [Subsingleton.elim n (0 : Point d)] at hn
    calc
      ‖iteratedFDeriv ℝ (j + 1) (liftLeaf n a s v) x‖ ≤ _ :=
        coordinate_derivative_norm hV hu hxV j
      _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (z x)‖ := by
        apply Finset.sum_le_sum
        intro i _
        have he : derivCoord i (liftLeaf n a s v) =ᶠ[𝓝 x] liftDeriv n i v ∘ z :=
          Filter.mem_of_superset (hV.mem_nhds hxV) fun _ hy => hgrad i hy
        rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, hz]
        simpa only [Function.comp_def, hz] using
          affine_jet_bound (leafLinear n) (leafLinear_norm n hn) b hU
            (liftDeriv_smoothOn hU hv n i) (show leafLinear n x + b ∈ U by rwa [← hz]) j
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)


private theorem cylinder_uniqueDiff (d : ℕ) : UniqueDiffOn ℝ (cylinder d) := by
  rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext x; simp [cylinder]]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem cylinder_smoothAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact (h _ (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))

private theorem periodic_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (k : ℕ) :
    ∀ t ≥ 0, Periodic (fun θ => iteratedFDeriv ℝ k f (θ, t)) := by
  intro t ht θ l
  let e : Point d × ℝ := (lattice l, 0)
  let z : Point d × ℝ := (θ, t)
  have he : EqOn (fun y => f (y + e)) f (cylinder d) := by
    rintro ⟨x, u⟩ hu
    simpa only [e, Prod.mk_add_mk, add_zero] using hp u hu x l
  have hz : z ∈ cylinder d := ht
  have hz' : z + e ∈ cylinder d := by simpa [z, e, cylinder] using ht
  have h := iteratedFDerivWithin_congr (𝕜 := ℝ) he hz k
  have hs : ContDiffAt ℝ ∞ (fun y => f (y + e)) z :=
    (cylinder_smoothAt hf hz').comp z (contDiffAt_id.add contDiffAt_const)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d) (hs.of_le (by simp)) hz,
    iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d)
      ((cylinder_smoothAt hf hz).of_le (by simp)) hz, iteratedFDeriv_comp_add_right] at h
  simpa only [z, e, Prod.mk_add_mk, add_zero] using h

private theorem basis_norm (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis, EuclideanSpace.single, PiLp.norm_single]

private def phaseArgs (r : ℕ) :
    (w : List (Fin d)) → (Fin r → Point d × ℝ) → Fin (r + w.length) → Point d × ℝ
  | [], a => a
  | i :: w, a => Fin.cons (basis i, 0) (phaseArgs r w a)

private theorem phaseArgs_prod_norm {r : ℕ} (w : List (Fin d))
    (a : Fin r → Point d × ℝ) :
    ∏ j, ‖phaseArgs r w a j‖ = ∏ j, ‖a j‖ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (∏ j : Fin (r + w.length + 1), ‖Fin.cons (α := fun _ => Point d × ℝ) (basis i, 0) (phaseArgs r w a) j‖) = _
    rw [Fin.prod_univ_succ]
    simpa [Prod.norm_def, basis_norm] using ih

private theorem slice_derivs {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    {r : ℕ} (a : Fin r → Point d × ℝ) (w : List (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (θ : Point d) :
    cellDerivs w (fun x => iteratedFDeriv ℝ r u (x, t) a) θ =
      iteratedFDeriv ℝ (r + w.length) u (θ, t) (phaseArgs r w a) := by
  induction w generalizing θ with
  | nil => rfl
  | cons i w ih =>
    rw [cellDerivs, show cellDerivs w _ = _ from funext ih]
    let g := fun z => iteratedFDeriv ℝ (r + w.length) u z (phaseArgs r w a)
    have hg := ((cylinder_smoothAt hu (z := (θ, t)) ht).iteratedFDeriv_right
      (i := r + w.length) (m := ∞) (by simp)).differentiableAt (by simp)
    have hg' : DifferentiableAt ℝ g (θ, t) :=
      hg.continuousMultilinear_apply_const _
    have hs : HasFDerivAt (fun x : Point d => (x, t))
        ((ContinuousLinearMap.id ℝ (Point d)).prod 0) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
    change fderiv ℝ (g ∘ fun x => (x, t)) θ (basis i) = _
    rw [(hg'.hasFDerivAt.comp θ hs).fderiv]
    change fderiv ℝ g (θ, t) (basis i, 0) =
      iteratedFDeriv ℝ (r + w.length + 1) u (θ, t) (Fin.cons (basis i, 0) (phaseArgs r w a))
    have h := hg.iteratedFDeriv_succ_apply_left'
      (m := Fin.cons (basis i, (0 : ℝ)) (phaseArgs r w a))
    simpa only [Fin.cons_zero, Fin.tail_cons, g] using h.symm

private theorem lpNorm_two_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  unfold normLp exponent
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

private def phaseBox (d : ℕ) : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private theorem phaseBox_compact (d : ℕ) : IsCompact (phaseBox d) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have h : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  rw [show phaseBox d = e ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1) by
    ext x
    simp only [phaseBox, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rfl]
  exact e.isCompact_preimage.mpr h

private theorem cell_subset_phaseBox (d : ℕ) : cell d ⊆ phaseBox d :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

private theorem phase_bound {F : Type*} [NormedAddCommGroup F]
    {f : Point d → F} (hf : Continuous f) (hp : Periodic f) :
    BddAbove (range fun θ => ‖f θ‖) := by
  obtain ⟨B, hB⟩ := (phaseBox_compact d).bddAbove_image hf.norm.continuousOn
  refine ⟨B, ?_⟩
  rintro _ ⟨θ, rfl⟩
  obtain ⟨x, hx, z, rfl⟩ := TorusCellRepresentative.proof d θ
  change ‖f (x + lattice z)‖ ≤ B
  rw [hp x z]
  exact hB (mem_image_of_mem _ (cell_subset_phaseBox d hx))

private theorem phaseSup_aestronglyMeasurable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (r : ℕ) :
    AEStronglyMeasurable
      (fun t => sSup (range fun θ => ‖iteratedFDeriv ℝ r f (θ, t)‖))
      (volume.restrict (Ioi (0 : ℝ))) := by
  let g := fun θ t => ‖iteratedFDeriv ℝ r f (θ, t)‖
  have hcont (t : ℝ) (ht : 0 ≤ t) : Continuous (fun θ => iteratedFDeriv ℝ r f (θ, t)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      ((cylinder_smoothAt hf (z := (θ, t)) ht).continuousAt_iteratedFDeriv
        (by simp)).comp (f := fun x : Point d => (x, t))
          (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (Point d)
  have hg (t : ℝ) (ht : 0 ≤ t) : sSup (range fun θ => g θ t) = ⨆ j, g (a j) t := by
    have hbd : BddAbove (range fun θ => g θ t) :=
      phase_bound (hcont t ht) (periodic_jet hf hp r t ht)
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨θ, rfl⟩
      change θ ∈ {θ | g θ t ≤ ⨆ j, g (a j) t}
      apply (isClosed_le (hcont t ht).norm continuous_const).closure_subset_iff.mpr ?_
        (ha θ)
      rintro _ ⟨j, rfl⟩
      exact le_ciSup (hbd.mono (range_comp_subset_range _ _)) j
    · exact ciSup_le fun j => le_csSup hbd (mem_range_self _)
  have hmeas (j : ℕ) : AEStronglyMeasurable (g (a j)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (show ContinuousOn (g (a j)) (Ioi 0) from fun t ht => ?_).aestronglyMeasurable
      measurableSet_Ioi
    exact (((cylinder_smoothAt hf (z := (a j, t)) (le_of_lt ht)).continuousAt_iteratedFDeriv
      (by simp)).norm.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine ((AEMeasurable.iSup fun j => (hmeas j).aemeasurable).aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact (hg t (le_of_lt ht)).symm

private theorem phase_Lp {F : Type*} [NormedAddCommGroup F] {f : Point d → F}
    (hf : Continuous f) : MemLp f 2 (torus d) := by
  have hi : Integrable (fun θ => ‖f θ‖ ^ 2) (torus d) :=
    ((hf.norm.pow 2).continuousOn.integrableOn_compact (phaseBox_compact d)).mono_set
      (cell_subset_phaseBox d)
  exact (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp)).mp (by simpa [Real.rpow_two] using hi)

private theorem slice_sobolev {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t)))
    {C : ℝ} (hC : 0 < C)
    (hS : ∀ (f : Field d m) (B : ℝ), TorusSmooth f →
      (∀ w : List (Fin d), w.length ≤ 0 + d + 2 → LpBound 2 (torus d) (cellDerivs w f) B) →
      CellJetBound 0 (C * B) f)
    (r R : ℕ) (hR : r + d + 2 ≤ R) {t : ℝ} (ht : 0 ≤ t) (θ : Point d) :
    ‖iteratedFDeriv ℝ r u (θ, t)‖ ≤ C * Real.sqrt
      (∑ j : Fin (R + 1), ∫ x, ‖iteratedFDeriv ℝ j.val u (x, t)‖ ^ 2 ∂torus d) := by
  let H := fun j : Fin (R + 1) => ∫ x, ‖iteratedFDeriv ℝ j.val u (x, t)‖ ^ 2 ∂torus d
  let B := Real.sqrt (∑ j, H j)
  have hH (j) : 0 ≤ H j := integral_nonneg fun _ => sq_nonneg _
  have hsum : 0 ≤ ∑ j, H j := Finset.sum_nonneg fun j _ => hH j
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC.le (Real.sqrt_nonneg _))
  intro a
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Point d × ℝ) (Value m) a
  let f : Field d m := fun x => iteratedFDeriv ℝ r u (x, t) a
  let P : ℝ := ∏ j, ‖a j‖
  have hP : 0 ≤ P := by positivity
  have hslice (k : ℕ) :
      ContDiff ℝ ∞ (fun x : Point d => iteratedFDeriv ℝ k u (x, t)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((cylinder_smoothAt hu (z := (x, t)) ht).iteratedFDeriv_right (by simp)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
  have hfs : TorusSmooth f := ⟨E.contDiff.comp (hslice r), fun x z =>
    congrArg (fun T => T a) (periodic_jet hu hp r t ht x z)⟩
  have hbounds (w : List (Fin d)) (hw : w.length ≤ 0 + d + 2) :
      LpBound 2 (torus d) (cellDerivs w f) (B * P) := by
    let j : Fin (R + 1) := ⟨r + w.length, by omega⟩
    have he := funext (slice_derivs hu a w ht)
    have hg : MemLp (fun x : Point d => iteratedFDeriv ℝ j.val u (x, t)) 2 (torus d) :=
      phase_Lp (hslice j.val).continuous
    have hi : MemLp (cellDerivs w f) 2 (torus d) := by
      rw [he]
      exact phase_Lp ((ContinuousMultilinearMap.apply ℝ _ _ (phaseArgs r w a)).continuous.comp
        (hslice j.val).continuous)
    refine ⟨by simpa [exponent] using hi, ?_⟩
    have hint : (∫ x, ‖cellDerivs w f x‖ ^ 2 ∂torus d) ≤ H j * P ^ 2 := by
      rw [← integral_mul_const]
      apply integral_mono (hi.integrable_norm_pow (by norm_num))
        ((hg.integrable_norm_pow (by norm_num)).mul_const _)
      intro x
      have h := (iteratedFDeriv ℝ (r + w.length) u (x, t)).le_opNorm (phaseArgs r w a)
      rw [phaseArgs_prod_norm] at h
      rw [he]
      change ‖iteratedFDeriv ℝ (r + w.length) u (x, t) (phaseArgs r w a)‖ ^ 2 ≤
        ‖iteratedFDeriv ℝ (r + w.length) u (x, t)‖ ^ 2 * P ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hh : H j ≤ ∑ j, H j := Finset.single_le_sum (fun i _ => hH i) (Finset.mem_univ j)
    have hsq : normLp 2 (torus d) (cellDerivs w f) ^ 2 ≤ (B * P) ^ 2 := by
      rw [lpNorm_two_sq hi.aestronglyMeasurable, mul_pow, Real.sq_sqrt hsum]
      exact hint.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (Real.sqrt_nonneg _) hP) hsq
  simpa only [cellDerivs, mul_assoc] using hS f (B * P) hfs hbounds [] (by simp) θ

private def slabSup {u : LiftFunction d m} (r : ℕ) (t : ℝ) : ℝ :=
  sSup (range fun θ => ‖iteratedFDeriv ℝ r u (θ, t)‖)

private theorem le_slabSup {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t)))
    (r : ℕ) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    ‖iteratedFDeriv ℝ r u (θ, t)‖ ≤ slabSup (u := u) r t := by
  refine le_csSup (phase_bound ?_ (periodic_jet hu hp r t ht)) (mem_range_self θ)
  exact continuous_iff_continuousAt.mpr fun x =>
    ((cylinder_smoothAt hu (z := (x, t)) ht).continuousAt_iteratedFDeriv
      (by simp)).comp (f := fun x : Point d => (x, t))
      (continuousAt_id.prodMk continuousAt_const)

private theorem slab_energy {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t))) {C : ℝ} (hC : 0 < C)
    (hS : ∀ (f : Field d m) (B : ℝ), TorusSmooth f →
      (∀ w : List (Fin d), w.length ≤ 0 + d + 2 → LpBound 2 (torus d) (cellDerivs w f) B) →
      CellJetBound 0 (C * B) f)
    (r R : ℕ) (hR : r + d + 2 ≤ R)
    (hLp : ∀ j, MemLp (iteratedFDeriv ℝ j u) 2 (cylinderMeasure d)) :
    Integrable (fun t => slabSup (u := u) r t ^ 2) (volume.restrict (Ioi 0)) ∧
      (∫ t in Ioi (0 : ℝ), slabSup (u := u) r t ^ 2) ≤
        (C * ∑ j : Fin (R + 1), normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val u)) ^ 2 := by
  let : IsFiniteMeasure (torus d) := ⟨by
    rw [torus, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (cell_subset_phaseBox d)).trans_lt (phaseBox_compact d).measure_lt_top⟩
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let H := fun (j : Fin (R + 1)) (t : ℝ) =>
    ∫ x, ‖iteratedFDeriv ℝ j.val u (x, t)‖ ^ 2 ∂torus d
  have hi (j : Fin (R + 1)) :
      Integrable (fun z => ‖iteratedFDeriv ℝ j.val u z‖ ^ 2) (cylinderMeasure d) :=
    (hLp j.val).integrable_norm_pow (by decide)
  have hHi (j) : Integrable (H j) ν := (hi j).integral_prod_right
  have hpos (j) (t) : 0 ≤ H j t := integral_nonneg fun _ => sq_nonneg _
  let Q := fun t => C ^ 2 * ∑ j, H j t
  have hQi : Integrable Q ν :=
    (integrable_finsetSum Finset.univ fun j _ => hHi j).const_mul _
  have hQ (t : ℝ) (ht : 0 ≤ t) : slabSup (u := u) r t ^ 2 ≤ Q t := by
    have hs : slabSup (u := u) r t ≤ C * Real.sqrt (∑ j, H j t) :=
      csSup_le (range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact slice_sobolev hu hp hC hS r R hR ht θ)
    have hs0 : 0 ≤ slabSup (u := u) r t :=
      (norm_nonneg _).trans (le_slabSup hu hp r 0 ht)
    rw [show Q t = C ^ 2 * ∑ j, H j t from rfl, ← Real.sq_sqrt (Finset.sum_nonneg fun j _ => hpos j t),
      ← mul_pow]
    exact pow_le_pow_left₀ hs0 hs 2
  have hSup : Integrable (fun t => slabSup (u := u) r t ^ 2) ν := by
    refine hQi.mono' ((phaseSup_aestronglyMeasurable hu hp r).pow 2) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hQ t (le_of_lt ht)
  refine ⟨hSup, (integral_mono_ae hSup hQi ?_).trans ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact hQ t (le_of_lt ht)
  · have hInt (j : Fin (R + 1)) :
        ∫ t, H j t ∂ν = normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val u) ^ 2 :=
      (integral_prod_symm _ (hi j)).symm.trans (lpNorm_two_sq (hLp j.val).aestronglyMeasurable).symm
    simp only [Q, integral_const_mul, integral_finsetSum _ (fun j _ => hHi j), hInt, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => lpNorm_nonneg) (sq_nonneg C)

private theorem depth_trace {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t))) (r : ℕ) (θ : Point d)
    {t : ℝ} (ht : 0 ≤ t) {K : ℝ} (hK : 0 ≤ K)
    (henergy : ∀ k ∈ ({r, r + 1} : Finset ℕ),
      IntegrableOn (fun s => slabSup (u := u) k s ^ 2) (Ioi 0) ∧
        (∫ s in Ioi (0 : ℝ), slabSup (u := u) k s ^ 2) ≤ K ^ 2) :
    ‖iteratedFDeriv ℝ r u (θ, t)‖ ≤ 2 * K := by
  let S := fun k s => slabSup (u := u) k s ^ 2
  have hrestrict {k : ℕ} (hk : k ∈ ({r, r + 1} : Finset ℕ)) {s : ℝ} :
      IntegrableOn (S k) (Ioc t s) :=
    (henergy k hk).1.mono_set fun _ hx => ht.trans_lt hx.1
  have hI {k : ℕ} (hk : k ∈ ({r, r + 1} : Finset ℕ)) {s : ℝ} :
      (∫ y in Ioc t s, S k y) ≤ K ^ 2 :=
    (setIntegral_mono_set (henergy k hk).1 (.of_forall fun _ => sq_nonneg _)
      (.of_forall fun _ hx => ht.trans_lt hx.1)).trans (henergy k hk).2
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro a
  let P := ∏ j, ‖a j‖
  have hP : 0 ≤ P := by positivity
  let f := fun s => iteratedFDeriv ℝ r u (θ, s) a
  let f' := fun s => iteratedFDeriv ℝ (r + 1) u (θ, s) (Fin.cons (0, 1) a)
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f (f' s) s := by
    have h := ((cylinder_smoothAt hu (z := (θ, s)) hs).differentiableAt_iteratedFDeriv
      (m := r) (show (r : ℕ∞ω) < (∞ : ℕ∞ω) from by exact_mod_cast ENat.natCast_lt_top r))
    have hs' : HasDerivAt (fun y => (θ, y)) (0, 1) s :=
      HasDerivAt.prodMk (hasDerivAt_const s θ) (hasDerivAt_id s)
    have hd := (h.hasFDerivAt.continuousMultilinear_apply_const a).comp_hasDerivAt s hs'
    have he := h.iteratedFDeriv_succ_apply_left' (m := Fin.cons (0, 1) a)
    have he' : f' s = (fderiv ℝ (iteratedFDeriv ℝ r u) (θ, s) (0, 1)) a := by
      simpa only [f', Fin.cons_zero, Fin.tail_cons] using
        he.trans (fderiv_continuousMultilinear_apply_const_apply h _ _)
    rw [he']
    exact hd
  have hfb (s : ℝ) (hs : 0 ≤ s) : ‖f s‖ ≤ slabSup (u := u) r s * P :=
    ((iteratedFDeriv ℝ r u (θ, s)).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (le_slabSup hu hp r θ hs) hP)
  have hfb' (s : ℝ) (hs : 0 ≤ s) : ‖f' s‖ ≤ slabSup (u := u) (r + 1) s * P := by
    refine ((iteratedFDeriv ℝ (r + 1) u (θ, s)).le_opNorm _).trans ?_
    rw [Fin.prod_univ_succ]
    simpa [Fin.cons_zero, Fin.cons_succ, Prod.norm_def, P] using
      mul_le_mul_of_nonneg_right (le_slabSup hu hp (r + 1) θ hs) hP
  let D := fun s => -(2 * inner ℝ (f s) (f' s))
  have hcomp (s : ℝ) (hs : t ≤ s) :
      ‖f t‖ ^ 2 ≤ (S r s + 2 * K ^ 2) * P ^ 2 := by
    have hder (y : ℝ) (hy : y ∈ Icc t s) : HasDerivAt (fun y => -‖f y‖ ^ 2) (D y) y :=
      (hD y (ht.trans hy.1)).norm_sq.neg
    have hci : ContinuousOn D (Icc t s) := by
      have hf : ContinuousOn f (Icc t s) :=
        fun y hy => (hD y (ht.trans hy.1)).continuousAt.continuousWithinAt
      have hf' : ContinuousOn f' (Icc t s) := by
        intro y hy
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 1) => Point d × ℝ)
          (Value m) (Fin.cons (0, 1) a)).continuous.continuousAt.comp
          (((cylinder_smoothAt hu (z := (θ, y)) (ht.trans hy.1)).continuousAt_iteratedFDeriv
            (k := r + 1) (by simp)).comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
      refine ((hf.inner hf').const_mul (-2)).congr fun y _ => ?_
      simp [D]
    have hDi := hci.intervalIntegrable_of_Icc (μ := volume) hs
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hder y (by rwa [uIcc_of_le hs] at hy)) hDi
    have hb : (∫ y in t..s, D y) ≤ (∫ y in t..s, (S r y + S (r + 1) y) * P ^ 2) := by
      refine intervalIntegral.integral_mono_on hs hDi ?_ fun y hy => ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
          (((hrestrict (k := r) (by simp)).add (hrestrict (k := r + 1) (by simp))).mul_const _)
      · have hsy := ht.trans hy.1
        have hi := abs_real_inner_le_norm (f y) (f' y)
        have hmul : D y ≤ ‖f y‖ ^ 2 + ‖f' y‖ ^ 2 := by
          dsimp [D]
          nlinarith [neg_abs_le (inner ℝ (f y) (f' y)), sq_nonneg (‖f y‖ - ‖f' y‖)]
        have hsq := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hfb y hsy) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hfb' y hsy) 2)
        exact hmul.trans (by simpa [S, add_mul, mul_pow] using hsq)
    rw [heq, intervalIntegral.integral_of_le hs, integral_mul_const,
      integral_add (hrestrict (k := r) (by simp)) (hrestrict (k := r + 1) (by simp))] at hb
    have hbb := hb.trans (mul_le_mul_of_nonneg_right
      (add_le_add (hI (k := r) (by simp)) (hI (k := r + 1) (by simp))) (sq_nonneg P))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hfb s (ht.trans hs)) 2
    rw [mul_pow] at hsq
    dsimp [S, f] at hbb hsq ⊢
    nlinarith
  have ht' : t ≤ t + 1 := by linarith
  have hinter : ‖f t‖ ^ 2 ≤ (K ^ 2 + 2 * K ^ 2) * P ^ 2 := by
    have hInt : (∫ s in t..t + 1, ‖f t‖ ^ 2) ≤ ∫ s in t..t + 1, (S r s + 2 * K ^ 2) * P ^ 2 := by
      refine intervalIntegral.integral_mono_on ht' intervalIntegrable_const ?_
        fun s hs => hcomp s hs.1
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht').2
        (hrestrict (k := r) (by simp))).add intervalIntegrable_const).mul_const _
    rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht').2 (hrestrict (k := r) (by simp)))
        intervalIntegrable_const, intervalIntegral.integral_const, intervalIntegral.integral_of_le ht',
      show t + 1 - t = 1 by ring, one_smul, one_smul] at hInt
    exact hInt.trans (mul_le_mul_of_nonneg_right (add_le_add_left (hI (k := r) (by simp)) _)
      (sq_nonneg P))
  change ‖f t‖ ≤ (2 * K) * P
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, mul_pow]
  exact hinter.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg P))

private theorem row_smooth_periodic {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (i : Fin d) :
    SmoothNear (cylinder d) (liftDeriv n i v) ∧
      ∀ t ≥ 0, Periodic (fun θ => liftDeriv n i v (θ, t)) := by
  obtain ⟨U, hU, hsub, hu⟩ := hv.1
  refine ⟨⟨U, hU, hsub, liftDeriv_smoothOn hU hu n i⟩, ?_⟩
  intro t ht θ z
  have h := periodic_jet hv.1 hv.2.1 1 t ht θ z
  simpa only [liftDeriv, iteratedFDeriv_one_apply] using
    congrArg (fun T => T (fun _ => (project n (basis i), -n i))) h

/-- AKMP L819–850 and SZ17 L589–605. Phase Sobolev and a unit-interval trace
give the integrated and uniform estimates at the stated energy order. -/
private theorem liftGradSlab : LiftGradSlab.Stmt := by
  intro d r m
  obtain ⟨C, hC, hS⟩ := TorusSobolev.proof d m 0
  refine ⟨2 * C, by positivity, ?_⟩
  intro n v hv
  let R := r + d + 3
  have hE : 0 ≤ liftGradJet n v R :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hs (i) (k : ℕ) (hk : k ≤ r + 1) :
      IntegrableOn (fun s => slabSup (u := liftDeriv n i v) k s ^ 2) (Ioi 0) ∧
        (∫ s in Ioi (0 : ℝ), slabSup (u := liftDeriv n i v) k s ^ 2) ≤
          (C * liftGradJet n v R) ^ 2 := by
    obtain ⟨hrow, hp⟩ := row_smooth_periodic hv i
    have h := slab_energy hrow hp hC hS k R (by dsimp [R]; omega) (hv.2.2 i)
    refine ⟨h.1, h.2.trans (pow_le_pow_left₀ (mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))
      (mul_le_mul_of_nonneg_left ?_ hC.le) 2)⟩
    unfold liftGradJet normLp
    exact Finset.single_le_sum
      (f := fun i => ∑ j : Fin (R + 1),
        lpNorm (iteratedFDeriv ℝ j.val (liftDeriv n i v)) (exponent 2) (cylinderMeasure d))
      (fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)
  constructor
  · intro i θ t ht
    obtain ⟨hrow, hp⟩ := row_smooth_periodic hv i
    rw [mul_assoc]
    exact depth_trace hrow hp r θ ht (mul_nonneg hC.le hE) fun k hk =>
      hs i k (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega)
  · intro i
    have h := hs i r (by omega)
    exact ⟨h.1, h.2.trans (pow_le_pow_left₀ (mul_nonneg hC.le hE) (by rw [mul_assoc]; linarith [mul_nonneg hC.le hE]) 2)⟩

end BoundaryLayers
