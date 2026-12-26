/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Projected energy on the half-cylinder, SZ16 L883–901 and L956–1011. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem entryJet_bound {A : Coeff d m} (hs : SmoothCoefficients A)
    {r k : ℕ} {M : ℝ} (hb : CoefficientBound r M A) (hk : k ≤ r)
    (x : Point d) (i j : Fin d) (α β : Fin m) :
    ‖iteratedFDeriv ℝ k (fun y => A y i j α β) x‖ ≤ M := by
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  let f := fun y => A y i j α β
  have ht : (fun y => f (y + lattice z)) = f :=
    funext fun y => congrArg (fun a : Tensor d m => a i j α β) (hs.1 y z)
  change ‖iteratedFDeriv ℝ k f (y + lattice z)‖ ≤ M
  rw [← iteratedFDeriv_comp_add_right, ht]
  exact hb k hk y hy i j α β

private def coefficientPhase (i : Fin d) (A : Coeff d m) : Coeff d m :=
  fun x j k α β => derivCoord i (fun y => A y j k α β) x

private theorem coefficientPhase_smooth {A : Coeff d m} (h : SmoothCoefficients A)
    (i : Fin d) : SmoothCoefficients (coefficientPhase i A) := by
  refine ⟨?_, fun j k α β => ?_⟩
  · intro x l
    funext j k α β
    let f := fun y : Point d => A y j k α β
    have ht : (fun y => f (y + lattice l)) = f :=
      funext fun y => congrArg (fun a : Tensor d m => a j k α β) (h.1 y l)
    change fderiv ℝ f (x + lattice l) (basis i) = fderiv ℝ f x (basis i)
    rw [← fderiv_comp_add_right, ht]
  · exact ((h.2 j k α β).fderiv_right (by simp)).clm_apply contDiff_const

private theorem phaseEntry_hasDeriv {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Point d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • basis i))
      (derivCoord i f (x + s • basis i)) s := by
  have hi : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i) s := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (basis i)).const_add x
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hi)

private theorem phaseEntry_quotient_le {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Point d) (i : Fin d) {M : ℝ} (h : ∀ y, ‖derivCoord i f y‖ ≤ M)
    {t : ℝ} (ht : t ≠ 0) :
    ‖t⁻¹ * (f (x + t • basis i) - f x)‖ ≤ M := by
  have hd := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (phaseEntry_hasDeriv hf x i s).differentiableAt)
    (fun s _ => by rw [(phaseEntry_hasDeriv hf x i s).deriv]; exact h _)
    (mem_univ (0 : ℝ)) (mem_univ t)
  simp only [sub_zero, zero_smul, add_zero] at hd
  rw [norm_mul, norm_inv]
  calc
    ‖t‖⁻¹ * ‖f (x + t • basis i) - f x‖ ≤ ‖t‖⁻¹ * (M * ‖t‖) :=
      mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (norm_nonneg _))
    _ = M := by rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), mul_one]

private theorem coefficientQuotient_smooth {A : Coeff d m} (hs : SmoothCoefficients A)
    (i : Fin d) (h : ℝ) : SmoothCoefficients (coefficientQuotient A i h) := by
  refine ⟨?_, fun j k α β => ?_⟩
  · intro x l
    funext j k α β
    dsimp only [coefficientQuotient]
    rw [add_right_comm x, hs.1, hs.1]
  · exact (((hs.2 j k α β).comp (contDiff_id.add contDiff_const)).sub
      (hs.2 j k α β)).const_smul (h⁻¹)

private theorem coefficientQuotient_bound {A : Coeff d m} {r : ℕ} {M : ℝ}
    (hs : SmoothCoefficients A) (hb : CoefficientBound r M A) (hr : 1 ≤ r)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    CoefficientBound 0 M (coefficientQuotient A i h) := by
  intro k hk x _ j l α β
  have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simp only [norm_iteratedFDeriv_zero]
  apply phaseEntry_quotient_le (hs.2 j l α β) x i _ hh
  intro y
  exact ((fderiv ℝ (fun z => A z j l α β) y).le_opNorm (basis i)).trans (by
    simpa [basis, PiLp.norm_single, norm_iteratedFDeriv_one] using
      entryJet_bound hs hb hr y j l α β)

/-- The coefficient difference costs precisely one order of the fixed budget. -/
private theorem coefficientCommutator_bound {A : Coeff d m} {r : ℕ} {M : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (hb : CoefficientBound r M A)
    (hr : 1 ≤ r) (n : Point d) (i : Fin d) {h : ℝ} (hh : h ≠ 0) (W : LiftLp d m) :
    ‖phaseCommutator (coefficientOnLp hs hm (fun k hk => hb k (hk.trans (Nat.zero_le r))) n)
      i h W‖ ≤ ((d : ℝ) * m) ^ 2 * M * ‖W‖ := by
  let U := phaseTranslate (h • basis i) W
  have hu : ‖U‖ = ‖W‖ := LinearIsometry.norm_map _ _
  rw [← hu]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hs' := coefficientQuotient_smooth hs i h
  have hM' := coefficientQuotient_bound hs hb hr i hh
  filter_upwards [phaseCommutator_ae hs hm (fun k hk => hb k (hk.trans (Nat.zero_le r))) n i h W]
    with z hz
  rw [hz]
  exact coefficientMap_bound hm (coefficient_bound_zero hs' hM' (z.1 - z.2 • n)) (U z)

private theorem phaseEntry_quotient_error {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Point d) (i : Fin d) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y, ‖derivCoord i (derivCoord i f) y‖ ≤ L) {t : ℝ} (ht : t ≠ 0) :
    ‖t⁻¹ * (f (x + t • basis i) - f x) - derivCoord i f x‖ ≤ L * ‖t‖ := by
  let g := fun s : ℝ => f (x + s • basis i) - s * derivCoord i f x
  have hg (s : ℝ) : HasDerivAt g (derivCoord i f (x + s • basis i) - derivCoord i f x) s := by
    change HasDerivAt ((fun u : ℝ => f (x + u • basis i)) -
      (fun u : ℝ => u * derivCoord i f x)) _ s
    exact (phaseEntry_hasDeriv hf x i s).sub (by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (derivCoord i f x))
  have hf' : ContDiff ℝ ∞ (derivCoord i f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hc (s : ℝ) : ‖derivCoord i f (x + s • basis i) - derivCoord i f x‖ ≤ L * ‖s‖ := by
    have hd := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (phaseEntry_hasDeriv hf' x i u).differentiableAt)
      (fun u _ => by rw [(phaseEntry_hasDeriv hf' x i u).deriv]; exact h _)
      (mem_univ (0 : ℝ)) (mem_univ s)
    simpa only [zero_smul, add_zero, sub_zero] using hd
  have h0 : (0 : ℝ) ∈ Icc (-‖t‖) ‖t‖ := ⟨neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩
  have ht' : t ∈ Icc (-‖t‖) ‖t‖ := by simpa [Real.norm_eq_abs] using ⟨neg_abs_le t, le_abs_self t⟩
  have hd := (convex_Icc (-‖t‖) ‖t‖).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hg s).differentiableAt)
    (fun s hs => by
      rw [(hg s).deriv]
      exact (hc s).trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using abs_le.mpr hs : ‖s‖ ≤ ‖t‖) hL))
    h0 ht'
  have he : t⁻¹ * (f (x + t • basis i) - f x) - derivCoord i f x = t⁻¹ * (g t - g 0) := by
    simp only [g, zero_smul, add_zero, zero_mul, sub_zero]
    field_simp
    ring
  rw [he, norm_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  rw [sub_zero, ← mul_assoc ‖t‖⁻¹, mul_comm ‖t‖⁻¹, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht),
    mul_one]

private theorem second_phase_entry {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Point d) (i : Fin d) : ‖derivCoord i (derivCoord i f) x‖ ≤
      ‖iteratedFDeriv ℝ 2 f x‖ := by
  let u : Fin 2 → Point d := fun _ => basis i
  have h := ((hf.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by simp)
    x).iteratedFDeriv_succ_apply_left' (m := u)
  have h' : iteratedFDeriv ℝ 2 f x u = derivCoord i (derivCoord i f) x := by
    change iteratedFDeriv ℝ (1 + 1) f x u =
      fderiv ℝ (fun y => fderiv ℝ f y (basis i)) x (basis i)
    simpa only [u, iteratedFDeriv_one_apply, Fin.tail] using h
  rw [← h']
  simpa [u, basis, PiLp.norm_single] using (iteratedFDeriv ℝ 2 f x).le_opNorm u

private theorem coefficientCommutator_error {A : Coeff d m} {M L D : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (hb : CoefficientBound 0 M A)
    (hL : 0 ≤ L) (hb₂ : CoefficientBound 2 L A) (n : Point d) (i : Fin d)
    (hD : 0 ≤ D) (hD' : CoefficientBound 0 D (coefficientPhase i A))
    {h : ℝ} (hh : h ≠ 0) (W : LiftLp d m) :
    ‖phaseCommutator (coefficientOnLp hs hm hb n) i h W -
      coefficientOnLp (coefficientPhase_smooth hs i) hD hD' n (phaseTranslate (h • basis i) W)‖ ≤
      ((d : ℝ) * m) ^ 2 * (L * ‖h‖) * ‖W‖ := by
  let U := phaseTranslate (h • basis i) W
  let T := coefficientOnLp (coefficientPhase_smooth hs i) hD hD' n
  let Q := phaseCommutator (coefficientOnLp hs hm hb n) i h W
  have hu : ‖U‖ = ‖W‖ := LinearIsometry.norm_map _ _
  rw [← hu]
  change ‖Q - T U‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub Q (T U), phaseCommutator_ae hs hm hb n i h W,
    coefficientOnLp_ae (coefficientPhase_smooth hs i) hD hD' n U] with z hsub hQ hT
  rw [hsub, Pi.sub_apply, hQ, hT]
  let R : Coeff d m := coefficientQuotient A i h - coefficientPhase i A
  have he : liftAct (coefficientQuotient A i h) n U z -
      liftAct (coefficientPhase i A) n U z =
      coefficientMap R (z.1 - z.2 • n) (U z) := by
    apply PiLp.ext
    rintro ⟨j, α⟩
    simp only [R, coefficientMap, LinearMap.coe_mk, AddHom.coe_mk, liftAct, actOnGradient,
      PiLp.sub_apply, vec, WithLp.ofLp_toLp, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  refine coefficientMap_bound (mul_nonneg hL (norm_nonneg _)) (fun j k α β => ?_) (U z)
  exact phaseEntry_quotient_error (hs.2 j k α β) _ i hL (fun y =>
    (second_phase_entry (hs.2 j k α β) y i).trans (entryJet_bound hs hb₂ le_rfl y j k α β)) hh

private theorem coefficientCommutator_limit {A : Coeff d m} {M : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (hb : CoefficientBound 0 M A)
    (n : Point d) (i : Fin d) (W : LiftLp d m) {D : ℝ} (hD : 0 ≤ D)
    (hD' : CoefficientBound 0 D (coefficientPhase i A)) :
    Tendsto (fun h => phaseCommutator (coefficientOnLp hs hm hb n) i h W)
      (𝓝[≠] (0 : ℝ)) (𝓝 (coefficientOnLp (coefficientPhase_smooth hs i) hD hD' n W)) := by
  obtain ⟨L, hL, hL'⟩ := finiteCoefficient hs 2
  let T := coefficientOnLp (coefficientPhase_smooth hs i) hD hD' n
  let J := fun h : ℝ => T (phaseTranslate (h • basis i) W)
  let Q := fun h : ℝ => phaseCommutator (coefficientOnLp hs hm hb n) i h W
  have hJ : Tendsto J (𝓝[≠] (0 : ℝ)) (𝓝 (T W)) := by
    have hc : Continuous J := T.continuous.comp ((phaseTranslate_continuous W).comp
      (continuous_id.smul continuous_const))
    have ht : Tendsto J (𝓝 (0 : ℝ)) (𝓝 (J 0)) := hc.continuousAt
    have hJ0 : J 0 = T W := by
      dsimp only [J]
      rw [zero_smul, phaseTranslate_zero]
    rw [hJ0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun h => Q h - J h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun h => ((d : ℝ) * m) ^ 2 * (L * ‖h‖) * ‖W‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0)] with h hh
      exact coefficientCommutator_error hs hm hb hL hL' n i hD hD' (show h ≠ 0 from hh) W
    · have ht : Tendsto (fun h : ℝ => ‖h‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun h : ℝ => h) (𝓝[≠] (0 : ℝ)) (𝓝 0)).norm
      simpa using ((tendsto_const_nhds (x := ((d : ℝ) * m) ^ 2)).mul
        ((tendsto_const_nhds (x := L)).mul ht)).mul (tendsto_const_nhds (x := ‖W‖))
  simpa only [sub_add_cancel, zero_add] using hd.add hJ

private theorem phaseQuotient_product (T : LiftLp d m →L[ℝ] LiftLp d m)
    (i : Fin d) (h : ℝ) (W : LiftLp d m) :
    phaseQuotient i h (T W) = phaseCommutator T i h W + T (phaseQuotient i h W) := by
  simp only [phaseQuotient, phaseCommutator, map_smul, map_sub, ← smul_add]
  abel_nf

private theorem interiorGradient_memLp {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {a b : ℝ} (ha : 0 < a)
    (hv0 : ∀ θ t, t ∉ Icc a b → v (θ, t) = 0) (n : Point d) :
    MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d) := by
  obtain ⟨U, hU, hsub, hU'⟩ := hv
  have hD : ContDiffOn ℝ ∞ v (depthInterior d) :=
    hU'.mono fun z hz => hsub (show 0 ≤ z.2 from (show 0 < z.2 from hz).le)
  have hDv : ContinuousOn (fderiv ℝ v) (depthInterior d) :=
    (hD.fderiv_of_isOpen (depthInterior_open d) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousOn
  apply compactDepth_memLp ha
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    rintro ⟨j, α⟩
    exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).comp_continuousOn
      (hDv.clm_apply continuousOn_const)
  · intro z hz
    have hf : v =ᶠ[𝓝 z] (0 : LiftFunction d m) := by
      apply Filter.mem_of_superset ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hz)
      exact fun y hy => hv0 y.1 y.2 hy
    have hd := hf.fderiv_eq (𝕜 := ℝ)
    apply PiLp.ext
    rintro ⟨j, α⟩
    simp [liftStack, liftDeriv, vec, hd, fderiv_zero]

/-- The variational equation yields the interior projected divergence identity. -/
private theorem projectedDivergence_test {A : Coeff d m} {M : ℝ} (hs : SmoothCoefficients A)
    (hm : 0 ≤ M) (hb : CoefficientBound 0 M A) {bc : BoundaryCondition} {n : Point d}
    {F W : LiftLp d m} (hW : LiftEnergyEq bc A n F W)
    {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (hvper : ∀ t ≥ 0, Periodic (fun x => v (x, t))) {a b : ℝ} (ha : 0 < a)
    (hv0 : ∀ θ t, t ∉ Icc a b → v (θ, t) = 0) :
    ∫ z, inner ℝ ((coefficientOnLp hs hm hb n W - F) z)
      (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d = 0 := by
  have htest : LiftTest bc v := ⟨hv, hvper, ⟨b + 1, fun θ t ht =>
    hv0 θ t (fun hx => by linarith [hx.2])⟩,
    fun _ θ => hv0 θ 0 (fun hz => ha.not_ge hz.1)⟩
  have hLp := interiorGradient_memLp hv ha hv0 n
  let Z := hLp.toLp (liftStack (fun i => liftDeriv n i v))
  have hZ : Z ∈ liftEnergySpace bc n :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, htest, hLp, rfl⟩)
  let U := coefficientOnLp hs hm hb n W - F
  have he : inner ℝ U Z = 0 := by
    change inner ℝ (coefficientOnLp hs hm hb n W - F) Z = 0
    rw [inner_sub_left, energyEquation_inner hs hm hb n hW Z hZ, sub_self]
  rw [L2.inner_def] at he
  exact (integral_congr_ae (hLp.coeFn_toLp.mono fun z hz =>
    congrArg (inner ℝ (U z)) hz.symm)).trans he

private theorem word_smoothOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiffOn ℝ ∞ f (depthInterior d)) (w : List (Option (Fin d))) :
    ContDiffOn ℝ ∞ (liftDerivs w f) (depthInterior d) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_of_isOpen (depthInterior_open d) (by simp)).clm_apply contDiffOn_const

private theorem word_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiffOn ℝ ∞ f (depthInterior d)) (w : List (Option (Fin d))) :
    EqOn (liftDerivs w f)
      (fun z => iteratedFDeriv ℝ w.length f z (fun j => liftAxis w[j])) (depthInterior d) := by
  induction w with
  | nil => intro z _; exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    intro z hz
    have hfd := ((hf z hz).contDiffAt ((depthInterior_open d).mem_nhds hz)).iteratedFDeriv_right
      (i := w.length) (m := (∞ : ℕ∞ω)) (by simp)
    have he := (hfd.differentiableAt (by simp)).iteratedFDeriv_succ_apply_left'
      (m := fun j : Fin (w.length + 1) => liftAxis (i :: w)[j])
    have ht : (Fin.tail fun j : Fin (w.length + 1) => liftAxis (i :: w)[j]) =
        fun j : Fin w.length => liftAxis w[j] := by funext j; rfl
    rw [ht, ← (ih.eventuallyEq_of_mem ((depthInterior_open d).mem_nhds hz)).fderiv_eq] at he
    exact he.symm

private theorem word_point_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiffOn ℝ ∞ f (depthInterior d))
    (w : List (Option (Fin d))) {z : Point d × ℝ} (hz : z ∈ depthInterior d) :
    ‖liftDerivs w f z‖ ≤ ‖iteratedFDeriv ℝ w.length f z‖ := by
  rw [word_eval hf w hz]
  have ha (i : Option (Fin d)) : ‖liftAxis i‖ = 1 := by
    cases i <;> simp [liftAxis, Prod.norm_def, basis, PiLp.norm_single]
  simpa only [ha, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ w.length f z).le_opNorm (fun j => liftAxis w[j])

private theorem smoothDepth_aestronglyMeasurable
    {E : Type*} [NormedAddCommGroup E] {f : Point d × ℝ → E}
    (hf : ContinuousOn f (depthInterior d)) : AEStronglyMeasurable f (cylinderMeasure d) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_depthInterior d)]
  exact hf.aestronglyMeasurable (depthInterior_open d).measurableSet

private theorem phase_stack_smooth {G : Fin d → LiftFunction d m} (hG : LiftFluxData G) :
    ContDiffOn ℝ ∞ (liftStack G) (depthInterior d) := by
  apply (contDiffOn_piLp 2).mpr
  rintro ⟨i, α⟩
  obtain ⟨U, _, hsub, h⟩ := (hG i).1
  have h' := h.mono (fun z hz => hsub (show 0 ≤ z.2 from (show 0 < z.2 from hz).le))
  let R : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
  exact R.contDiff.comp_contDiffOn h'

private theorem word_stack {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : List (Option (Fin d))) :
    EqOn (liftDerivs w (liftStack G)) (liftStack fun i => liftDerivs w (G i)) (depthInterior d) := by
  have hGi (i : Fin d) : ContDiffOn ℝ ∞ (G i) (depthInterior d) := by
    obtain ⟨U, _, hsub, hU⟩ := (hG i).1
    exact hU.mono fun z hz => hsub (show 0 ≤ z.2 from (show 0 < z.2 from hz).le)
  induction w with
  | nil => intro z _; rfl
  | cons i w ih =>
    intro z hz
    apply PiLp.ext
    rintro ⟨j, α⟩
    let L : FluxVec d m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (j, α)
    let R : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    have hm := (depthInterior_open d).mem_nhds hz
    have he : (L ∘ liftDerivs w (liftStack G)) =ᶠ[𝓝 z] (R ∘ liftDerivs w (G j)) :=
      Filter.mem_of_superset hm (fun y hy => congrArg L (ih hy))
    have hl := (word_smoothOn (phase_stack_smooth hG) w).differentiableOn (by simp)
    have hr := (word_smoothOn (hGi j) w).differentiableOn (by simp)
    have hl' := (L.hasFDerivAt.comp z ((hl z hz).differentiableAt hm).hasFDerivAt).fderiv
    have hr' := (R.hasFDerivAt.comp z ((hr z hz).differentiableAt hm).hasFDerivAt).fderiv
    have hfd := he.fderiv_eq (𝕜 := ℝ)
    rw [hl', hr'] at hfd
    exact congrArg (fun D : (Point d × ℝ) →L[ℝ] ℝ => D (liftAxis i)) hfd

private theorem stack_norm_le (F : Fin d → LiftFunction d m) (z : Point d × ℝ) :
    ‖liftStack F z‖ ≤ (m : ℝ) * ∑ i, ‖F i z‖ := by
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  calc
    ‖liftStack F z‖ = ‖∑ p, liftStack F z p • b p‖ := by
      congr 1
      exact (b.sum_repr (liftStack F z)).symm
    _ ≤ ∑ p, ‖liftStack F z p • b p‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin d × Fin m, ‖F p.1 z‖ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one p, mul_one]
      exact PiLp.norm_apply_le (F p.1 z) p.2
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

/-- Directional load words cost only the corresponding order of the flux jet. -/
private theorem fluxWord_bound {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : List (Option (Fin d))) (r : ℕ) (hw : w.length ≤ r) :
    ∃ h : MemLp (liftDerivs w (liftStack G)) 2 (cylinderMeasure d),
      ‖h.toLp (liftDerivs w (liftStack G))‖ ≤ (m : ℝ) * liftFluxJet G r := by
  let f := liftDerivs w (liftStack G)
  let g := fun i (z : Point d × ℝ) => ‖iteratedFDeriv ℝ w.length (G i) z‖
  let s := ∑ i, g i
  let u := (m : ℝ) • s
  have hg (i : Fin d) : MemLp (g i) 2 (cylinderMeasure d) := ((hG i).2.2 _).norm
  have hs : MemLp s 2 (cylinderMeasure d) := memLp_finsetSum' _ fun i _ => hg i
  have hu : MemLp u 2 (cylinderMeasure d) := hs.const_smul _
  have hbound : ∀ᵐ z ∂cylinderMeasure d, ‖f z‖ ≤ u z := by
    filter_upwards [ae_depthInterior d] with z hz
    have hrow (i : Fin d) : ‖liftDerivs w (G i) z‖ ≤ g i z := by
      obtain ⟨V, _, hsub, hv⟩ := (hG i).1
      have hVi : ContDiffOn ℝ ∞ (G i) (depthInterior d) :=
        hv.mono fun y hy => hsub (show 0 ≤ y.2 from (show 0 < y.2 from hy).le)
      exact word_point_bound hVi w hz
    change ‖liftDerivs w (liftStack G) z‖ ≤ _
    rw [word_stack hG w hz]
    refine (stack_norm_le _ z).trans ?_
    change (m : ℝ) * ∑ i, ‖liftDerivs w (G i) z‖ ≤ (m : ℝ) * s z
    simp only [s, Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (Nat.cast_nonneg m)
  have hf : MemLp f 2 (cylinderMeasure d) := hu.mono'
    (smoothDepth_aestronglyMeasurable (word_smoothOn (phase_stack_smooth hG) w).continuousOn) hbound
  refine ⟨hf, ?_⟩
  have hl : ‖hf.toLp f‖ ≤ ‖hu.toLp u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp, hu.coeFn_toLp, hbound] with z h1 h2 hz
    rw [h1, h2]
    exact hz.trans (Real.le_norm_self _)
  refine hl.trans ?_
  rw [Lp.norm_toLp, toReal_eLpNorm]
  change lpNorm ((m : ℝ) • s) 2 (cylinderMeasure d) ≤ _
  rw [lpNorm_const_smul]
  change ‖(m : ℝ)‖ * lpNorm s 2 (cylinderMeasure d) ≤ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg m)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  refine (lpNorm_sum_le (fun i _ => hg i) (by simp)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have he : lpNorm (g i) 2 (cylinderMeasure d) =
      normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ w.length (G i)) := by
    simpa only [g, normLp, exponent, ENNReal.ofReal_ofNat] using
      lpNorm_norm ((hG i).2.2 _).aestronglyMeasurable 2
  rw [he]
  exact Finset.single_le_sum (f := fun k : Fin (r + 1) =>
    normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ k.val (G i)))
    (fun k _ => lpNorm_nonneg) (Finset.mem_univ ⟨w.length, Nat.lt_succ_of_le hw⟩)

private theorem phaseFlux_word_periodic {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : List (Fin d)) :
    ∀ t > 0, Periodic (fun x => liftDerivs (w.map some) (liftStack G) (x, t)) := by
  induction w with
  | nil =>
    intro t ht x k
    apply PiLp.ext
    rintro ⟨i, α⟩
    exact congrArg (fun u : Value m => u α) ((hG i).2.1 t ht.le x k)
  | cons i w ih => exact derivative_periodic ih (liftAxis (some i))

private theorem phaseFlux_word_step {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : List (Fin d)) (i : Fin d)
    (hf : MemLp (liftDerivs (w.map some) (liftStack G)) 2 (cylinderMeasure d))
    (hg : MemLp (liftDerivs ((i :: w).map some) (liftStack G)) 2 (cylinderMeasure d)) :
    Tendsto (fun h => phaseQuotient i h (hf.toLp _)) (𝓝[≠] (0 : ℝ)) (𝓝 (hg.toLp _)) ∧
      ∀ h, h ≠ 0 → ‖phaseQuotient i h (hf.toLp _)‖ ≤ ‖hg.toLp _‖ := by
  have hs := word_smoothOn (phase_stack_smooth hG) (w.map some)
  have hp := phaseFlux_word_periodic hG w
  have hpg := phaseFlux_word_periodic hG (i :: w)
  refine ⟨phaseQuotient_smooth_limit hs hf hg hp hpg i (fun _ _ => rfl), ?_⟩
  intro h hh
  have hb := phaseQuotient_smooth_bound hs hf hg hp hpg i (fun _ _ => rfl) hh 0
    (norm_nonneg (hg.toLp _)) (fun s _ => by simp only [zero_smul, sub_zero, LinearIsometry.norm_map, le_refl])
  simpa only [zero_smul, sub_zero] using hb

/-- A finite phase jet carries bounded difference quotients at each transition. -/
private def PhaseRegular (d m : ℕ) : ℕ → ℝ → LiftLp d m → Prop
  | 0, B, V => ‖V‖ ≤ B
  | q + 1, B, V =>
    ‖V‖ ≤ B ∧ ∀ i : Fin d, ∃ D : LiftLp d m,
      Tendsto (fun h => phaseQuotient i h V) (𝓝[≠] (0 : ℝ)) (𝓝 D) ∧
      (∀ h, h ≠ 0 → ‖h‖ ≤ 1 → ‖phaseQuotient i h V‖ ≤ B) ∧ PhaseRegular d m q B D

private theorem phaseRegular_norm {q : ℕ} {B : ℝ} {V : LiftLp d m}
    (hV : PhaseRegular d m q B V) : ‖V‖ ≤ B := by
  cases q with
  | zero => exact hV
  | succ q => exact hV.1

private theorem phaseRegular_bound_mono {q : ℕ} {B C : ℝ} (hBC : B ≤ C)
    {V : LiftLp d m} (hV : PhaseRegular d m q B V) : PhaseRegular d m q C V := by
  induction q generalizing V with
  | zero => exact (phaseRegular_norm hV).trans hBC
  | succ q ih =>
    obtain ⟨hV, hD⟩ := hV
    refine ⟨hV.trans hBC, fun i => ?_⟩
    obtain ⟨D, hl, hb, hr⟩ := hD i
    exact ⟨D, hl, fun h hh hh' => (hb h hh hh').trans hBC, ih hr⟩

private theorem phaseRegular_order_mono {q : ℕ} {B : ℝ} {V : LiftLp d m}
    (hV : PhaseRegular d m (q + 1) B V) : PhaseRegular d m q B V := by
  induction q generalizing V with
  | zero => exact hV.1
  | succ q ih =>
    refine ⟨hV.1, fun i => ?_⟩
    obtain ⟨D, hl, hb, hr⟩ := hV.2 i
    exact ⟨D, hl, hb, ih hr⟩

private theorem phaseQuotient_sub (i : Fin d) (h : ℝ) (U V : LiftLp d m) :
    phaseQuotient i h (U - V) = phaseQuotient i h U - phaseQuotient i h V := by
  simp only [phaseQuotient, map_sub, ← smul_sub]
  abel_nf

private theorem phaseRegular_sub {q : ℕ} {B C : ℝ} {U V : LiftLp d m}
    (hU : PhaseRegular d m q B U) (hV : PhaseRegular d m q C V) :
    PhaseRegular d m q (B + C) (U - V) := by
  have h0 := (norm_sub_le U V).trans (add_le_add (phaseRegular_norm hU) (phaseRegular_norm hV))
  induction q generalizing U V with
  | zero => exact h0
  | succ q ih =>
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨Du, hlu, hbu, hru⟩ := hU.2 i
    obtain ⟨Dv, hlv, hbv, hrv⟩ := hV.2 i
    refine ⟨Du - Dv, (hlu.sub hlv).congr (fun h => (phaseQuotient_sub i h U V).symm),
      fun h hh hh' => ?_, ih hru hrv ((norm_sub_le _ _).trans
        (add_le_add (phaseRegular_norm hru) (phaseRegular_norm hrv)))⟩
    rw [phaseQuotient_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hbu h hh hh') (hbv h hh hh'))

private theorem flux_phaseRegular {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    {q r : ℕ} (w : List (Fin d)) (hw : w.length + q ≤ r)
    (h : MemLp (liftDerivs (w.map some) (liftStack G)) 2 (cylinderMeasure d)) :
    PhaseRegular d m q ((m : ℝ) * liftFluxJet G r) (h.toLp _) := by
  have h0 : ‖h.toLp (liftDerivs (w.map some) (liftStack G))‖ ≤ (m : ℝ) * liftFluxJet G r := by
    obtain ⟨_, hbound⟩ := fluxWord_bound hG (w.map some) r (by simpa using (Nat.le_add_right w.length q).trans hw)
    exact hbound
  induction q generalizing w with
  | zero => exact h0
  | succ q ih =>
    refine ⟨h0, fun i => ?_⟩
    have hwi : (i :: w).length + q ≤ r := by simp only [List.length_cons]; omega
    obtain ⟨hg, hgb⟩ := fluxWord_bound hG ((i :: w).map some) r
      (by simpa using (Nat.le_add_right (i :: w).length q).trans hwi)
    have hb := phaseFlux_word_step hG w i h hg
    exact ⟨hg.toLp _, hb.1, fun h hh _ => (hb.2 h hh).trans hgb, ih (i :: w) hwi hg hgb⟩

private def PhaseMultiplier (d m : ℕ) :
    ℕ → ℝ → (LiftLp d m →L[ℝ] LiftLp d m) → Prop
  | 0, C, T => ‖T‖ ≤ C
  | q + 1, C, T => ‖T‖ ≤ C ∧ ∀ i : Fin d, ∃ D : LiftLp d m →L[ℝ] LiftLp d m,
    (∀ V, Tendsto (fun h => phaseCommutator T i h V) (𝓝[≠] (0 : ℝ)) (𝓝 (D V))) ∧
    (∀ h, h ≠ 0 → ‖h‖ ≤ 1 → ∀ V, ‖phaseCommutator T i h V‖ ≤ C * ‖V‖) ∧
    PhaseMultiplier d m q C D

private theorem phaseMultiplier_norm {q : ℕ} {C : ℝ}
    {T : LiftLp d m →L[ℝ] LiftLp d m} (hT : PhaseMultiplier d m q C T) : ‖T‖ ≤ C := by
  cases q with
  | zero => exact hT
  | succ q => exact hT.1

private theorem phaseMultiplier_order_mono {q : ℕ} {C : ℝ}
    {T : LiftLp d m →L[ℝ] LiftLp d m} (hT : PhaseMultiplier d m (q + 1) C T) :
    PhaseMultiplier d m q C T := by
  induction q generalizing T with
  | zero => exact hT.1
  | succ q ih =>
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨D, hl, hb, hr⟩ := hT.2 i
    exact ⟨D, hl, hb, ih hr⟩

private theorem phaseQuotient_add (i : Fin d) (h : ℝ) (U V : LiftLp d m) :
    phaseQuotient i h (U + V) = phaseQuotient i h U + phaseQuotient i h V := by
  simp only [phaseQuotient, map_add, ← smul_add]
  abel_nf

private theorem phaseRegular_add {q : ℕ} {B C : ℝ} {U V : LiftLp d m}
    (hU : PhaseRegular d m q B U) (hV : PhaseRegular d m q C V) :
    PhaseRegular d m q (B + C) (U + V) := by
  induction q generalizing U V with
  | zero => exact (norm_add_le _ _).trans (add_le_add hU hV)
  | succ q ih =>
    refine ⟨(norm_add_le _ _).trans (add_le_add hU.1 hV.1), fun i => ?_⟩
    obtain ⟨Du, hlu, hbu, hru⟩ := hU.2 i
    obtain ⟨Dv, hlv, hbv, hrv⟩ := hV.2 i
    refine ⟨Du + Dv, (hlu.add hlv).congr (fun h => (phaseQuotient_add i h U V).symm),
      fun h hh hh' => ?_, ih hru hrv⟩
    rw [phaseQuotient_add]
    exact (norm_add_le _ _).trans (add_le_add (hbu h hh hh') (hbv h hh hh'))

private theorem phaseRegular_mul {q : ℕ} {B C : ℝ} {V : LiftLp d m}
    {T : LiftLp d m →L[ℝ] LiftLp d m}
    (hV : PhaseRegular d m q B V) (hT : PhaseMultiplier d m q C T) :
    PhaseRegular d m q ((2 : ℝ) ^ q * (C * B)) (T V) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (phaseRegular_norm hV)
  have hC : 0 ≤ C := (norm_nonneg _).trans (phaseMultiplier_norm hT)
  have h0 : ‖T V‖ ≤ C * B :=
    (T.le_opNorm V).trans (mul_le_mul (phaseMultiplier_norm hT) (phaseRegular_norm hV)
      (norm_nonneg _) hC)
  have htwo (k : ℕ) : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  induction q generalizing V T with
  | zero => simpa [PhaseRegular] using h0
  | succ q ih =>
    refine ⟨h0.trans (le_mul_of_one_le_left (mul_nonneg hC hB) (htwo _)), fun i => ?_⟩
    obtain ⟨Dv, hv, hvb, hvr⟩ := hV.2 i
    obtain ⟨Dt, ht, htb, htr⟩ := hT.2 i
    have hlim := (ht V).add (T.continuous.continuousAt.tendsto.comp hv)
    have hDt := (Dt.le_opNorm V).trans (mul_le_mul (phaseMultiplier_norm htr) hV.1
      (norm_nonneg _) hC)
    have hadd := phaseRegular_add (ih (phaseRegular_order_mono hV) htr hDt)
      (ih hvr (phaseMultiplier_order_mono hT)
        ((T.le_opNorm Dv).trans
          (mul_le_mul hT.1 (phaseRegular_norm hvr) (norm_nonneg _) hC)))
    have he : (2 : ℝ) ^ q * (C * B) + 2 ^ q * (C * B) = 2 ^ (q + 1) * (C * B) := by
      rw [pow_succ]; ring
    rw [he] at hadd
    refine ⟨Dt V + T Dv, hlim.congr (fun h => (phaseQuotient_product T i h V).symm),
      fun h hh hh' => ?_, hadd⟩
    rw [phaseQuotient_product]
    have hb := (norm_add_le _ _).trans (add_le_add
      ((htb h hh hh' V).trans (mul_le_mul_of_nonneg_left hV.1 hC))
      (((T.le_opNorm _).trans
        (mul_le_mul hT.1 (hvb h hh hh') (norm_nonneg _) hC))))
    calc
      _ ≤ C * B + C * B := hb
      _ ≤ _ := by
        rw [← he]
        exact add_le_add (le_mul_of_one_le_left (mul_nonneg hC hB) (htwo _))
          (le_mul_of_one_le_left (mul_nonneg hC hB) (htwo _))

private theorem coefficientPhase_budget {A : Coeff d m} {r : ℕ} {M : ℝ}
    (hs : SmoothCoefficients A) (hb : CoefficientBound (r + 1) M A) (i : Fin d) :
    CoefficientBound r M (coefficientPhase i A) := by
  intro k hk x hx j l α β
  let f := fun y : Point d => A y j l α β
  have hf : ContDiff ℝ ∞ f := hs.2 j l α β
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (basis i)) x‖ ≤ M
  refine (norm_iteratedFDeriv_clm_apply_const hf'.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, show ‖basis i‖ = 1 by simp [basis, PiLp.norm_single], one_mul]
  exact hb (k + 1) (Nat.succ_le_succ hk) x hx j l α β

private theorem coefficientOnLp_bound {A : Coeff d m} {M : ℝ} (hs : SmoothCoefficients A)
    (hm : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) :
    ‖coefficientOnLp hs hm hb n‖ ≤ ((d : ℝ) * m) ^ 2 * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro W
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientOnLp_ae hs hm hb n W] with z hz
  rw [hz]
  exact coefficientMap_bound hm (coefficient_bound_zero hs hb (z.1 - z.2 • n)) (W z)

private theorem coefficient_phaseMultiplier {A : Coeff d m} {M : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (n : Point d) (q : ℕ)
    (hb : CoefficientBound q M A) :
    PhaseMultiplier d m q (((d : ℝ) * m) ^ 2 * M)
      (coefficientOnLp hs hm (fun k hk => hb k (hk.trans (Nat.zero_le q))) n) := by
  induction q generalizing A with
  | zero => exact coefficientOnLp_bound _ _ _ _
  | succ q ih =>
    refine ⟨coefficientOnLp_bound _ _ _ _, fun i => ?_⟩
    have hP := coefficientPhase_budget hs hb i
    let D := coefficientOnLp (coefficientPhase_smooth hs i) hm
      (fun k hk => hP k (hk.trans (Nat.zero_le q))) n
    refine ⟨D, fun W => coefficientCommutator_limit hs hm _ n i W hm _, ?_,
      ih (coefficientPhase_smooth hs i) hP⟩
    exact fun h hh _ W => coefficientCommutator_bound hs hm hb (Nat.succ_le_succ (Nat.zero_le q))
      n i hh W

private def phaseEnergyConstant (ℓ C : ℝ) : ℕ → ℝ
  | 0 => ℓ⁻¹
  | q + 1 =>
    let a := phaseEnergyConstant ℓ C q
    max a (max (ℓ⁻¹ * (1 + C * a)) (a * (1 + 2 ^ q * (C * a))))

private theorem phaseEnergyConstant_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (C : ℝ) (q : ℕ) :
    0 < phaseEnergyConstant ℓ C q := by
  induction q with
  | zero => exact inv_pos.mpr hℓ
  | succ q ih => exact ih.trans_le (le_max_left _ _)

/-- The variational inverse preserves finite phase regularity. -/
private theorem phaseEnergy_regular {A : Coeff d m} {ℓ M C : ℝ}
    (hs : SmoothCoefficients A) (he : Elliptic ℓ A) (hm : 0 ≤ M) (hb : CoefficientBound 0 M A)
    {bc : BoundaryCondition} {n : Point d} (q : ℕ)
    (hT : PhaseMultiplier d m q C (coefficientOnLp hs hm hb n))
    {B : ℝ} {F W : LiftLp d m} (hF : PhaseRegular d m q B F)
    (hW : LiftEnergyEq bc A n F W) :
    PhaseRegular d m q (phaseEnergyConstant ℓ C q * B) W := by
  induction q generalizing B F W with
  | zero =>
    exact energy_norm he.1 ((coefficientOnLp_coercive hs hm hb he n W).trans_eq
      (energyEquation_inner hs hm hb n hW W hW.1)) |>.trans
      (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr he.1.le))
  | succ q ih =>
    let a := phaseEnergyConstant ℓ C q
    let b := phaseEnergyConstant ℓ C (q + 1)
    have ha : 0 < a := phaseEnergyConstant_pos he.1 C q
    have hB : 0 ≤ B := (norm_nonneg F).trans hF.1
    have hC : 0 ≤ C := (norm_nonneg _).trans hT.1
    have hqa : a ≤ b := le_max_left _ _
    have hqb : ℓ⁻¹ * (1 + C * a) ≤ b := (le_max_left _ _).trans (le_max_right _ _)
    have hqc : a * (1 + 2 ^ q * (C * a)) ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    have hTq := phaseMultiplier_order_mono hT
    have hWq : PhaseRegular d m q (a * B) W :=
      ih hTq (phaseRegular_order_mono hF) hW
    refine ⟨(phaseRegular_norm hWq).trans (mul_le_mul_of_nonneg_right hqa hB), fun i => ?_⟩
    obtain ⟨F', hFl, hFb, hFr⟩ := hF.2 i
    obtain ⟨D, hDl, hDb, hDr⟩ := hT.2 i
    obtain ⟨V, hV, hVl⟩ := phaseQuotient_limit hs hm hb he hW i (hFl.sub (hDl W))
    have hload := phaseRegular_sub hFr (phaseRegular_mul hWq hDr)
    have hVr := ih hTq hload hV
    refine ⟨V, hVl, fun h hh hh' => ?_, phaseRegular_bound_mono ?_ hVr⟩
    · have hdiff := (norm_sub_le _ _).trans (add_le_add (hFb h hh hh')
        ((hDb h hh hh' W).trans (mul_le_mul_of_nonneg_left (phaseRegular_norm hWq) hC)))
      refine (phaseQuotient_bound hs hm hb he hW i h).trans
        ((mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr he.1.le)).trans ?_)
      change ℓ⁻¹ * (B + C * (a * B)) ≤ b * B
      calc
        _ = (ℓ⁻¹ * (1 + C * a)) * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hqb hB
    · change a * (B + 2 ^ q * (C * (a * B))) ≤ b * B
      calc
        _ = (a * (1 + 2 ^ q * (C * a))) * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hqc hB

private theorem phaseRegular_all_jets {W : LiftLp d m}
    (hW : ∀ q, ∃ B, PhaseRegular d m q B W) :
    ∃ J : List (Fin d) → LiftLp d m, J [] = W ∧
      (∀ w i, LiftWeakStep (some i) (J w) (J (i :: w))) ∧
      ∀ r B, PhaseRegular d m r B W → ∀ w, w.length ≤ r → ‖J w‖ ≤ B := by
  classical
  let S := {V : LiftLp d m // ∀ q, ∃ B, PhaseRegular d m q B V}
  have hnext (V : S) (i : Fin d) : ∃ D : S,
      Tendsto (fun h => phaseQuotient i h V.val) (𝓝[≠] (0 : ℝ)) (𝓝 D.val) := by
    obtain ⟨B, hB⟩ := V.property 1
    obtain ⟨D, hl, _, _⟩ := hB.2 i
    refine ⟨⟨D, fun q => ?_⟩, hl⟩
    obtain ⟨C, hC⟩ := V.property (q + 1)
    obtain ⟨D', hl', _, hq⟩ := hC.2 i
    exact ⟨C, tendsto_nhds_unique hl' hl ▸ hq⟩
  choose next hn using hnext
  let jet : List (Fin d) → S := List.rec ⟨W, hW⟩ (fun i _ V => next V i)
  let J : List (Fin d) → LiftLp d m := fun w => (jet w).val
  refine ⟨J, rfl, fun w i => phaseWeakStep i (hn (jet w) i), ?_⟩
  intro r B hR
  have hjet (w : List (Fin d)) (q : ℕ) (hw : w.length + q = r) :
      PhaseRegular d m q B (J w) := by
    induction w generalizing q with
    | nil =>
      simp only [List.length_nil, zero_add] at hw
      subst q
      exact hR
    | cons i w ih =>
      have hlen : w.length + (q + 1) = r := by simp only [List.length_cons] at hw; omega
      obtain ⟨D, hl, _, hD⟩ := (ih (q + 1) hlen).2 i
      change PhaseRegular d m q B (next (jet w) i).val
      exact tendsto_nhds_unique hl (hn (jet w) i) ▸ hD
  exact fun w hw => phaseRegular_norm
    (hjet w (r - w.length) (Nat.add_sub_of_le hw))

/-- Phase difference quotients give every weak phase jet with the fixed-order estimate. -/
public theorem LiftEnergyPhase.phaseCore : LiftEnergyPhase.Stmt := by
  intro d r _ m ℓ M hℓ hM
  let C₀ := ((d : ℝ) * m) ^ 2 * M
  refine ⟨phaseEnergyConstant ℓ C₀ r * ((m : ℝ) + 1), by
    exact mul_pos (phaseEnergyConstant_pos hℓ C₀ r) (by positivity), ?_⟩
  intro A he hs hb bc n G hG hg W hW
  have hF (q : ℕ) : PhaseRegular d m q ((m : ℝ) * liftFluxJet G q) (hg.toLp (liftStack G)) :=
    flux_phaseRegular hG [] (by simp) hg
  have hlevels (q : ℕ) (D : ℝ) (hD : 0 ≤ D) (hq : CoefficientBound q D A) :
      PhaseRegular d m q
        (phaseEnergyConstant ℓ (((d : ℝ) * m) ^ 2 * D) q * ((m : ℝ) * liftFluxJet G q)) W :=
    phaseEnergy_regular hs he hD _ q (coefficient_phaseMultiplier hs hD n q hq) (hF q) hW
  have hAll (q : ℕ) : ∃ B, PhaseRegular d m q B W := by
    obtain ⟨D, hD, hq⟩ := finiteCoefficient hs q
    exact ⟨_, hlevels q D hD hq⟩
  obtain ⟨J, hJ, hstep, hbound⟩ := phaseRegular_all_jets hAll
  refine ⟨J, hJ, hstep, fun w hw => (hbound r _ (hlevels r M hM hb) w hw).trans ?_⟩
  have hG0 : 0 ≤ liftFluxJet G r := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hC := (phaseEnergyConstant_pos hℓ C₀ r).le
  change phaseEnergyConstant ℓ C₀ r * ((m : ℝ) * liftFluxJet G r) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC) hG0

private theorem projectedGradient_normal {n : Point d} (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (z : Point d × ℝ) :
    (∑ i, n i • liftDeriv n i v z) = -fderiv ℝ v z (0, 1) := by
  have hn' : ∑ i, n i * n i = 1 := by
    simpa [pow_two, hn] using (EuclideanSpace.real_norm_sq_eq n).symm
  have hsum : ∑ i, n i • basis i = n := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
  have hproj (i : Fin d) : project n (basis i) = basis i - n i • n := by
    simp [project, basis, EuclideanSpace.inner_single_right]
  have hfirst : ∑ i, n i • project n (basis i) = 0 := by
    simp only [hproj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, hn',
      one_smul, sub_self]
  have hsecond : ∑ i, n i * (-n i) = -1 := by
    simp only [mul_neg, Finset.sum_neg_distrib, hn']
  have hdir : (∑ i, n i • (project n (basis i), -n i)) = ((0 : Point d), (-1 : ℝ)) := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ i, n i • (project n (basis i), -n i)) = 0
      rw [map_sum]
      exact hfirst
    · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ i, n i • (project n (basis i), -n i)) = -1
      rw [map_sum]
      exact hsecond
  simp only [liftDeriv, ← map_smul, ← map_sum, hdir]
  rw [show ((0 : Point d), (-1 : ℝ)) = -((0 : Point d), (1 : ℝ)) by simp, map_neg]

private theorem projectedGradient_tangent (n : Point d) (v : LiftFunction d m)
    (i : Fin d) (z : Point d × ℝ) :
    liftDeriv n i v z + n i • fderiv ℝ v z (0, 1) =
      fderiv ℝ v z (project n (basis i), 0) := by
  simp only [liftDeriv, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The projected curl gives the depth derivative of the tangential gradient
before passing to the closed gradient space. -/
private theorem projectedGradient_depth_curl (n : Point d) (hn : ‖n‖ = 1)
    {v : LiftFunction d m} {z : Point d × ℝ} (hv : ContDiffAt ℝ ∞ v z) (i : Fin d) :
    fderiv ℝ (fun y => liftDeriv n i v y -
      n i • ∑ j, n j • liftDeriv n j v y) z (0, 1) =
      -fderiv ℝ (fun y => ∑ j, n j • liftDeriv n j v y) z (project n (basis i), 0) := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ v) z := hv.fderiv_right (by simp)
  have hD := hs.differentiableAt (by simp)
  have hd (a : Point d × ℝ) :
      fderiv ℝ (fun y => fderiv ℝ v y a) z =
        (ContinuousLinearMap.apply ℝ (Value m) a).comp (fderiv ℝ (fderiv ℝ v) z) :=
    ((ContinuousLinearMap.apply ℝ (Value m) a).hasFDerivAt.comp z hD.hasFDerivAt).fderiv
  simp_rw [projectedGradient_normal hn, smul_neg, sub_neg_eq_add, projectedGradient_tangent]
  change fderiv ℝ (fun y => fderiv ℝ v y (project n (basis i), 0)) z (0, 1) =
    -fderiv ℝ (-(fun y => fderiv ℝ v y (0, 1))) z (project n (basis i), 0)
  rw [fderiv_neg, neg_apply, neg_neg, hd, hd]
  exact hv.isSymmSndFDerivAt (by simp) _ _

/-- Solving the normal block recovers the normal derivative from the tangential
divergence and the coefficient, tangential-gradient, and load derivatives. -/
private theorem solved_normal_block {A : Coeff d m} {ℓ : ℝ} (he : Elliptic ℓ A)
    (x : Point d) (n : Point d) (hn : ‖n‖ = 1)
    (divP dG : Value m) (dS dBW : FluxVec d m) :
    ∃! dR : Value m,
      normalContract n (coefficientMap A x (normalInsert n dR)) =
        divP - normalContract n (coefficientMap A x dS) - normalContract n dBW + dG ∧
      ‖dR‖ ≤ ℓ⁻¹ *
        (‖divP‖ + ‖normalContract n (coefficientMap A x dS)‖ + ‖normalContract n dBW‖ + ‖dG‖) := by
  let b := divP - normalContract n (coefficientMap A x dS) - normalContract n dBW + dG
  let H := normalBlock (A x) n
  let u : Value m := vec (H⁻¹.mulVec fun α => b α)
  have hH := (CellNormalInverse.proof d m ℓ (A x) he.1 (fun _ ξ => (he.2 x ξ).1) n hn).1
  have hu := normalBlock_solve he x n hn b
  refine ⟨u, ⟨hu.1, hu.2.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr he.1.le))⟩, ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  · intro v hv
    have hh := hv.1.trans hu.1.symm
    rw [normalBlock_action, normalBlock_action] at hh
    have hmul := WithLp.toLp_injective 2 hh
    have hsolve := congrArg (fun f : Fin m → ℝ => H⁻¹.mulVec f) hmul
    change H⁻¹.mulVec (H.mulVec fun α => v α) =
      H⁻¹.mulVec (H.mulVec fun α => u α) at hsolve
    have hprod : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH
    simp only [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec] at hsolve
    exact PiLp.ext (congrFun hsolve)

private theorem scalarField_memLp {a : Point d × ℝ → ℝ} (ha : Continuous a)
    {C : ℝ} (hC : ∀ z, ‖a z‖ ≤ C) (W : LiftLp d m) :
    MemLp (fun z => a z • W z) 2 (cylinderMeasure d) := by
  refine (Lp.memLp W).of_le_mul (c := C) (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable W)) ?_
  exact ae_of_all _ fun z => by
    change ‖a z • W z‖ ≤ C * ‖W z‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private theorem weakStep_scalar_product (i : Option (Fin d))
    {a : Point d × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t ≥ 0, Periodic (fun x => a (x, t)))
    {C D : ℝ} (hC : ∀ z, ‖a z‖ ≤ C) (hD : ∀ z, ‖fderiv ℝ a z (liftAxis i)‖ ≤ D)
    {W V : LiftLp d m} (hW : LiftWeakStep i W V) :
    let u (z : Point d × ℝ) := a z • W z
    let v (z : Point d × ℝ) := a z • V z + fderiv ℝ a z (liftAxis i) • W z
    ∃ (hu : MemLp u 2 (cylinderMeasure d)) (hv : MemLp v 2 (cylinderMeasure d)),
      LiftWeakStep i (hu.toLp u) (hv.toLp v) := by
  let da := fun z => fderiv ℝ a z (liftAxis i)
  have hda : Continuous da := (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  let hu := scalarField_memLp ha.continuous hC W
  let hv := scalarField_memLp ha.continuous hC V
  let hd := scalarField_memLp hda hD W
  let hsum := hv.add hd
  refine ⟨hu, hsum, ?_⟩
  intro ψ hψ hper hsupport
  obtain ⟨p, q, hp', hz⟩ := hsupport
  obtain ⟨U, hU, hsub, hU'⟩ := hψ
  let η := fun z => a z • ψ z
  have hη : SmoothNear (cylinder d) η :=
    ⟨U, hU, hsub, ha.contDiffOn.smul hU'⟩
  have hηper : ∀ t ≥ 0, Periodic (fun x => η (x, t)) := by
    intro t ht x k
    change a (x + lattice k, t) • ψ (x + lattice k, t) = a (x, t) • ψ (x, t)
    exact congrArg₂ (· • ·) (hp t ht x k) (hper t ht x k)
  have hηsupport : ∃ p q : ℝ, 0 < p ∧ ∀ x t, t ∉ Icc p q → η (x, t) = 0 :=
    ⟨p, q, hp', fun x t ht => by simp [η, hz x t ht]⟩
  have hw := hW η hη hηper hηsupport
  let g := fun z => fderiv ℝ ψ z (liftAxis i)
  have hψ' : ContDiffOn ℝ ∞ ψ (depthInterior d) :=
    hU'.mono fun z hz' => hsub (show 0 ≤ z.2 from (show 0 < z.2 from hz').le)
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) (depthInterior d) :=
    hψ'.fderiv_of_isOpen (depthInterior_open d) (by simp)
  have hg := compactDepth_memLp hp' (hfd.continuousOn.clm_apply continuousOn_const) (f := g)
    (fun z hzo => by
      have he : ψ =ᶠ[𝓝 z] (0 : Point d × ℝ → FluxVec d m) :=
        Filter.mem_of_superset ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hzo)
          (fun y hy => hz y.1 y.2 hy)
      change fderiv ℝ ψ z (liftAxis i) = 0
      rw [he.fderiv_eq, fderiv_zero]
      rfl)
  have hψLp := compactDepth_memLp hp' hψ'.continuousOn (fun z hzo => hz z.1 z.2 hzo)
  have hi₁ := (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hg.toLp _)).congr
    (hg.coeFn_toLp.mono fun z hz' => congrArg (inner ℝ (hu.toLp _ z)) hz')
  have hi₂ := (L2.integrable_inner (𝕜 := ℝ) (hsum.toLp _) (hψLp.toLp _)).congr
    (hψLp.coeFn_toLp.mono fun z hz' => congrArg (inner ℝ (hsum.toLp _ z)) hz')
  refine ⟨hi₁, hi₂, ?_⟩
  let P := fun z => inner ℝ (hu.toLp _ z) (g z)
  let Q := fun z => inner ℝ (hd.toLp _ z) (ψ z)
  let R := fun z => inner ℝ (hv.toLp _ z) (ψ z)
  have hQ : Integrable Q (cylinderMeasure d) :=
    (L2.integrable_inner (𝕜 := ℝ) (hd.toLp _) (hψLp.toLp _)).congr
      (hψLp.coeFn_toLp.mono fun z hz' => congrArg (inner ℝ (hd.toLp _ z)) hz')
  have hR : Integrable R (cylinderMeasure d) :=
    (L2.integrable_inner (𝕜 := ℝ) (hv.toLp _) (hψLp.toLp _)).congr
      (hψLp.coeFn_toLp.mono fun z hz' => congrArg (inner ℝ (hv.toLp _ z)) hz')
  have hleft : (fun z => inner ℝ (W z) (fderiv ℝ η z (liftAxis i))) =ᵐ[cylinderMeasure d] P + Q := by
    filter_upwards [ae_depthInterior d, hu.coeFn_toLp, hd.coeFn_toLp] with z ht hz' hdz
    have hψd := (hψ'.differentiableOn (by simp)).differentiableAt ((depthInterior_open d).mem_nhds ht)
    change inner ℝ (W z) (fderiv ℝ (fun y => a y • ψ y) z (liftAxis i)) = P z + Q z
    rw [fderiv_fun_smul (ha.differentiable (by simp) z) hψd]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right, P, Q, hz', hdz,
      real_inner_smul_left, g, da]
  have hright : (fun z => inner ℝ (V z) (η z)) =ᵐ[cylinderMeasure d] R := by
    filter_upwards [hv.coeFn_toLp] with z hz'
    simp [η, R, hz', real_inner_smul_left, real_inner_smul_right]
  have hresult : (fun z => inner ℝ (hsum.toLp _ z) (ψ z)) =ᵐ[cylinderMeasure d] R + Q := by
    filter_upwards [hsum.coeFn_toLp, hv.coeFn_toLp, hd.coeFn_toLp] with z hsum' hv' hd'
    simp only [Pi.add_apply, R, Q, hsum', hv', hd', inner_add_left]
  have he := hw.2.2
  have hP : Integrable P (cylinderMeasure d) := hi₁
  rw [integral_congr_ae hleft, integral_congr_ae hright] at he
  change (∫ z, P z + Q z ∂cylinderMeasure d) = -∫ z, R z ∂cylinderMeasure d at he
  rw [integral_add hP hQ] at he
  change (∫ z, P z ∂cylinderMeasure d) =
    -(∫ z, inner ℝ (hsum.toLp _ z) (ψ z) ∂cylinderMeasure d)
  rw [integral_congr_ae hresult]
  change (∫ z, P z ∂cylinderMeasure d) = -(∫ z, R z + Q z ∂cylinderMeasure d)
  rw [integral_add hR hQ]
  linarith

end BoundaryLayers
