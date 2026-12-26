/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! NOTE §5, using the lifted equations of SZ17 L565–585
and SZ16 L2257–2266. -/

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff BigOperators Topology

noncomputable section
namespace BoundaryLayers

private def positivePart {F : Type*} [Zero F] (f : ℝ → F) : ℝ → F :=
  (Ioi (0 : ℝ)).indicator f

private theorem fourier_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {f : ℝ → F} (hf : Integrable f) (τ : ℝ) :
    L ((𝓕 f) τ) = (𝓕 (fun t => L (f t))) τ := by
  simp only [Real.fourier_real_eq, Circle.smul_def, ← L.map_smul]
  rw [L.integral_comp_comm]
  have hc : Continuous (fun t : ℝ => (Real.fourierChar (-(t * τ)) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.mul continuous_const).neg)
  exact hf.bdd_smul 1 hc.aestronglyMeasurable (Eventually.of_forall fun t => by simp)

private theorem fourier_half_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f g : ℝ → F}
    (hd : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hf : IntegrableOn f (Ioi (0 : ℝ))) (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (τ : ℝ) :
    (𝓕 (positivePart g)) τ =
      (2 * (Real.pi : ℂ) * τ * Complex.I) • (𝓕 (positivePart f)) τ - f 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * τ * Complex.I
  let e : ℝ → ℂ := fun t => Complex.exp (-c * t)
  have he (t : ℝ) : HasDerivAt e (-c * e t) t := by
    have h := ((Complex.hasDerivAt_exp (-c * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul (-c))).comp_ofReal
    simpa [e, mul_comm] using h
  have hnorm (t : ℝ) : ‖e t‖ = 1 := by
    simp [e, c, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hec : Continuous e := continuous_iff_continuousAt.mpr
    fun t => (he t).continuousAt
  have hfe : IntegrableOn (fun t => e t • f t) (Ioi (0 : ℝ)) :=
    hf.bdd_smul 1 hec.aestronglyMeasurable (Eventually.of_forall fun t => (hnorm t).le)
  have hge : IntegrableOn (fun t => e t • g t) (Ioi (0 : ℝ)) :=
    hg.bdd_smul 1 hec.aestronglyMeasurable (Eventually.of_forall fun t => (hnorm t).le)
  have hde (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun x => e x • f x)
        ((-c) • (e t • f t) + e t • g t) t := by
    change HasDerivAt (e • f) _ t
    simpa [mul_smul, add_comm] using (he t).smul (hd t ht)
  have hi := (hfe.smul (-c)).add hge
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hde t (le_of_lt ht)) hi hfe
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hde t ht) hi hlim
  change (∫ t in Ioi (0 : ℝ), ((-c) • (fun t => e t • f t) + (fun t => e t • g t)) t) = _ at h
  rw [integral_add' (hfe.smul (-c)) hge] at h
  simp only [Pi.smul_apply, integral_smul] at h
  have hfour (u : ℝ → F) : (𝓕 (positivePart u)) τ =
      ∫ t in Ioi (0 : ℝ), e t • u t := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [positivePart, indicator_of_mem ht, e, c]
      congr 1
      push_cast
      ring
    · simp [positivePart, indicator_of_notMem ht]
  rw [hfour f, hfour g]
  have he0 : e 0 = 1 := by simp [e]
  rw [he0, one_smul, zero_sub, neg_smul] at h
  change -(c • ∫ t in Ioi (0 : ℝ), e t • f t) +
    (∫ t in Ioi (0 : ℝ), e t • g t) = -f 0 at h
  change _ = c • _ - _
  rw [sub_eq_add_neg, ← h]
  abel

private theorem kernel_depth {d m : ℕ} (hAction : PhaseKernelAction.Stmt)
    (A : Coeff d m) (n : Point d) (v : LiftFunction d m)
    (ha : SmoothCoefficients A) (hv : LiftClass n v)
    (eps : ℝ) (s : ℤ) (heps : 0 < eps) 
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hL : PhaseKernelRep A eps s L)
    (E Q : ℝ → PhaseSeq d (PhaseGrad d m))
    (hrep : ∀ t > 0, PhaseRep eps s (phaseE n v t) (E t) ∧
        PhaseRep eps s (phaseQ A n v t) (Q t))
    (hzero : ∀ t ≤ 0, E t = 0 ∧ Q t = 0) :
    ∀ t, L (E t) = Q t := by
  intro t
  by_cases ht : 0 < t
  · let e : Point d → Vec (Fin d × Fin m) :=
      fun y => vec fun a => liftDeriv n a.1 v (y + t • n, t) a.2
    have hr (i : Fin d) : TorusSmooth (fun y => liftDeriv n i v (y, t)) :=
      TailAux.sliceSmooth (TailAux.nearDirection hv.1 _)
        (TailAux.directionPeriodic hv.1 hv.2.1 _) ht.le
    have hs : TorusSmooth e := by
      refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
      · rintro ⟨i, α⟩
        exact (EuclideanSpace.proj α).contDiff.comp
          ((hr i).1.comp (contDiff_id.add contDiff_const))
      · intro y k
        apply PiLp.ext
        rintro ⟨i, α⟩
        change liftDeriv n i v (y + lattice k + t • n, t) α = _
        rw [add_right_comm y]
        exact congrArg (fun x : Value m => x α) ((hr i).2 (y + t • n) k)
    have hq : actOnGradient A e = fun y =>
        vec fun a : Fin d × Fin m => liftFlux A n v a.1 (y + t • n, t) a.2 := by
      funext y
      apply PiLp.ext
      rintro ⟨i, α⟩
      simp [actOnGradient, liftFlux, e, vec]
    have h := hAction A eps s ha heps L hL e hs (E t) (hrep t ht).1
    rw [hq] at h
    apply lp.ext
    funext k
    exact (h k).trans ((hrep t ht).2 k).symm
  · rw [(hzero t (le_of_not_gt ht)).1, (hzero t (le_of_not_gt ht)).2, map_zero]

private theorem weighted_mode {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (eps : ℝ) (s : ℤ) (heps : 0 < eps)
    (X : ℝ → PhaseSeq d F) (u : ℝ → PhaseMode d → F) (hX : Integrable X)
    (hr : ∀ t > 0, PhaseRep eps s (u t) (X t))
    (hz : ∀ t ≤ 0, X t = 0) (k : PhaseMode d) :
    IntegrableOn (fun t => u t k) (Ioi (0 : ℝ)) ∧
    ∀ τ, (𝓕 X) τ k = phaseWeight eps s k • (𝓕 (positivePart (fun t => u t k))) τ := by
  let w := phaseWeight eps s k
  have hw : 0 < w := by
    dsimp [w, phaseWeight]
    positivity
  let eval : PhaseSeq d F →L[ℂ] F := lp.evalCLM ℂ _ 2 k
  have hd : (fun t => eval (X t)) = fun t => w • positivePart (fun t => u t k) t := by
    funext t
    by_cases ht : 0 < t
    · change X t k = _
      simpa [positivePart, ht, w] using hr t ht k
    · change X t k = _
      simp [positivePart, ht, hz t (le_of_not_gt ht)]
  have hi : Integrable (fun t => eval (X t)) := eval.integrable_comp hX
  rw [hd] at hi
  have hu : Integrable (positivePart (fun t => u t k)) := by
    have h := hi.smul w⁻¹
    have he : w⁻¹ • (fun t => w • positivePart (fun t => u t k) t) =
        positivePart (fun t => u t k) := by
      funext t
      simp [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hw.ne']
    rwa [he] at h
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hu, fun τ => ?_⟩
  have h := fourier_clm eval hX τ
  rw [hd] at h
  change (𝓕 X) τ k = _ at h
  rw [h]
  exact (fourier_clm ((w : ℂ) • ContinuousLinearMap.id ℂ F) hu τ).symm

private def normalCLM {d m : ℕ} (a : Point d) :
    PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseNormal a
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨i, α⟩
        simp [phaseNormal, mul_add]
      map_smul' := by
        intro c x
        apply PiLp.ext
        rintro ⟨i, α⟩
        simp [phaseNormal, mul_left_comm] }

private def contractCLM {d m : ℕ} (a : Point d) :
    PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseContract a
      map_add' := by
        intro x y
        apply PiLp.ext
        intro α
        simp [phaseContract, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro α
        simp [phaseContract, mul_left_comm, Finset.mul_sum] }

private theorem contract_normal {d m : ℕ} (a b : Point d) (x : PhaseVec (Fin m)) :
    phaseContract a (phaseNormal b x) = (inner ℝ a b : ℂ) • x := by
  apply PiLp.ext
  intro α
  simp [phaseContract, phaseNormal, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem normal_sub {d m : ℕ} (a b : Point d) (r : ℝ) (x : PhaseVec (Fin m)) :
    phaseNormal (a - r • b) x = phaseNormal a x - r • phaseNormal b x := by
  apply PiLp.ext
  rintro ⟨i, α⟩
  simp [phaseNormal, sub_mul, mul_assoc]

private theorem contract_sub {d m : ℕ} (a b : Point d) (r : ℝ) (x : PhaseGrad d m) :
    phaseContract (a - r • b) x = phaseContract a x - r • phaseContract b x := by
  apply PiLp.ext
  intro α
  simp [phaseContract, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem project_normal {d m : ℕ} (n : Point d) (k : PhaseMode d) (τ : ℝ)
    (h : phaseXi n k τ ≠ 0) (x : PhaseVec (Fin m)) :
    phaseProj n k τ (phaseNormal (phaseXi n k τ) x) = phaseNormal (phaseXi n k τ) x := by
  rw [phaseProj, contract_normal, real_inner_self_eq_norm_sq]
  let L : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM (phaseXi n k τ)
  change (‖phaseXi n k τ‖ ^ 2)⁻¹ • L ((‖phaseXi n k τ‖ ^ 2 : ℝ) • x) = L x
  rw [L.map_smul_of_tower, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)), one_smul]

private theorem positive_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F →L[ℂ] G) (f : ℝ → F) :
    positivePart (fun t => L (f t)) = fun t => L (positivePart f t) := by
  funext t
  by_cases ht : 0 < t <;> simp [positivePart, ht]

private theorem fourier_half_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {f : ℝ → F} (hf : IntegrableOn f (Ioi (0 : ℝ))) (τ : ℝ) :
    (𝓕 (positivePart (fun t => L (f t)))) τ = L ((𝓕 (positivePart f)) τ) := by
  rw [positive_map]
  exact (fourier_clm L ((integrable_indicator_iff measurableSet_Ioi).mpr hf) τ).symm

private theorem fourier_half_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f g : ℝ → F}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) (hg : IntegrableOn g (Ioi (0 : ℝ))) (τ : ℝ) :
    (𝓕 (positivePart (fun t => f t - g t))) τ =
      (𝓕 (positivePart f)) τ - (𝓕 (positivePart g)) τ := by
  have he : positivePart (fun t => f t - g t) =
      fun t => positivePart f t - positivePart g t := by
    funext t
    by_cases ht : 0 < t <;> simp [positivePart, ht]
  rw [he]
  simp only [Real.fourier_real_eq, smul_sub, positivePart]
  have h (u : ℝ → F) (hu : IntegrableOn u (Ioi (0 : ℝ))) :
      Integrable (fun t : ℝ => Real.fourierChar (-(t * τ)) • (Ioi (0 : ℝ)).indicator u t) := by
    have hc : Continuous (fun t : ℝ => (Real.fourierChar (-(t * τ)) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const).neg)
    simp only [Circle.smul_def]
    change Integrable ((fun t : ℝ => (Real.fourierChar (-(t * τ)) : ℂ)) •
      (Ioi (0 : ℝ)).indicator u)
    exact
      ((integrable_indicator_iff measurableSet_Ioi).mpr hu).bdd_smul
        1 hc.aestronglyMeasurable (Eventually.of_forall fun t => by simp)
  rw [integral_sub (h f hf) (h g hg)]

private theorem smooth_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    ∀ t ≥ 0, HasDerivAt f (deriv f t) t := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  intro t ht
  exact ((h.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)).hasDerivAt

private theorem nonzero_project {d : ℕ} {n : Point d} (hn : Diophantine n)
    (k : PhaseMode d) (hk : k ≠ 0) : project n (phaseFreq k) ≠ 0 := by
  obtain ⟨_, κ, hκ, hD⟩ := hn
  have hlat : lattice k ≠ 0 := by
    intro h
    apply hk
    funext i
    have hi := congrArg (fun x : Point d => x i) h
    simpa [lattice, vec] using hi
  have hpos : 0 < ‖project n (lattice k)‖ :=
    (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hlat) _)).trans_le (hD k hk)
  have hp : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [phaseFreq, project, real_inner_smul_right, smul_sub, smul_smul]
  rw [hp]
  exact smul_ne_zero (by positivity : (2 * Real.pi) ≠ 0) (norm_pos_iff.mp hpos)

private theorem project_inner {d : ℕ} {n a : Point d} (hn : ‖n‖ = 1) :
    inner ℝ (project n a) n = 0 ∧
    inner ℝ (project n a) a = ‖project n a‖ ^ 2 := by
  have h : inner ℝ (project n a) n = 0 := by
    simp [project, inner_sub_left, real_inner_smul_left,
      hn, real_inner_comm n a]
  refine ⟨h, ?_⟩
  calc
    _ = inner ℝ (project n a) (a - inner ℝ n a • n) := by
      rw [inner_sub_right, real_inner_smul_right, h, mul_zero, sub_zero]
    _ = _ := real_inner_self_eq_norm_sq _

private theorem xi_nonzero {d : ℕ} {n : Point d} (hn : Diophantine n)
    (k : PhaseMode d) (hk : k ≠ 0) (τ : ℝ) :
    phaseXi n k τ ≠ 0 := by
  intro hz
  have h := congrArg (fun x => inner ℝ (project n (phaseFreq k)) x) hz
  rw [phaseXi, ite_eq_right hk, inner_sub_right, real_inner_smul_right,
    (project_inner hn.1).1, (project_inner hn.1).2, mul_zero, sub_zero, inner_zero_right] at h
  exact (pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero_project hn k hk))) h

private theorem positive_congr {F : Type*} [Zero F] {f g : ℝ → F}
    (h : ∀ t > 0, f t = g t) : positivePart f = positivePart g := by
  funext t
  by_cases ht : 0 < t <;> simp [positivePart, ht, h]

private theorem mode_potential_integrable {d m : ℕ} {n : Point d}
    (hn : ‖n‖ = 1) (a : Point d) (hb : project n a ≠ 0)
    (u : ℝ → PhaseVec (Fin m)) (e : ℝ → PhaseGrad d m)
    (he : IntegrableOn e (Ioi (0 : ℝ)))
    (hgrad : ∀ t > 0, e t = Complex.I • phaseNormal a (u t) -
      phaseNormal n (deriv u t)) :
    IntegrableOn u (Ioi (0 : ℝ)) := by
  let b := project n a
  let C : Point d → PhaseGrad d m →L[ℂ] PhaseVec (Fin m) := contractCLM
  let N : Point d → PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM
  have hb0 : inner ℝ b n = 0 := (project_inner hn).1
  have hba : inner ℝ b a = ‖b‖ ^ 2 := (project_inner hn).2
  let c : ℂ := Complex.I * (inner ℝ b a : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    rw [hba]
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
  have hce t (ht : 0 < t) : C b (e t) = c • u t := by
    rw [hgrad t ht]
    change C b (Complex.I • N a (u t) - N n (deriv u t)) = _
    rw [map_sub, map_smul]
    change Complex.I • phaseContract b (phaseNormal a (u t)) -
      phaseContract b (phaseNormal n (deriv u t)) = _
    rw [contract_normal, contract_normal, hb0]
    simp [c, mul_smul]
  have hi : IntegrableOn (fun t => (c⁻¹ • C b) (e t)) (Ioi (0 : ℝ)) :=
    (c⁻¹ • C b).integrable_comp he
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro t ht
  change c⁻¹ • C b (e t) = u t
  rw [hce t ht, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem mode_deriv_integrable {d m : ℕ} {n : Point d}
    (hn : ‖n‖ = 1) (a : Point d)
    (u : ℝ → PhaseVec (Fin m)) (e : ℝ → PhaseGrad d m)
    (hu : IntegrableOn u (Ioi (0 : ℝ))) (he : IntegrableOn e (Ioi (0 : ℝ)))
    (hgrad : ∀ t > 0, e t = Complex.I • phaseNormal a (u t) -
      phaseNormal n (deriv u t)) :
    IntegrableOn (deriv u) (Ioi (0 : ℝ)) := by
  let C : Point d → PhaseGrad d m →L[ℂ] PhaseVec (Fin m) := contractCLM
  let N : Point d → PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM
  have hne t (ht : 0 < t) :
      deriv u t = (Complex.I * (inner ℝ n a : ℂ)) • u t - C n (e t) := by
    rw [hgrad t ht]
    change _ = _ - C n (Complex.I • N a (u t) - N n (deriv u t))
    rw [map_sub, map_smul]
    change _ = _ - (Complex.I • phaseContract n (phaseNormal a (u t)) -
      phaseContract n (phaseNormal n (deriv u t)))
    rw [contract_normal, contract_normal, real_inner_self_eq_norm_sq, hn]
    simp [mul_smul]
  have hi : IntegrableOn (fun t => (Complex.I * (inner ℝ n a : ℂ)) • u t - C n (e t))
      (Ioi (0 : ℝ)) := (hu.smul (Complex.I * (inner ℝ n a : ℂ))).sub ((C n).integrable_comp he)
  exact hi.congr_fun (fun t ht => (hne t ht).symm) measurableSet_Ioi

private theorem gradient_transform {d m : ℕ} (n a : Point d)
    (u : ℝ → PhaseVec (Fin m)) (e : ℝ → PhaseGrad d m)
    (hs : SmoothNear (Ici (0 : ℝ)) u)
    (hu : IntegrableOn u (Ioi (0 : ℝ))) (hd : IntegrableOn (deriv u) (Ioi (0 : ℝ)))
    (hgrad : ∀ t > 0, e t = Complex.I • phaseNormal a (u t) -
      phaseNormal n (deriv u t)) (τ : ℝ) :
    (𝓕 (positivePart e)) τ = Complex.I •
      phaseNormal (a - (2 * Real.pi * τ) • n) ((𝓕 (positivePart u)) τ) +
        phaseNormal n (u 0) := by
  let N : Point d → PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM
  have he := positive_congr hgrad
  rw [he]
  change (𝓕 (positivePart (fun t => (Complex.I • N a) (u t) -
    N n (deriv u t)))) τ = _
  rw [fourier_half_sub ((Complex.I • N a).integrable_comp hu) ((N n).integrable_comp hd),
    fourier_half_map (Complex.I • N a) hu, fourier_half_map (N n) hd,
    fourier_half_deriv (smooth_deriv hs) hu hd]
  rw [(N n).map_sub, (N n).map_smul]
  simp only [smul_apply]
  rw [normal_sub]
  change Complex.I • N a _ - (_ • N n _ - N n _) = Complex.I • (N a _ - _ • N n _) + N n _
  rw [smul_sub, smul_comm Complex.I (2 * Real.pi * τ), ← Complex.coe_smul (2 * Real.pi * τ),
    ← mul_smul]
  push_cast
  abel

private theorem flux_transform {d m : ℕ} (n a : Point d)
    (q : ℝ → PhaseGrad d m) (hs : SmoothNear (Ici (0 : ℝ)) q)
    (hq : IntegrableOn q (Ioi (0 : ℝ)))
    (hdiv : ∀ t > 0, Complex.I • phaseContract a (q t) =
      phaseContract n (deriv q t)) (τ : ℝ) :
    phaseContract (a - (2 * Real.pi * τ) • n) ((𝓕 (positivePart q)) τ) =
      Complex.I • phaseContract n (q 0) := by
  let C : Point d → PhaseGrad d m →L[ℂ] PhaseVec (Fin m) := contractCLM
  let f := fun t => C n (q t)
  let g := fun t => C n (deriv q t)
  have hd t (ht : 0 ≤ t) : HasDerivAt f (g t) t :=
    ((C n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (smooth_deriv hs t ht)
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := (C n).integrable_comp hq
  have hgi : IntegrableOn (fun t => (Complex.I • C a) (q t)) (Ioi (0 : ℝ)) :=
    (Complex.I • C a).integrable_comp hq
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    hgi.congr_fun (fun t ht => by
      change Complex.I • phaseContract a (q t) = phaseContract n (deriv q t)
      exact hdiv t ht) measurableSet_Ioi
  have h := fourier_half_deriv hd hf hg τ
  have hpg : positivePart g = positivePart (fun t => (Complex.I • C a) (q t)) :=
    positive_congr (fun t ht => (hdiv t ht).symm)
  rw [hpg, fourier_half_map _ hq] at h
  change _ = _ • (𝓕 (positivePart (fun t => C n (q t)))) τ - f 0 at h
  rw [fourier_half_map _ hq] at h
  rw [contract_sub]
  change C a _ - (2 * Real.pi * τ) • C n _ = Complex.I • f 0
  have hi : Complex.I • (C a ((𝓕 (positivePart q)) τ) -
      (2 * Real.pi * τ) • C n ((𝓕 (positivePart q)) τ)) = -f 0 := by
    rw [smul_sub, smul_comm Complex.I (2 * Real.pi * τ),
      ← Complex.coe_smul (2 * Real.pi * τ), ← mul_smul]
    push_cast
    simp only [smul_apply] at h
    rw [h]
    abel
  have hh := congrArg (fun x : PhaseVec (Fin m) => (-Complex.I) • x) hi
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg, neg_smul, neg_neg] at hh
  exact hh

private def projCLM {d m : ℕ} (n : Point d) (k : PhaseMode d) (τ : ℝ) :
    PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  (‖phaseXi n k τ‖ ^ 2)⁻¹ •
    (normalCLM (phaseXi n k τ)).comp (contractCLM (phaseXi n k τ))

private theorem gradient_project {d m : ℕ} (n : Point d) (k : PhaseMode d) (τ : ℝ)
    (hxi : phaseXi n k τ ≠ 0) (u f : PhaseVec (Fin m)) (x : PhaseGrad d m)
    (hx : x = Complex.I • phaseNormal (phaseXi n k τ) u + phaseNormal n f) :
    x - phaseProj n k τ x = phaseAxisF n k τ f := by
  let P : PhaseGrad d m →L[ℂ] PhaseGrad d m := projCLM n k τ
  change x - P x = phaseNormal n f - P (phaseNormal n f)
  rw [hx, map_add, map_smul]
  have hp : P (phaseNormal (phaseXi n k τ) u) = phaseNormal (phaseXi n k τ) u :=
    project_normal n k τ hxi u
  rw [hp]
  abel

private theorem flux_project {d m : ℕ} (n : Point d) (k : PhaseMode d) (τ : ℝ)
    (hp : 0 < phaseP n k) (h : PhaseVec (Fin m)) (x : PhaseGrad d m)
    (hx : phaseContract (phaseXi n k τ) x = Complex.I • h) :
    phaseProj n k τ x = phaseAxisR n k τ ((phaseP n k)⁻¹ • h) := by
  rw [phaseProj, hx, phaseAxisR]
  let N : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM (phaseXi n k τ)
  change _ • N (Complex.I • h) =
    (Complex.I * (phaseP n k / ‖phaseXi n k τ‖ ^ 2 : ℝ)) • N ((phaseP n k)⁻¹ • h)
  rw [N.map_smul, N.map_smul_of_tower,
    ← Complex.coe_smul (‖phaseXi n k τ‖ ^ 2)⁻¹, ← Complex.coe_smul (phaseP n k)⁻¹,
    ← mul_smul, ← mul_smul]
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  field_simp [hp.ne']

private theorem freq_zero {d : ℕ} : phaseFreq (0 : PhaseMode d) = 0 := by
  have h : lattice (0 : PhaseMode d) = 0 := by
    ext i
    simp [lattice, vec]
  simp [phaseFreq, h]

private theorem zero_mode_gradient {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (u : ℝ → PhaseVec (Fin m)) (e : ℝ → PhaseGrad d m)
    (he : IntegrableOn e (Ioi (0 : ℝ)))
    (hgrad : ∀ t > 0, e t = Complex.I • phaseNormal (phaseFreq (0 : PhaseMode d)) (u t) -
      phaseNormal n (deriv u t)) (τ : ℝ) :
    (𝓕 (positivePart e)) τ - phaseProj n 0 τ ((𝓕 (positivePart e)) τ) =
      phaseAxisF n 0 τ (u 0) := by
  let P : PhaseGrad d m →L[ℂ] PhaseGrad d m := projCLM n 0 τ
  have hxi : phaseXi n 0 τ = n := by simp [phaseXi]
  have hnz : phaseXi n 0 τ ≠ 0 := by rw [hxi]; exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hfix (f : PhaseVec (Fin m)) : P (phaseNormal n f) = phaseNormal n f := by
    have h := project_normal n 0 τ hnz f
    rw [hxi] at h
    exact h
  have hp t (ht : 0 < t) : P (e t) = e t := by
    rw [hgrad t ht, freq_zero]
    have hz : phaseNormal (0 : Point d) (u t) = 0 := by
      apply PiLp.ext
      intro a
      simp [phaseNormal]
    rw [hz, smul_zero, zero_sub, map_neg, hfix]
  have h := fourier_half_map P he τ
  rw [positive_congr hp] at h
  change _ - P _ = phaseNormal n (u 0) - P (phaseNormal n (u 0))
  rw [← h, sub_self, hfix, sub_self]

private theorem zero_mode_flux {d m : ℕ} (n : Point d)
    (q : ℝ → PhaseGrad d m) (hs : SmoothNear (Ici (0 : ℝ)) q)
    (hq : IntegrableOn q (Ioi (0 : ℝ)))
    (hdiv : ∀ t > 0, Complex.I • phaseContract (phaseFreq (0 : PhaseMode d)) (q t) =
      phaseContract n (deriv q t)) (τ : ℝ) :
    phaseProj n 0 τ ((𝓕 (positivePart q)) τ) = 0 := by
  let C : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) := contractCLM n
  let f := fun t => C (q t)
  have hd t (ht : 0 < t) : HasDerivAt f 0 t := by
    have h := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (smooth_deriv hs t ht.le)
    have hz := hdiv t ht
    rw [freq_zero] at hz
    have hzero : phaseContract (0 : Point d) (q t) = 0 := by
      apply PiLp.ext
      intro α
      simp [phaseContract]
    rw [hzero, smul_zero] at hz
    change HasDerivAt f (phaseContract n (deriv q t)) t at h
    rwa [← hz] at h
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := C.integrable_comp hq
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht)
    (integrable_zero _ _ _) hf
  have hz t (ht : 0 < t) : f t = 0 := by
    have hconst s (hs : 0 < s) : f s = f t :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hd x hx).deriv) hs ht
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem (Ioi_mem_atTop 0) fun s hs => (hconst s hs).symm)) hlim
  have h := fourier_half_map C hq τ
  have hp : positivePart f = 0 := by
    funext t
    by_cases ht : 0 < t <;> simp [positivePart, ht, hz]
  change (𝓕 (positivePart f)) τ = C _ at h
  rw [hp] at h
  have hzero : (𝓕 (0 : ℝ → PhaseVec (Fin m))) τ = 0 := by simp [Real.fourier_real_eq]
  rw [hzero] at h
  simp only [phaseProj, phaseXi, ite_true]
  change _ • normalCLM n (C _) = _
  rw [← h, map_zero, smul_zero]

private theorem mode_axis {d m : ℕ} (n : Point d) (hn : Diophantine n)
    (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m)) (e q : ℝ → PhaseGrad d m)
    (hu : SmoothNear (Ici (0 : ℝ)) u) (hq : SmoothNear (Ici (0 : ℝ)) q)
    (hgrad : ∀ t > 0, e t = Complex.I • phaseNormal (phaseFreq k) (u t) -
      phaseNormal n (deriv u t))
    (hdiv : ∀ t > 0, Complex.I • phaseContract (phaseFreq k) (q t) =
      phaseContract n (deriv q t))
    (he : IntegrableOn e (Ioi (0 : ℝ))) (hqi : IntegrableOn q (Ioi (0 : ℝ)))
    (τ : ℝ) :
    (𝓕 (positivePart e)) τ - phaseProj n k τ ((𝓕 (positivePart e)) τ) =
        phaseAxisF n k τ (u 0) ∧
    phaseProj n k τ ((𝓕 (positivePart q)) τ) =
        phaseAxisR n k τ ((phaseP n k)⁻¹ • phaseContract n (q 0)) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨zero_mode_gradient n hn.1 u e he hgrad τ, ?_⟩
    rw [zero_mode_flux n q hq hqi hdiv τ]
    simp [phaseAxisR, phaseP, freq_zero, project]
  · have hb := nonzero_project hn k hk
    have hp : 0 < phaseP n k := norm_pos_iff.mpr hb
    have hui := mode_potential_integrable hn.1 (phaseFreq k) hb u e he hgrad
    have hdi := mode_deriv_integrable hn.1 (phaseFreq k) u e hui he hgrad
    have hE := gradient_transform n (phaseFreq k) u e hu hui hdi hgrad τ
    have hQ := flux_transform n (phaseFreq k) q hq hqi hdiv τ
    have hxi : phaseXi n k τ = phaseFreq k - (2 * Real.pi * τ) • n := by
      simp [phaseXi, hk]
    rw [← hxi] at hE hQ
    exact ⟨gradient_project n k τ (xi_nonzero hn k hk τ) _ _ _ hE,
      flux_project n k τ hp _ _ hQ⟩

private theorem weighted_axis {d m : ℕ} (n : Point d) (k : PhaseMode d) (τ w : ℝ)
    (e q : PhaseGrad d m) (f h : PhaseVec (Fin m))
    (he : e - phaseProj n k τ e = phaseAxisF n k τ f)
    (hq : phaseProj n k τ q = phaseAxisR n k τ h) :
    w • e - phaseProj n k τ (w • e) = phaseAxisF n k τ (w • f) ∧
    phaseProj n k τ (w • q) = phaseAxisR n k τ (w • h) := by
  let P : PhaseGrad d m →L[ℂ] PhaseGrad d m := projCLM n k τ
  let N : Point d → PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalCLM
  change e - P e = N n f - P (N n f) at he
  change P q = (Complex.I * (phaseP n k / ‖phaseXi n k τ‖ ^ 2 : ℝ)) •
    N (phaseXi n k τ) h at hq
  constructor
  · change w • e - P (w • e) = N n (w • f) - P (N n (w • f))
    rw [P.map_smul_of_tower, (N n).map_smul_of_tower, P.map_smul_of_tower,
      ← smul_sub, ← smul_sub, he]
  · change P (w • q) = (Complex.I * (phaseP n k / ‖phaseXi n k τ‖ ^ 2 : ℝ)) •
      N (phaseXi n k τ) (w • h)
    rw [P.map_smul_of_tower, (N (phaseXi n k τ)).map_smul_of_tower, hq, smul_comm w]

/-- NOTE §5: the real-axis projected identities for the actual layer spectra. -/
public theorem PhaseRealAxis.of_inputs (hMoving : PhaseMovingCalculus.Stmt)
    (hAction : PhaseKernelAction.Stmt) : PhaseRealAxis.Stmt := by
  intro d m A n v ha hn hv hEq eps s heps L hL E Q he hq hrep hzero
  have hLdepth := kernel_depth hAction A n v ha hv eps s heps L hL E Q hrep hzero
  have hLfour τ : L ((𝓕 E) τ) = (𝓕 Q) τ := by
    rw [fourier_clm L he, show (fun t => L (E t)) = Q from funext hLdepth]
  have hE k := weighted_mode eps s heps E (phaseE n v) he
    (fun t ht => (hrep t ht).1) (fun t ht => (hzero t ht).1) k
  have hQ k := weighted_mode eps s heps Q (phaseQ A n v) hq
    (fun t ht => (hrep t ht).2) (fun t ht => (hzero t ht).2) k
  constructor
  · intro τ k
    obtain ⟨hus, hqs, hgrad, hdiv, htrace, _⟩ := hMoving A n v ha hn.1 hv hEq k
    have h := mode_axis n hn k (fun t => phaseU n v t k) (fun t => phaseE n v t k)
      (fun t => phaseQ A n v t k) hus hqs (fun t ht => hgrad t ht.le) hdiv (hE k).1 (hQ k).1 τ
    rw [htrace] at h
    rw [hLfour τ, (hE k).2 τ, (hQ k).2 τ]
    exact weighted_axis n k τ (phaseWeight eps s k) _ _ _ _ h.1 h.2
  · intro k τ
    rw [hLfour τ]
    exact ⟨(hE k).2 τ, (hQ k).2 τ⟩

end BoundaryLayers
