/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Moving-coordinate Fourier differentiation, SZ17 L565–585, L589–600,
and SZ16 L2257–2266. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private def closedCell (d : ℕ) : Set (Point d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)

private theorem compactCell : IsCompact (closedCell d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem cellSubset : cell d ⊆ closedCell d :=
  fun _ hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)

private theorem cellMeasurable : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
    ext x; simp [cell]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 _ i).measurable

private theorem integralDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set (Point d × ℝ)} (hU : IsOpen U)
    {f : Point d × ℝ → E} (hf : ContDiffOn ℝ ∞ f U)
    {t : ℝ} (ht : closedCell d ×ˢ {t} ⊆ U) :
    HasDerivAt (fun s => average (fun y => f (y, s)))
      (average (fun y => fderiv ℝ f (y, t) (0, 1))) t := by
  obtain ⟨V, W, hV, hW, hKV, htW, hVW⟩ :=
    generalized_tube_lemma (compactCell (d := d)) isCompact_singleton hU ht
  have ht' : t ∈ W := htW (by simp)
  obtain ⟨a, b, hat, htb, hI⟩ := exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds ht')
  have hmem (y : Point d) (hy : y ∈ closedCell d) (s : ℝ) (hs : s ∈ Icc a b) :
      (y, s) ∈ U := hVW ⟨hKV hy, hI hs⟩
  let g := fun z => fderiv ℝ f z (0, 1)
  have hg : ContDiffOn ℝ ∞ g U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hint {u : Point d × ℝ → E} (hu : ContinuousOn u U) {s : ℝ} (hs : s ∈ Icc a b) :
      Integrable (fun y => u (y, s)) (torus d) :=
    ((hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => hmem y hy s hs)).integrableOn_compact compactCell).mono_set cellSubset
  obtain ⟨C, hC⟩ := (compactCell.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (hg.continuousOn.mono fun z hz => hmem z.1 hz.1 z.2 hz.2)
  let := TailAux.torusFinite (d := d)
  have htn : t ∈ Icc a b := hat
  unfold average
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torus d) (bound := fun _ => C)
    (F := fun s y => f (y, s)) (F' := fun s y => g (y, s))
    htb ?_ (hint hf.continuousOn htn) (hint hg.continuousOn htn).aestronglyMeasurable
    ?_ (integrable_const C) ?_).2
  · filter_upwards [htb] with s hs
    exact (hint hf.continuousOn hs).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) cellMeasurable] with y hy
    exact fun s hs => hC (y, s) ⟨cellSubset hy, hs⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) cellMeasurable] with y hy
    intro s hs
    exact ((hf.contDiffAt (hU.mem_nhds (hmem y (cellSubset hy) s hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))

private theorem integralSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set (Point d × ℝ)} (hU : IsOpen U)
    {W : Set ℝ} (hW : IsOpen W) (hKW : closedCell d ×ˢ W ⊆ U)
    {f : Point d × ℝ → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun s => average (fun y => f (y, s))) W := by
  rw [contDiffOn_infty]
  intro j
  induction j generalizing f with
  | zero =>
    exact contDiffOn_zero.mpr fun t ht =>
      (integralDeriv hU hf (fun z hz => hKW ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using ht⟩)).continuousAt.continuousWithinAt
  | succ j ih =>
    have hd (t : ℝ) (ht : t ∈ W) := integralDeriv hU hf (t := t)
      (fun z hz => hKW ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using ht⟩)
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hW]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).congr
      (fun t ht => (hd t ht).deriv)

private def movingScalar (n : Point d) (f : Point d × ℝ → ℂ) (k : PhaseMode d) (t : ℝ) : ℂ :=
  cellCoeff (fun y => f (y + t • n, t)) k

private theorem movingScalarSmooth (n : Point d) {f : Point d × ℝ → ℂ}
    (hf : SmoothNear (cylinder d) f) (k : PhaseMode d) :
    SmoothNear (Ici (0 : ℝ)) (movingScalar n f k) := by
  obtain ⟨U, hU, hsub, hF⟩ := hf
  let T := fun z : Point d × ℝ => (z.1 + z.2 • n, z.2)
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  let V := T ⁻¹' U
  have hV : IsOpen V := hU.preimage hT.continuous
  have hVsub : cylinder d ⊆ V := fun z hz => hsub hz
  let F := fun z : Point d × ℝ => cellCharacter (-k) z.1 * f (T z)
  have hF' : ContDiffOn ℝ ∞ F V :=
    (((TorusCharacterCalc.proof d (-k)).1.1.comp contDiff_fst).contDiffOn).mul
      (hF.comp hT.contDiffOn (fun _ hz => hz))
  let W := {t : ℝ | ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧ closedCell d ×ˢ W ⊆ V}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun t ⟨W', ho, ht, hsub'⟩ =>
    mem_of_superset (ho.mem_nhds ht) fun s hs => ⟨W', ho, hs, hsub'⟩
  refine ⟨W, hW, ?_, integralSmooth hV hW (fun z hz => ?_) hF'⟩
  · intro t ht
    obtain ⟨V', W', _, ho, hK, ht', hs⟩ :=
      generalized_tube_lemma (compactCell (d := d)) isCompact_singleton hV
        (show closedCell d ×ˢ {t} ⊆ V from fun z hz => hVsub (by simpa [cylinder, mem_singleton_iff.mp hz.2] using ht))
    exact ⟨W', ho, ht' (by simp), fun z hz => hs ⟨hK hz.1, hz.2⟩⟩
  · obtain ⟨W', _, ht', hs⟩ := hz.2
    exact hs ⟨hz.1, ht'⟩

private theorem movingScalarDeriv (n : Point d) {f : Point d × ℝ → ℂ}
    (hf : SmoothNear (cylinder d) f) (k : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (movingScalar n f k)
      (movingScalar n (fun z => fderiv ℝ f z (n, 1)) k t) t := by
  obtain ⟨U, hU, hsub, hF⟩ := hf
  let T := fun z : Point d × ℝ => (z.1 + z.2 • n, z.2)
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  let F := fun z : Point d × ℝ => cellCharacter (-k) z.1 * f (T z)
  have hF' : ContDiffOn ℝ ∞ F (T ⁻¹' U) :=
    (((TorusCharacterCalc.proof d (-k)).1.1.comp contDiff_fst).contDiffOn).mul
      (hF.comp hT.contDiffOn (fun _ hz => hz))
  have hd := integralDeriv (hU.preimage hT.continuous) hF'
    (show closedCell d ×ˢ {t} ⊆ T ⁻¹' U from fun z hz =>
      hsub (by simpa [cylinder, T, mem_singleton_iff.mp hz.2] using ht))
  change HasDerivAt (fun s => average (fun y => F (y, s))) _ t
  convert hd using 1
  unfold movingScalar cellCoeff average
  apply integral_congr_ae
  filter_upwards with y
  have hmove : HasDerivAt (fun s : ℝ => (y + s • n, s)) (n, 1) t := by
    simpa using (((hasDerivAt_id t).smul_const n).const_add y).prodMk (hasDerivAt_id t)
  have hfd : HasFDerivAt f (fderiv ℝ f (y + t • n, t)) (y + t • n, t) :=
    ((hF.contDiffAt (hU.mem_nhds (hsub (show (y + t • n, t) ∈ cylinder d from ht)))).differentiableAt
      (by simp)).hasFDerivAt
  have h1 := hfd.comp_hasDerivAt t (f := fun s : ℝ => (y + s • n, s)) hmove
  have h2 := (HasDerivAt.const_mul (cellCharacter (-k) y) h1).deriv
  have hdiff : HasFDerivAt F (fderiv ℝ F (y, t)) (y, t) :=
    ((hF'.contDiffAt ((hU.preimage hT.continuous).mem_nhds
      (hsub (show T (y, t) ∈ cylinder d from ht)))).differentiableAt (by simp)).hasFDerivAt
  have h3 := (hdiff.comp_hasDerivAt t (f := fun s : ℝ => (y, s))
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
  exact h2.symm.trans h3

private theorem movingScalarGradient (n : Point d) {f : Point d × ℝ → ℂ}
    (hf : SmoothNear (cylinder d) f) (hp : ∀ t ≥ 0, Periodic (fun y => f (y, t)))
    (k : PhaseMode d) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    movingScalar n (liftDeriv n i f) k t =
      Complex.I * (phaseFreq k i : ℂ) * movingScalar n f k t -
        (n i : ℂ) * deriv (movingScalar n f k) t := by
  let u := fun y => f (y + t • n, t)
  have hu : TorusSmooth u := ⟨contDiff_iff_contDiffAt.mpr fun y =>
    (TailAux.nearAt hf (z := (y + t • n, t)) ht).comp y
      ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const),
    fun y z => by dsimp [u]; rw [show y + lattice z + t • n = y + t • n + lattice z by abel]; exact hp t ht _ z⟩
  have hslice (y : Point d) : fderiv ℝ u y (basis i) = fderiv ℝ f (y + t • n, t) (basis i, 0) := by
    let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
    have hL : HasFDerivAt (fun y : Point d => (y + t • n, t)) L y :=
      ((hasFDerivAt_id y).add_const _).prodMk (hasFDerivAt_const t y)
    exact congrArg (fun D : Point d →L[ℝ] ℂ => D (basis i))
      (((TailAux.nearAt hf (z := (y + t • n, t)) ht).differentiableAt (by simp)).hasFDerivAt.comp y hL).fderiv
  have hpoint (y : Point d) : liftDeriv n i f (y + t • n, t) =
      fderiv ℝ u y (basis i) - (n i : ℂ) * fderiv ℝ f (y + t • n, t) (n, 1) := by
    rw [hslice, liftDeriv, show ((project n (basis i), -n i) : Point d × ℝ) =
        (basis i, 0) - n i • (n, 1) by simp [project, basis, EuclideanSpace.inner_single_right],
      map_sub, map_smul]
    rfl
  rw [(movingScalarDeriv n hf k ht).deriv]
  have hi₁ : Integrable (fun y => cellCharacter (-k) y * fderiv ℝ u y (basis i)) (torus d) :=
    (((TorusCharacterCalc.proof d (-k)).1.1.continuous.mul
      ((hu.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
  have hi₂ : Integrable (fun y => cellCharacter (-k) y * fderiv ℝ f (y + t • n, t) (n, 1)) (torus d) := by
    have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ f (y + t • n, t) (n, 1)) :=
      contDiff_iff_contDiffAt.mpr fun y =>
        (TailAux.nearAt (TailAux.nearDirection hf (n, 1)) (z := (y + t • n, t)) ht).comp y
          ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const)
    exact (((TorusCharacterCalc.proof d (-k)).1.1.continuous.mul hs.continuous).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
  have hsymbol : cellSymbol k (basis i) = Complex.I * (phaseFreq k i : ℂ) := by
    simp [cellSymbol, phaseFreq, basis, EuclideanSpace.inner_single_right, mul_comm]
  have hfour := TorusFourierDerivative.proof d u hu (basis i) k
  unfold movingScalar cellCoeff average at *
  have hmul (a b : ℂ) : a * ((n i : ℂ) * b) = (n i : ℂ) * (a * b) := by ring
  simp_rw [hpoint, mul_sub, hmul]
  rw [integral_sub hi₁ (hi₂.const_mul _), integral_const_mul]
  rw [hfour, hsymbol]

private theorem blockSmooth {ι : Type} [Fintype ι] {u : ℝ → PhaseVec ι}
    (hu : ∀ a, SmoothNear (Ici (0 : ℝ)) (fun t => u t a)) :
    SmoothNear (Ici (0 : ℝ)) u := by
  choose U hU hs h using hu
  refine ⟨⋂ a, U a, isOpen_iInter_of_finite hU, fun t ht => mem_iInter.mpr fun a => hs a ht,
    (contDiffOn_piLp 2).2 fun a => (h a).mono (iInter_subset U a)⟩

private def component {ι : Type} [Fintype ι] (a : ι) : Vec ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj a)

private theorem componentNear {ι : Type} [Fintype ι] {f : Point d × ℝ → Vec ι}
    (hf : SmoothNear (cylinder d) f) (a : ι) :
    SmoothNear (cylinder d) (component a ∘ f) := by
  obtain ⟨U, ho, hs, h⟩ := hf
  exact ⟨U, ho, hs, (component a).contDiff.comp_contDiffOn h⟩

private theorem componentLiftDeriv {ι : Type} [Fintype ι]
    {f : Point d × ℝ → Vec ι} (hf : SmoothNear (cylinder d) f) (a : ι)
    (n : Point d) (i : Fin d) {z : Point d × ℝ} (hz : 0 ≤ z.2) :
    liftDeriv n i (component a ∘ f) z = component a (liftDeriv n i f z) := by
  unfold liftDeriv
  rw [fderiv_comp z (component a).differentiableAt
    ((TailAux.nearAt hf hz).differentiableAt (by simp)), ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]

private theorem derivComponent {ι : Type} [Fintype ι] {u : ℝ → PhaseVec ι}
    (hu : SmoothNear (Ici (0 : ℝ)) u) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    deriv (fun s => u s a) t = deriv u t a := by
  obtain ⟨U, ho, hs, h⟩ := hu
  have hd := (h.contDiffAt (ho.mem_nhds (hs ht))).differentiableAt (by simp)
  let L : PhaseVec ι →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt t (f := u) hd.hasDerivAt).deriv

private theorem uSmooth (n : Point d) {v : LiftFunction d m}
    (hv : LiftClass n v) (k : PhaseMode d) :
    SmoothNear (Ici (0 : ℝ)) (fun t => phaseU n v t k) :=
  blockSmooth fun a => movingScalarSmooth n (componentNear hv.1 a) k

private theorem qSmooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (n : Point d) {v : LiftFunction d m} (hv : LiftClass n v) (k : PhaseMode d) :
    SmoothNear (Ici (0 : ℝ)) (fun t => phaseQ A n v t k) :=
  blockSmooth fun (i, a) => movingScalarSmooth n (componentNear (TailAux.fluxNear hA hv i) a) k

private theorem movingGradient (n : Point d) {v : LiftFunction d m}
    (hv : LiftClass n v) (k : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) :
    phaseE n v t k = Complex.I • phaseNormal (phaseFreq k) (phaseU n v t k) -
      phaseNormal n (deriv (fun s => phaseU n v s k) t) := by
  apply PiLp.ext
  rintro ⟨i, a⟩
  have h := movingScalarGradient n (componentNear hv.1 a)
    (fun t ht y z => congrArg (component a) (hv.2.1 t ht y z)) k i ht
  rw [show movingScalar n (liftDeriv n i (component a ∘ v)) k t =
      phaseE n v t k (i, a) by
      unfold movingScalar cellCoeff
      congr 1
      funext y
      change cellCharacter (-k) y * liftDeriv n i (component a ∘ v) (y + t • n, t) = _
      rw [componentLiftDeriv hv.1 a n i ht]
      rfl] at h
  change phaseE n v t k (i, a) =
    Complex.I * ((phaseFreq k i : ℂ) * phaseU n v t k a) -
      (n i : ℂ) * deriv (fun s => phaseU n v s k) t a
  rw [← derivComponent (uSmooth n hv k) ht a]
  have hU : movingScalar n (component a ∘ v) k = (fun s => phaseU n v s k a) := by
    funext s
    unfold movingScalar phaseU phaseMoving phaseSlice cellCoeff
    rfl
  rw [hU] at h
  simpa only [mul_assoc] using h

private theorem movingDivergence {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {v : LiftFunction d m} (hv : LiftClass n v) (he : LiftEquation A n v)
    (k : PhaseMode d) {t : ℝ} (ht : 0 < t) :
    Complex.I • phaseContract (phaseFreq k) (phaseQ A n v t k) =
      phaseContract n (deriv (fun s => phaseQ A n v s k) t) := by
  apply PiLp.ext
  intro a
  let f := fun i => component a ∘ liftFlux A n v i
  have hf (i : Fin d) := componentNear (TailAux.fluxNear hA hv i) a
  have hp (i : Fin d) (s : ℝ) (hs : 0 ≤ s) : Periodic (fun y => f i (y, s)) :=
    fun y z => congrArg (component a) (TailAux.fluxPeriodic hA hv i s hs y z)
  have hd (i : Fin d) : movingScalar n (liftDeriv n i (f i)) k t =
      Complex.I * (phaseFreq k i : ℂ) * movingScalar n (f i) k t -
        (n i : ℂ) * deriv (movingScalar n (f i) k) t :=
    movingScalarGradient n (hf i) (hp i) k i ht.le
  have hzero : ∑ i, movingScalar n (liftDeriv n i (f i)) k t = 0 := by
    unfold movingScalar cellCoeff average
    rw [← integral_finsetSum]
    · apply integral_eq_zero_of_ae
      filter_upwards with y
      rw [← Finset.mul_sum]
      have hpoint (i : Fin d) := componentLiftDeriv (TailAux.fluxNear hA hv i) a n i
        (z := (y + t • n, t)) ht.le
      simp only [f] at *
      simp_rw [hpoint, ← map_sum, he _ _ ht, map_zero, mul_zero]
      rfl
    · intro i _
      have hc : ContDiff ℝ ∞ (fun y => liftDeriv n i (f i) (y + t • n, t)) :=
        contDiff_iff_contDiffAt.mpr fun y =>
          (TailAux.nearAt (TailAux.nearDirection (hf i) _) (z := (y + t • n, t)) ht.le).comp y
            ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const)
      exact (((TorusCharacterCalc.proof d (-k)).1.1.continuous.mul hc.continuous).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
  simp_rw [hd] at hzero
  have hQ (i : Fin d) : movingScalar n (f i) k = (fun s => phaseQ A n v s k (i, a)) := by
    funext s
    unfold movingScalar phaseQ phaseMoving phaseSlice cellCoeff
    rfl
  simp_rw [hQ] at hzero
  change Complex.I * (∑ i, (phaseFreq k i : ℂ) * phaseQ A n v t k (i, a)) =
    ∑ i, (n i : ℂ) * deriv (fun s => phaseQ A n v s k) t (i, a)
  simp_rw [← derivComponent (qSmooth hA n hv k) ht.le]
  rw [Finset.mul_sum]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hzero

private theorem bottomFlux {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {v : LiftFunction d m} (hv : LiftClass n v) (k : PhaseMode d) :
    phaseContract n (phaseQ A n v 0 k) = phaseSlice (traceFlux A n v) k := by
  apply PiLp.ext
  intro a
  change (∑ i, (n i : ℂ) * cellCoeff
      (fun y => (liftFlux A n v i (y + (0 : ℝ) • n, 0) a : ℂ)) k) =
    cellCoeff (fun y => ((∑ i, n i • liftFlux A n v i (y, 0) : Value m) a : ℂ)) k
  simp only [zero_smul, add_zero]
  change _ = cellCoeff (fun y => component a (∑ i, n i • liftFlux A n v i (y, 0))) k
  simp_rw [map_sum, map_smul, Complex.real_smul]
  unfold cellCoeff average
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    congr 1
    funext y
    change (n i : ℂ) * (cellCharacter (-k) y * (liftFlux A n v i (y, 0) a : ℂ)) =
      cellCharacter (-k) y * ((n i : ℂ) * (liftFlux A n v i (y, 0) a : ℂ))
    ring
  · intro i _
    have hc := ((component a).contDiff.comp
      (TailAux.sliceSmooth (TailAux.fluxNear hA hv i) (TailAux.fluxPeriodic hA hv i) (t := 0) le_rfl).1).continuous
    exact ((((TorusCharacterCalc.proof d (-k)).1.1.continuous.mul (continuous_const.mul hc))).continuousOn.integrableOn_compact compactCell).mono_set cellSubset

private theorem coefficientZero {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ M ≥ 0, CoefficientBound 0 M A := by
  let I := Fin d × Fin d × Fin m × Fin m
  have he (p : I) : ∃ b, ∀ x ∈ closedCell d, ‖A x p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ b :=
    compactCell.exists_bound_of_continuousOn (hA.2 _ _ _ _).continuous.continuousOn
  choose b hb using he
  obtain ⟨M, hM⟩ := (finite_range b).bddAbove
  refine ⟨max 0 M, le_max_left .., fun k hk x hx i j α β => ?_⟩
  rw [Nat.eq_zero_of_le_zero hk, norm_iteratedFDeriv_zero]
  exact (hb (i,j,α,β) x (cellSubset hx)).trans
    ((hM (mem_range_self (i,j,α,β))).trans (le_max_right ..))

-- The Haar translation argument follows Lift/PowerWeight/SlabEstimate.lean.
private theorem averageTranslate {f : Point d → ℝ} (hf : Continuous f) (hp : Periodic f)
    (a : Point d) : average (fun y => f (y + a)) = average f := by
  obtain ⟨g, hg⟩ := TorusContinuousDescend.proof d (fun y => (f y : ℂ))
    (Complex.continuous_ofReal.comp hf) (fun y z => congrArg Complex.ofReal (hp y z))
  have hgre y : (g (cellQuotient y)).re = f y := by rw [hg, Complex.ofReal_re]
  have hadd (x y : Point d) : cellQuotient (x + y) = cellQuotient x + cellQuotient y := by
    funext i
    simp [cellQuotient]
  let q := cellQuotient (d := d)
  let G := fun x => (g x).re
  have hG : Continuous G := Complex.continuous_re.comp g.continuous
  have hq := (TorusQuotientMeasure.proof d).1
  have haddmp := measurePreserving_add_right volume (q a)
  have hqa := haddmp.comp hq
  unfold average
  calc
    _ = ∫ y, G (q y + q a) ∂torus d := by
      congr 1
      funext y
      simp only [G, q, ← hadd, hgre]
    _ = ∫ x, G x := by
      rw [← hqa.map_eq]
      exact (integral_map hqa.measurable.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by
      rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hG.aestronglyMeasurable]
      congr 1
      funext y
      exact hgre y

private theorem gradSlice {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    {t : ℝ} (ht : 0 ≤ t) : TorusSmooth (fun y => TailAux.grad (n := n) v (y, t)) := by
  have hrow (i : Fin d) := TailAux.sliceSmooth (TailAux.nearDirection hv.1 (project n (basis i), -n i))
    (TailAux.directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i)) ht
  refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
  · rintro ⟨i, a⟩
    exact (EuclideanSpace.proj a).contDiff.comp (hrow i).1
  · intro y z
    apply PiLp.ext
    rintro ⟨i, a⟩
    exact congrArg (fun x : Value m => x a) ((hrow i).2 y z)

private theorem nearContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    ContinuousOn f (Ici (0 : ℝ)) := by
  obtain ⟨U, ho, hs, h⟩ := hf
  exact h.continuousOn.mono hs

/-- A single moving flux mode has finite depth energy, by cell Parseval and Haar translation. -/
public theorem phaseQ_memLp {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {v : LiftFunction d m} (hv : LiftClass n v) (k : PhaseMode d) :
    MemLp (fun t => phaseQ A n v t k) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨M, hM₀, hM⟩ := coefficientZero hA
  let W := TailAux.grad (n := n) v
  let C := (m : ℝ) * (d * m * M)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW2 : Integrable (fun z => ‖W z‖ ^ 2) (cylinderMeasure d) :=
    (memLp_two_iff_integrable_sq_norm (TailAux.gradMem hv).aestronglyMeasurable).mp (TailAux.gradMem hv)
  have hslice := hW2.integral_prod_right
  apply MemLp.of_eval_piLp
  rintro ⟨i, a⟩
  have hmeas : AEStronglyMeasurable (fun t => phaseQ A n v t k (i, a))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((PiLp.continuous_apply 2 _ (i, a)).comp_continuousOn
      ((nearContinuous (qSmooth hA n hv k)).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  refine (hslice.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  let f := fun y : Point d => (liftFlux A n v i (y + t • n, t) a : ℂ)
  have hrow := TailAux.sliceSmooth (TailAux.fluxNear hA hv i) (TailAux.fluxPeriodic hA hv i) ht.le
  have hf : TorusSmooth f :=
    ⟨(component a).contDiff.comp (hrow.1.comp (contDiff_id.add contDiff_const)),
      fun y z => by
        dsimp [f]
        rw [show y + lattice z + t • n = y + t • n + lattice z by abel]
        exact congrArg (component a) (hrow.2 (y + t • n) z)⟩
  have hpar := TorusParseval.proof d f hf
  have hbound : ‖cellCoeff f k‖ ^ 2 ≤ average (fun y => ‖f y‖ ^ 2) :=
    le_hasSum hpar.2 k (fun _ _ => sq_nonneg _)
  have hgs := gradSlice hv ht.le
  have hG : Continuous (fun y => ‖W (y, t)‖ ^ 2) := hgs.1.continuous.norm.pow 2
  have hGp : Periodic (fun y => ‖W (y, t)‖ ^ 2) :=
    fun y z => congrArg (fun x : Vec (Fin d × Fin m) => ‖x‖ ^ 2) (hgs.2 y z)
  have hInt : Integrable (fun y => C ^ 2 * ‖W (y + t • n, t)‖ ^ 2) (torus d) :=
    (((hG.comp (continuous_id.add continuous_const)).const_mul _).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
  have hc (y : Point d) : ‖f y‖ ^ 2 ≤ C ^ 2 * ‖W (y + t • n, t)‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (by
      change ‖(liftFlux A n v i (y + t • n, t) a : ℂ)‖ ≤ C * _
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le (liftFlux A n v i (y + t • n, t)) a).trans
        (TailAux.fluxRowBound hA hM hM₀ n v i (y + t • n, t)))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖cellCoeff f k‖ ^ 2 ≤ C ^ 2 * average (fun y => ‖W (y, t)‖ ^ 2)
  refine hbound.trans ((integral_mono hpar.1 hInt hc).trans_eq ?_)
  rw [integral_const_mul]
  exact congrArg (fun r : ℝ => C ^ 2 * r) (averageTranslate hG hGp (t • n))

/-- The spatial contraction is a continuous complex linear map. -/
public def phaseContractCLM (n : Point d) : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ∑ i : Fin d, (n i : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) (i, a))

public theorem phaseContractCLM_apply (n : Point d) (q : PhaseGrad d m) :
    phaseContractCLM n q = phaseContract n q := by
  apply PiLp.ext
  intro a
  simp [phaseContractCLM, phaseContract]

public theorem phaseFreq_zero (d : ℕ) : phaseFreq (0 : PhaseMode d) = 0 := by
  have hz : lattice (0 : PhaseMode d) = 0 := by ext i; simp [lattice, vec]
  simp [phaseFreq, hz]

public theorem phaseContract_zeroMode {A : Coeff d m} (hA : SmoothCoefficients A)
    (n : Point d) {v : LiftFunction d m} (hv : LiftClass n v) (he : LiftEquation A n v) :
    ∀ t ≥ 0, phaseContract n (phaseQ A n v t 0) = 0 := by
  let N := fun t => phaseContractCLM n (phaseQ A n v t 0)
  have hnmem : MemLp N 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (phaseContractCLM n).comp_memLp' (phaseQ_memLp hA n hv 0)
  obtain ⟨U, ho, hs, h⟩ := qSmooth hA n hv 0
  have hN : ContDiffOn ℝ ∞ N U := (phaseContractCLM n).restrictScalars ℝ |>.contDiff.comp_contDiffOn h
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt N 0 t := by
    have hq := (h.contDiffAt (ho.mem_nhds (hs ht.le))).differentiableAt (by simp)
    have hh := ((phaseContractCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
    have hz := movingDivergence hA n hv he 0 ht
    rw [phaseFreq_zero] at hz
    have hz' : phaseContract n (deriv (fun t => phaseQ A n v t 0) t) = 0 := by
      rw [← hz]
      apply PiLp.ext
      intro a
      simp [phaseContract]
    change HasDerivAt N 0 t
    have hval : phaseContractCLM n (deriv (fun t => phaseQ A n v t 0) t) = 0 :=
      (phaseContractCLM_apply _ _).trans hz'
    change HasDerivAt N (phaseContractCLM n (deriv (fun t => phaseQ A n v t 0) t)) t at hh
    rwa [hval] at hh
  have hconst (t : ℝ) (ht : 0 < t) : N t = N 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) ht (by norm_num)
  have hmem : MemLp (fun _ : ℝ => N 1) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hnmem.ae_eq (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht; exact hconst t ht)
  have h0 : N 1 = 0 := by
    simpa [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤),
      Measure.restrict_apply_univ, Real.volume_Ioi] using hmem
  have hz (t : ℝ) (ht : 0 < t) : N t = 0 := (hconst t ht).trans h0
  have hclose : EqOn N (fun _ => 0) (Ici (0 : ℝ)) := by
    apply Set.EqOn.of_subset_closure (s := Ioi (0 : ℝ)) hz
      (hN.continuousOn.mono hs) continuousOn_const Ioi_subset_Ici_self
    rw [closure_Ioi]
  intro t ht
  simpa [N, phaseContractCLM_apply] using hclose ht

public theorem PhaseMovingCalculus.proof : PhaseMovingCalculus.Stmt := by
  intro d m A n v hA _ hv he k
  refine ⟨uSmooth n hv k, qSmooth hA n hv k, fun t ht => movingGradient n hv k ht,
    fun t ht => movingDivergence hA n hv he k ht, bottomFlux hA n hv k, ?_⟩
  rintro rfl
  rw [← bottomFlux hA n hv 0]
  exact phaseContract_zeroMode hA n hv he 0 le_rfl

end BoundaryLayers
