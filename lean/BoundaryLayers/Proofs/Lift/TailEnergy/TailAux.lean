/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Cell.ProjectedFourier.Main
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The half-cylinder energy identity of SZ16 L1089–1104, with the inward
depth convention of SZ17 L565–585. The argument uses PROOF §7.3. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ENNReal Topology

noncomputable section

namespace BoundaryLayers.TailAux

public abbrev Arg (d : ℕ) := Point d × ℝ
variable {d m : ℕ}

public theorem nearAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {z : Arg d} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds (hsub hz))

public theorem nearDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (a : Arg d) :
    SmoothNear (cylinder d) (fun z => fderiv ℝ f z a) := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact ⟨U, hU, hsub, (h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

public theorem directionPeriodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (a : Arg d) :
    ∀ t ≥ 0, Periodic (fun θ => fderiv ℝ f (θ, t) a) := by
  intro t ht θ k
  let e : Arg d := (lattice k, 0)
  let z : Arg d := (θ, t)
  have he : EqOn (fun y => f (y + e)) f (cylinder d) := by
    rintro ⟨x, s⟩ hs
    simpa [e] using hp s hs x k
  have hu : UniqueDiffWithinAt ℝ (cylinder d) z := by
    have hc : cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 := by ext; simp [cylinder]
    rw [hc]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))) z ⟨mem_univ _, ht⟩
  have h₁ := (nearAt hf (z := z) ht).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (fun y => f (y + e)) z :=
    ((nearAt hf (z := z + e) (by simpa [z, e] using ht)).differentiableAt (by simp)).comp z
      (differentiableAt_id.add_const _)
  have h := fderivWithin_congr' (𝕜 := ℝ) he (show z ∈ cylinder d from ht)
  rw [h₂.fderivWithin hu, h₁.fderivWithin hu, fderiv_comp_add_right] at h
  simpa [e, z, Prod.add_def] using congrArg (fun L : Arg d →L[ℝ] E => L a) h

public theorem sliceSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun θ => f (θ, t)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun θ =>
    (nearAt hf ht).comp θ (contDiffAt_id.prodMk contDiffAt_const), hp t ht⟩

private theorem cellDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (θ a : Point d) {t : ℝ}
    (ht : 0 ≤ t) :
    fderiv ℝ (fun x => f (x, t)) θ a = fderiv ℝ f (θ, t) (a, 0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x : Point d => (x, t)) L θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  exact congrArg (fun D : Point d →L[ℝ] E => D a)
    (((nearAt hf (z := (θ, t)) ht).differentiableAt (by simp)).hasFDerivAt.comp θ hL).fderiv

private theorem timeDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => f (θ, s)) (fderiv ℝ f (θ, t) (0, 1)) t := by
  have h : HasDerivAt (fun s : ℝ => (θ, s)) (0, 1) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  exact ((nearAt hf ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h

private theorem integrateTimeDerivative {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : Arg d → E}
    (hf : ContinuousOn f (cylinder d)) (hg : ContinuousOn g (cylinder d))
    (hd : ∀ θ s, 0 < s → HasDerivAt (fun r => f (θ, r)) (g (θ, s)) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => average (fun θ => f (θ, s)))
      (average (fun θ => g (θ, t))) t := by
  let K := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
    (univ.pi fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcell : cell d ⊆ K := fun _ hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)
  have hmeas : MeasurableSet (cell d) := by
    rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
      ext x; simp [cell]]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
      (PiLp.continuous_apply 2 _ i).measurable
  have hsection {u : Arg d → E} (hu : ContinuousOn u (cylinder d)) {s : ℝ} (hs : 0 ≤ s) :
      Integrable (fun θ => u (θ, s)) (torus d) :=
    ((hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => hs)).integrableOn_compact hK).mono_set hcell
  let I := Icc (t / 2) (t + 1)
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hpos (s) (hs : s ∈ I) : 0 < s := lt_of_lt_of_le (by linarith) hs.1
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc (a := t / 2) (b := t + 1))).exists_bound_of_continuousOn
    (hg.mono fun z hz => (hpos z.2 hz.2).le)
  let _ : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  unfold average
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torus d) (bound := fun _ => C)
    (F := fun s θ => f (θ, s)) (F' := fun s θ => g (θ, s))
    hI ?_ (hsection hf ht.le) (hsection hg ht.le).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [hI] with s hs
    exact (hsection hf (hpos s hs).le).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) hmeas] with θ hθ
    exact fun s hs => hC (θ, s) ⟨hcell hθ, hs⟩
  · exact ae_of_all _ fun θ s hs => hd θ s (hpos s hs)

private theorem sum_basis (x : Point d) : ∑ j : Fin d, x j • basis j = x := by
  simpa [basis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x

public theorem fluxNear {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) (i : Fin d) :
    SmoothNear (cylinder d) (liftFlux A n v i) := by
  obtain ⟨U, hU, hsub, h⟩ := hv.1
  refine ⟨U, hU, hsub, (contDiffOn_piLp 2).2 fun α => ?_⟩
  change ContDiffOn ℝ ∞ (fun z : Arg d =>
    ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β) U
  have hs : ContDiff ℝ ∞ (fun z : Arg d => z.1 - z.2 • n) := by fun_prop
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hA.2 i j α β).comp hs).contDiffOn.mul
      ((contDiffOn_piLp 2).1 ((h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) β)

public theorem fluxPeriodic {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) (i : Fin d) :
    ∀ t ≥ 0, Periodic (fun θ => liftFlux A n v i (θ, t)) := by
  intro t ht θ k
  have hθ : θ + lattice k - t • n = (θ - t • n) + lattice k := by abel
  apply PiLp.ext
  intro α
  change (∑ j, ∑ β, A (θ + lattice k - t • n) i j α β * liftDeriv n j v (θ + lattice k, t) β) = _
  rw [hθ, hA.1]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by
    have he : liftDeriv n j v (θ + lattice k, t) = liftDeriv n j v (θ, t) :=
      directionPeriodic hv.1 hv.2.1 (project n (basis j), -n j) t ht θ k
    exact congrArg (fun w : Value m => A (θ - t • n) i j α β * w β) he

private theorem averageLiftDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Fin d → Arg d → E} (hf : ∀ i, SmoothNear (cylinder d) (f i))
    (hp : ∀ i t, 0 ≤ t → Periodic (fun θ => f i (θ, t))) (n : Point d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∑ i, n i • average (fun θ => f i (θ, s)))
      (-(∑ i, average (fun θ => liftDeriv n i (f i) (θ, t)))) t := by
  have h (i : Fin d) := integrateTimeDerivative
    (fun z hz => (nearAt (hf i) hz).continuousAt.continuousWithinAt)
    (fun z hz => (nearAt (nearDirection (hf i) (0, 1)) hz).continuousAt.continuousWithinAt)
    (fun θ s hs => timeDerivative (hf i) θ hs.le) ht
  have hpavg (i : Fin d) :
      average (fun θ => liftDeriv n i (f i) (θ, t)) =
        -(n i • average (fun θ => fderiv ℝ (f i) (θ, t) (0, 1))) := by
    let u := fun θ => f i (θ, t)
    have hu := sliceSmooth (hf i) (hp i) ht.le
    have hD (θ) :
        liftDeriv n i (f i) (θ, t) =
          (∑ j, project n (basis i) j • derivCoord j u θ) -
            n i • fderiv ℝ (f i) (θ, t) (0, 1) := by
      unfold liftDeriv
      rw [show ((project n (basis i), -n i) : Arg d) =
        (project n (basis i), 0) - n i • ((0, 1) : Arg d) by ext <;> simp,
        map_sub, map_smul, ← cellDerivative (hf i) _ _ ht.le]
      congr 1
      conv_lhs => rw [← sum_basis (project n (basis i))]
      simp [derivCoord, u, map_sum, map_smul]
    simp_rw [hD]
    have hm := fun j => TorusAverageDeriv.proof d u hu j
    have hg : Integrable (fun θ => fderiv ℝ (f i) (θ, t) (0, 1)) (torus d) :=
      (TorusSmoothData.proof d _ (sliceSmooth (nearDirection (hf i) (0, 1))
        (directionPeriodic (hf i) (hp i) (0, 1)) ht.le)).1 [] |>.2
    unfold average
    let p := fun j => project n (basis i) j • derivCoord j u
    let q := n i • fun θ => fderiv ℝ (f i) (θ, t) (0, 1)
    change (∫ θ, (∑ j, p j θ) - q θ ∂torus d) = _
    have hi (j : Fin d) : Integrable (p j) (torus d) := (hm j).1.smul _
    rw [integral_sub (integrable_finsetSum _ fun j _ => hi j) (hg.smul _),
      integral_finsetSum _ (fun j _ => hi j)]
    have hz (j : Fin d) : (∫ θ, p j θ ∂torus d) = 0 := by
      change (∫ θ, project n (basis i) j • derivCoord j u θ ∂torus d) = 0
      rw [integral_smul, ← average, (hm j).2, smul_zero]
    simp only [hz, Finset.sum_const_zero, zero_sub, Pi.smul_apply, integral_smul]
  simpa only [hpavg, Finset.sum_neg_distrib, neg_neg, Pi.smul_apply] using
    (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => (h i).const_smul (n i))

private theorem averageDiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Fin d → Arg d → E} (hf : ∀ i, SmoothNear (cylinder d) (f i))
    (hp : ∀ i t, 0 ≤ t → Periodic (fun θ => f i (θ, t))) (n : Point d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∑ i, n i • average (fun θ => f i (θ, s)))
      (-(average fun θ => ∑ i, liftDeriv n i (f i) (θ, t))) t := by
  have hi (i : Fin d) : Integrable (fun θ => liftDeriv n i (f i) (θ, t)) (torus d) :=
    ((TorusSmoothData.proof d _
      (sliceSmooth (nearDirection (hf i) _) (directionPeriodic (hf i) (hp i) _) ht.le)).1 []).2
  unfold average at *
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact averageLiftDeriv hf hp n ht

public theorem fluxIdentities {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) (he : LiftEquation A n v)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∑ i, n i • average (fun θ => liftFlux A n v i (θ, s))) 0 t ∧
    HasDerivAt (fun s => ∑ i, n i * average (fun θ =>
      inner ℝ (liftFlux A n v i (θ, s)) (v (θ, s))))
      (-(average fun θ => ∑ i, inner ℝ (liftFlux A n v i (θ, t))
        (liftDeriv n i v (θ, t)))) t := by
  refine ⟨?_, ?_⟩
  · simpa only [he _ t ht, average, integral_zero, neg_zero] using
      averageDiv (fluxNear hA hv) (fluxPeriodic hA hv) n ht
  let F := fun (i : Fin d) (z : Arg d) => inner ℝ (liftFlux A n v i z) (v z)
  have hF (i : Fin d) : SmoothNear (cylinder d) (F i) := by
    obtain ⟨U, hU, hUsub, hU'⟩ := fluxNear hA hv i
    obtain ⟨V, hV, hVsub, hV'⟩ := hv.1
    exact ⟨U ∩ V, hU.inter hV, subset_inter hUsub hVsub,
      (hU'.mono inter_subset_left).inner ℝ (hV'.mono inter_subset_right)⟩
  have hper (i : Fin d) (s : ℝ) (hs : 0 ≤ s) : Periodic (fun θ => F i (θ, s)) := by
    intro θ k
    dsimp [F]
    exact congrArg₂ (inner ℝ)
      (fluxPeriodic hA hv i s hs θ k) (hv.2.1 s hs θ k)
  have hD (θ : Point d) :
      ∑ i, liftDeriv n i (F i) (θ, t) =
        ∑ i, inner ℝ (liftFlux A n v i (θ, t)) (liftDeriv n i v (θ, t)) := by
    have hr (i : Fin d) :
        liftDeriv n i (F i) (θ, t) =
          inner ℝ (liftDeriv n i (liftFlux A n v i) (θ, t)) (v (θ, t)) +
          inner ℝ (liftFlux A n v i (θ, t)) (liftDeriv n i v (θ, t)) := by
      unfold F liftDeriv
      rw [fderiv_inner_apply ℝ
        ((nearAt (fluxNear hA hv i) (z := (θ, t)) ht.le).differentiableAt (by simp))
        ((nearAt hv.1 (z := (θ, t)) ht.le).differentiableAt (by simp)), add_comm]
    simp_rw [hr, Finset.sum_add_distrib, ← sum_inner, he θ t ht, inner_zero_left, zero_add]
  simpa only [F, smul_eq_mul, hD] using averageDiv hF hper n ht

private theorem norm_vec_le_sum {ι : Type} [Fintype ι] (x : Vec ι) : ‖x‖ ≤ ∑ i, |x i| := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

private theorem coefficient_pointwise {A : Coeff d m} (hA : SmoothCoefficients A)
    {M : ℝ} (hM : CoefficientBound 0 M A) (y : Point d) (i j : Fin d) (α β : Fin m) :
    |A y i j α β| ≤ M := by
  obtain ⟨x, hx, k, rfl⟩ := TorusCellRepresentative.proof d y
  simpa only [hA.1 x k, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    hM 0 le_rfl x hx i j α β

public theorem fluxRowBound {A : Coeff d m} (hA : SmoothCoefficients A)
    {M : ℝ} (hM : CoefficientBound 0 M A) (hM₀ : 0 ≤ M)
    (n : Point d) (v : LiftFunction d m) (i : Fin d) (z : Arg d) :
    ‖liftFlux A n v i z‖ ≤ (m : ℝ) * (d * m * M) * ‖liftStack (fun j => liftDeriv n j v) z‖ := by
  apply (norm_vec_le_sum _).trans
  have hp (α : Fin m) : |liftFlux A n v i z α| ≤
      (d : ℝ) * m * M * ‖liftStack (fun j => liftDeriv n j v) z‖ := by
    change |∑ j : Fin d, ∑ β : Fin m, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin d, ∑ β : Fin m, M * ‖liftStack (fun j => liftDeriv n j v) z‖ := by
        apply Finset.sum_le_sum
        intro j _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (coefficient_pointwise hA hM _ _ _ _ _)
          (PiLp.norm_apply_le (liftStack (fun j => liftDeriv n j v) z) (j, β))
          (abs_nonneg _) hM₀
      _ = _ := by simp [mul_assoc]
  exact (Finset.sum_le_sum fun α _ => hp α).trans_eq (by simp [mul_assoc])

public theorem gradientEnergyDensity {A : Coeff d m} {ℓ : ℝ}
    (hA : Elliptic ℓ A) (n : Point d) (v : LiftFunction d m) (z : Arg d) :
    ℓ * ‖liftStack (fun i => liftDeriv n i v) z‖ ^ 2 ≤
      ∑ i, inner ℝ (liftFlux A n v i z) (liftDeriv n i v z) := by
  have h := (hA.2 (z.1 - z.2 • n) (fun i α => liftDeriv n i v z α)).1
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  change ℓ * (∑ i, ∑ α, ‖liftDeriv n i v z α‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  refine h.trans_eq ?_
  unfold energyForm
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  change (∑ j, ∑ α, ∑ β, liftDeriv n i v z α * A (z.1 - z.2 • n) i j α β *
    liftDeriv n j v z β) = ∑ α, liftDeriv n i v z α * (∑ j, ∑ β, A (z.1 - z.2 • n) i j α β *
    liftDeriv n j v z β)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

public instance torusFinite : IsFiniteMeasure (torus d) :=
  ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩

public abbrev grad {n : Point d} (v : LiftFunction d m) :=
  liftStack (fun i => liftDeriv n i v)

public theorem gradMem {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) :
    MemLp (grad (n := n) v) 2 (cylinderMeasure d) := by
  have h (i : Fin d) : MemLp (liftDeriv n i v) 2 (cylinderMeasure d) := by
    let L := (continuousMultilinearCurryFin0 ℝ (Arg d) (Value m)).toContinuousLinearEquiv
    have hm := L.toContinuousLinearMap.comp_memLp'
      (show MemLp (iteratedFDeriv ℝ 0 (liftDeriv n i v)) 2 (cylinderMeasure d) from hv.2.2 i 0)
    simpa [L, Function.comp_def] using hm
  exact MemLp.of_eval_piLp fun ⟨i, α⟩ => (h i).eval_piLp α

public theorem normLpTwoSq {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
    hf.aestronglyMeasurable]
  norm_num [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (‖f x‖))]

private theorem smallSlice {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ t > R, f t < ε := by
  by_contra! h
  have hi : Integrable (fun _ : ℝ => ε) (volume.restrict (Ioi R)) :=
    (hf.mono_set (Ioi_subset_Ioi hR)).mono' aestronglyMeasurable_const
      (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
          with t ht
          exact (abs_of_pos hε).trans_le (h t ht))
  have hm := (integrable_const_iff_isFiniteMeasure hε.ne').mp hi
  exact hm.measure_univ_lt_top.ne (by rw [Measure.restrict_apply_univ, Real.volume_Ioi])

private theorem meanNormalFlux {A : Coeff d m} (hA : SmoothCoefficients A)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : CoefficientBound 0 M A)
    {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m}
    (hv : LiftClass n v) (he : LiftEquation A n v) {t : ℝ} (ht : 0 < t) :
    ∑ i, n i • average (fun θ => liftFlux A n v i (θ, t)) = 0 := by
  let N := fun s => ∑ i, n i • average (fun θ => liftFlux A n v i (θ, s))
  have hD s (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt N 0 s := (fluxIdentities hA hv he hs).1
  have hN s (hs : 0 < s) : N s = N t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hD x hx).deriv) hs ht
  let W := grad (n := n) v
  let K := (d : ℝ) * ((m : ℝ) * (d * m * M))
  have hK : 0 ≤ K := by positivity
  have hB s (hs : 0 < s) : ‖N s‖ ≤ K * (Real.sqrt (average fun θ => ‖W (θ, s)‖ ^ 2)) := by
    have hcoord (i : Fin d) : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
    have hi (i : Fin d) :
        Integrable (fun θ => liftFlux A n v i (θ, s)) (torus d) :=
      ((TorusSmoothData.proof d _ (sliceSmooth (fluxNear hA hv i)
        (fluxPeriodic hA hv i) hs.le)).1 []).2
    have hWr (i : Fin d) : TorusSmooth (fun θ => liftDeriv n i v (θ, s)) :=
      sliceSmooth (nearDirection hv.1 _) (directionPeriodic hv.1 hv.2.1 _) hs.le
    have hW : TorusSmooth (fun θ => W (θ, s)) := by
      refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
      · rintro ⟨i, α⟩
        exact (EuclideanSpace.proj α).contDiff.comp (hWr i).1
      · intro θ k
        apply PiLp.ext
        rintro ⟨i, α⟩
        exact congrArg (fun x : Value m => x α) ((hWr i).2 θ k)
    obtain ⟨C, _, hC⟩ := (TorusSmoothData.proof d _ hW).2 0
    have hWmem : MemLp (fun θ => ‖W (θ, s)‖) 2 (torus d) :=
      MemLp.of_bound hW.1.continuous.norm.aestronglyMeasurable C
        (ae_of_all _ fun θ => by simpa [cellDerivs, abs_of_nonneg (norm_nonneg _)] using hC [] (by simp) θ)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := fun θ => ‖W (θ, s)‖) (g := fun _ => 1)
      (ae_of_all _ fun θ => norm_nonneg (W (θ, s))) (ae_of_all _ fun _ => zero_le_one)
      (by simpa using hWmem) (memLp_const (1 : ℝ))
    have hWint : (∫ θ, ‖W (θ, s)‖ ∂torus d) ≤ Real.sqrt (average fun θ => ‖W (θ, s)‖ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      simpa [average, Real.rpow_two, measureReal_def,
        (TorusQuotientMeasure.proof d).2] using hholder
    refine (norm_sum_le _ _).trans ?_
    have hrow (i : Fin d) : ‖n i • average (fun θ => liftFlux A n v i (θ, s))‖ ≤
        ((m : ℝ) * (d * m * M)) * Real.sqrt (average fun θ => ‖W (θ, s)‖ ^ 2) := by
      rw [norm_smul, ← one_mul (((m : ℝ) * (d * m * M)) * _)]
      refine mul_le_mul (hcoord i) ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _) zero_le_one
      refine (integral_mono (hi i).norm ((hWmem.integrable (by simp)).const_mul ((m : ℝ) * (d * m * M))) ?_).trans ?_
      · exact fun θ => fluxRowBound hA hM hM₀ n v i (θ, s)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hWint (by positivity)
    exact (Finset.sum_le_sum fun i _ => hrow i).trans_eq (by simp [K, mul_assoc])
  have hW2 : Integrable (fun z => ‖W z‖ ^ 2) (cylinderMeasure d) :=
    (memLp_two_iff_integrable_sq_norm (gradMem hv).aestronglyMeasurable).1 (gradMem hv)
  have hslice := hW2.integral_prod_right
  change IntegrableOn (fun s => average fun θ => ‖W (θ, s)‖ ^ 2) (Ioi (0 : ℝ)) at hslice
  by_contra! hzero
  have hε : 0 < (‖N t‖ / (K + 1)) ^ 2 := by
    exact pow_pos (div_pos (norm_pos_iff.mpr hzero) (by positivity)) _
  obtain ⟨s, hs, hsB⟩ := smallSlice hslice (R := 0) le_rfl hε
  have hnB := hB s hs
  rw [hN s hs] at hnB
  have hsq : Real.sqrt (average fun θ => ‖W (θ, s)‖ ^ 2) <
      ‖N t‖ / (K + 1) := (Real.sqrt_lt' (by positivity)).2 hsB
  have := mul_le_mul_of_nonneg_left hsq.le hK
  have hdiv : K * (‖N t‖ / (K + 1)) < ‖N t‖ := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [norm_pos_iff.mpr hzero]
  exact (not_lt_of_ge hnB) (this.trans_lt hdiv)

private theorem coeffWord (u : Point d → ℂ) (hu : TorusSmooth u)
    (a : List (Fin d)) (z : Fin d → ℤ) :
    cellCoeff (cellDerivs a u) z =
      (a.map (fun i => cellSymbol z (basis i))).prod * cellCoeff u z := by
  induction a with
  | nil => simp [cellDerivs]
  | cons i a ih =>
    unfold cellDerivs derivCoord
    rw [TorusFourierDerivative.proof d _ ((TorusSmoothData.proof d u hu).1 a).1,
      ih, List.map_cons, List.prod_cons, mul_assoc]

private theorem cutoffWeight {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (a b : ι) (k : ℕ) (hk : 2 ≤ k) (Lcut : ℝ) (hLcut : 1 ≤ Lcut) :
    L a ^ 2 * L b ^ 2 ≤ Lcut ^ 4 + (Lcut ^ (2 * k - 4))⁻¹ * ∑ i, (L i ^ k) ^ 2 := by
  obtain ⟨i, hai, hbi⟩ : ∃ i, L a ≤ L i ∧ L b ≤ L i := by
    rcases le_total (L a) (L b) with h | h
    · exact ⟨b, h, le_rfl⟩
    · exact ⟨a, le_rfl, h⟩
  have hab : L a ^ 2 * L b ^ 2 ≤ L i ^ 4 := by
    calc
      _ ≤ L i ^ 2 * L i ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (hL a) hai _) (pow_le_pow_left₀ (hL b) hbi _)
          (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hcut : 0 < Lcut := by linarith
  have hpow : 0 < Lcut ^ (2 * k - 4) := pow_pos hcut _
  have hsum : 0 ≤ ∑ j, (L j ^ k) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine hab.trans ?_
  by_cases hil : L i ≤ Lcut
  · exact (pow_le_pow_left₀ (hL i) hil 4).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hpow.le) hsum))
  · have hpower : L i ^ 4 ≤ (Lcut ^ (2 * k - 4))⁻¹ * (L i ^ k) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hpow]
      calc
        _ ≤ L i ^ 4 * L i ^ (2 * k - 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcut.le (le_of_not_ge hil) _) (pow_nonneg (hL i) _)
        _ = _ := by rw [← pow_add, ← pow_mul, show 4 + (2 * k - 4) = k * 2 by omega]
    exact hpower.trans ((mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg (L j ^ k)) (Finset.mem_univ i))
      (inv_nonneg.mpr hpow.le)).trans (le_add_of_nonneg_left (pow_nonneg hcut.le _)))

private theorem phaseFrequencySplit (u : Point d → ℂ) (hu : TorusSmooth u)
    (a b : Fin d) (k : ℕ) (hk : 2 ≤ k) (Lcut : ℝ) (hLcut : 1 ≤ Lcut) :
    normLp 2 (torus d) (cellDerivs [a, b] u) ^ 2 ≤
      Lcut ^ 4 * normLp 2 (torus d) u ^ 2 +
        (Lcut ^ (2 * k - 4))⁻¹ * ∑ i : Fin d,
          normLp 2 (torus d) (cellDerivs (List.replicate k i) u) ^ 2 := by
  have hp (w : List (Fin d)) :
      HasSum (fun z => ‖cellCoeff (cellDerivs w u) z‖ ^ 2)
        (normLp 2 (torus d) (cellDerivs w u) ^ 2) := by
    have hs := ((TorusSmoothData.proof d u hu).1 w).1
    obtain ⟨hi, h⟩ := TorusParseval.proof d _ hs
    rw [normLpTwoSq ((memLp_two_iff_integrable_sq_norm hs.1.continuous.aestronglyMeasurable).2 hi)]
    exact h
  have hr := ((hp []).mul_left (Lcut ^ 4)).add
    ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      hp (List.replicate k i)).mul_left (Lcut ^ (2 * k - 4))⁻¹)
  have hle (z : Fin d → ℤ) :
      ‖cellCoeff (cellDerivs [a, b] u) z‖ ^ 2 ≤
        Lcut ^ 4 * ‖cellCoeff u z‖ ^ 2 +
        (Lcut ^ (2 * k - 4))⁻¹ * ∑ i : Fin d,
          ‖cellCoeff (cellDerivs (List.replicate k i) u) z‖ ^ 2 := by
    let L := fun i : Fin d => ‖cellSymbol z (basis i)‖
    have hL (i) : 0 ≤ L i := norm_nonneg _
    simp only [coeffWord u hu, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.map_replicate, List.prod_replicate, norm_mul, norm_pow, mul_pow]
    change L a ^ 2 * L b ^ 2 * ‖cellCoeff u z‖ ^ 2 ≤
      Lcut ^ 4 * ‖cellCoeff u z‖ ^ 2 +
        (Lcut ^ (2 * k - 4))⁻¹ * ∑ i, (L i ^ k) ^ 2 * ‖cellCoeff u z‖ ^ 2
    rw [← Finset.sum_mul, ← mul_assoc ((Lcut ^ (2 * k - 4))⁻¹), ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact cutoffWeight L hL a b k hk Lcut hLcut
  exact (hp [a, b]).tsum_eq.symm.le.trans
    (((hp [a, b]).summable.tsum_le_tsum hle hr.summable).trans_eq hr.tsum_eq)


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

private theorem project_rows (n : Point d) (p : Point d)
    (hp : inner ℝ n p = 0) :
    (∑ i : Fin d, p i • (project n (basis i), -n i)) = ((p, 0) : Arg d) := by
  have hib (i : Fin d) : inner ℝ n (basis i) = n i := by
    simp [basis, EuclideanSpace.inner_single_right]
  have hs : ∑ i, p i * n i = 0 := by
    have h := congrArg (inner ℝ n) (sum_basis p)
    simpa only [inner_sum, real_inner_smul_right, hib, hp] using h
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, project, hib, smul_sub, Finset.sum_sub_distrib,
      smul_smul, sum_basis, ← Finset.sum_smul, hs, zero_smul, sub_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
      hs, neg_zero]

private theorem projectedPhase {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m}
    (hv : LiftClass n v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) (θ : Point d) :
    fderiv ℝ (fun x => v (x, t)) θ (project n (basis i)) =
      ∑ j, project n (basis i) j • liftDeriv n j v (θ, t) := by
  rw [cellDerivative hv.1 θ _ ht]
  have ho : inner ℝ n (project n (basis i)) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, sub_self]
  exact (congrArg (fderiv ℝ v (θ, t)) (project_rows n _ ho)).symm.trans
    (by simp only [map_sum, map_smul, liftDeriv])

public theorem tailFromFace {e g b : ℝ → ℝ} {ℓ : ℝ}
    (he : IntegrableOn e (Ioi (0 : ℝ))) (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hD : ∀ t > 0, HasDerivAt b (-g t) t) (hb : IntegrableOn (fun t => |b t|) (Ioi (0 : ℝ)))
    (hcol : ∀ t > 0, ℓ * e t ≤ g t) {T : ℝ} (hT : 0 < T) :
    ℓ * (∫ t in Ioi T, e t) ≤ |b T| := by
  have hgT := hg.mono_set (Ioi_subset_Ioi hT.le)
  have heT := he.mono_set (Ioi_subset_Ioi hT.le)
  have hmono : ℓ * (∫ t in Ioi T, e t) ≤ ∫ t in Ioi T, g t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (heT.const_mul _) hgT measurableSet_Ioi
      (fun t ht => hcol t (hT.trans ht))
  refine hmono.trans ?_
  have hlim := intervalIntegral_tendsto_integral_Ioi T hgT
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hFTC S (hS : T ≤ S) : (∫ t in T..S, g t) = b T - b S := by
    have hi : IntervalIntegrable g volume T S :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2 (hgT.mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hD t (hT.trans_le (by rw [uIcc_of_le hS] at ht; exact ht.1))) hi.neg
    rw [intervalIntegral.integral_neg] at h
    linarith
  by_contra! h
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (hlim.eventually (Ioi_mem_nhds (show |b T| + ((∫ t in Ioi T, g t) - |b T|) / 2 <
      ∫ t in Ioi T, g t by linarith)))
  obtain ⟨S, hS, hs⟩ := smallSlice hb (R := max T R) (hT.le.trans (le_max_left _ _))
    (ε := ((∫ t in Ioi T, g t) - |b T|) / 2) (by linarith)
  have hlt := hR S ((le_max_right T R).trans hS.le)
  dsimp at hlt
  rw [hFTC S ((le_max_left T R).trans hS.le)] at hlt
  linarith [le_abs_self (b T), neg_abs_le (b S)]


public theorem smoothMem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Point d → E} (hu : TorusSmooth u) : MemLp u 2 (torus d) := by
  obtain ⟨C, _, hC⟩ := (TorusSmoothData.proof d u hu).2 0
  exact MemLp.of_bound hu.1.continuous.aestronglyMeasurable C
    (ae_of_all _ fun θ => by simpa only [cellDerivs] using hC [] (by simp) θ)

private theorem projectCoordBound (n : Point d) (hn : ‖n‖ = 1) (i j : Fin d) :
    |project n (basis i) j| ≤ 2 := by
  have hi : |n i| ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  have hj : |n j| ≤ 1 := (PiLp.norm_apply_le n j).trans_eq hn
  have hb : |basis i j| ≤ 1 := by
    classical
    by_cases hij : j = i <;> simp [basis, hij]
  have hp : project n (basis i) j = basis i j - n i * n j := by
    simp [project, basis, EuclideanSpace.inner_single_right]
  rw [hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul hi hj (abs_nonneg (n j)) zero_le_one]

public theorem phaseSmallDivisor
    (d m : ℕ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C > 0, ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ →
      (∀ z : Fin d → ℤ, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ (v : LiftFunction d m), LiftClass n v →
    ∀ (t H Lcut : ℝ), 0 ≤ t → 0 ≤ H → 1 ≤ Lcut →
      (∀ i θ, ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖ ≤ H) →
      (average fun θ => ‖v (θ, t) - average (fun x => v (x, t))‖ ^ 2) ≤
        C / κ ^ 2 * (Lcut ^ 4 * (average fun θ => ‖grad (n := n) v (θ, t)‖ ^ 2) +
          (Lcut ^ (2 * k - 4))⁻¹ * H ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hcontrol⟩ := TorusTangentialControl.proof d 0
  let A : ℝ := (d : ℝ) * d ^ 2
  let C₁ : ℝ := (2 * d) ^ 2 * (1 + d)
  refine ⟨1 + m * (C₀ ^ 2 * A ^ 2 * C₁), by dsimp [A, C₁]; positivity, ?_⟩
  intro n κ hn hκ hdio v hv t H Lcut ht hH hLcut hhigh
  let e := average (fun θ => ‖grad (n := n) v (θ, t)‖ ^ 2)
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hLc : 0 < Lcut := by linarith
  let D := Lcut ^ 4 * e + (Lcut ^ (2 * k - 4))⁻¹ * H ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs := sliceSmooth hv.1 hv.2.1 ht
  let U := fun θ => v (θ, t) - average (fun x => v (x, t))
  have hU : TorusSmooth U := ⟨hs.1.sub contDiff_const, fun θ z => by simp [U, hs.2 θ z]⟩
  have hstack : TorusSmooth (fun θ => grad (n := n) v (θ, t)) := by
    refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
    · rintro ⟨i, α⟩
      exact (EuclideanSpace.proj α).contDiff.comp
        (sliceSmooth (nearDirection hv.1 _) (directionPeriodic hv.1 hv.2.1 _) ht).1
    · intro θ z
      exact PiLp.ext fun (i, α) => congrArg (fun x : Value m => x α)
        (directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i) t ht θ z)
  have heint := (memLp_two_iff_integrable_sq_norm (smoothMem hstack).aestronglyMeasurable).1
    (smoothMem hstack)
  have hα (α : Fin m) : (average fun θ => ‖U θ α‖ ^ 2) ≤
      (C₀ / κ) ^ 2 * A ^ 2 * C₁ * D := by
    let J : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj α)
    let u : Point d → ℂ := fun θ => J (v (θ, t))
    have hu : TorusSmooth u := ⟨J.contDiff.comp hs.1, fun θ z => congrArg J (hs.2 θ z)⟩
    let F := fun (i : Fin d) (z : Arg d) => ∑ j, project n (basis i) j • J (liftDeriv n j v z)
    have hF (i : Fin d) : SmoothNear (cylinder d) (F i) := by
      obtain ⟨V, hV, hsub, hV'⟩ := hv.1
      refine ⟨V, hV, hsub, ContDiffOn.sum fun j _ => ?_⟩
      have hj : ContDiffOn ℝ ∞ (liftDeriv n j v) V :=
        (hV'.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
      exact (J.contDiff.comp_contDiffOn hj).const_smul _
    have hper (i : Fin d) (s : ℝ) (hs : 0 ≤ s) : Periodic (fun θ => F i (θ, s)) := by
      intro θ z
      exact Finset.sum_congr rfl fun j _ => congrArg
        (fun w : Value m => project n (basis i) j • J w)
        (directionPeriodic hv.1 hv.2.1 (project n (basis j), -n j) s hs θ z)
    have hq (i : Fin d) : (fun θ => fderiv ℝ u θ (project n (basis i))) =
        fun θ => F i (θ, t) := by
      funext θ
      rw [show u = J ∘ (fun θ => v (θ, t)) from rfl,
        fderiv_comp θ J.differentiableAt (hs.1.differentiable (by simp) θ),
        J.fderiv, ContinuousLinearMap.comp_apply, projectedPhase hn hv i ht θ, map_sum]
      simp [F, map_smul]
    have hlo (i : Fin d) (θ : Point d) :
        ‖F i (θ, t)‖ ≤ (2 * d) * ‖grad (n := n) v (θ, t)‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
        2 * ‖grad (n := n) v (θ, t)‖) fun j _ => ?_).trans_eq (by simp; ring))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (projectCoordBound n hn i j)
        (by simpa [J, liftStack, vec] using PiLp.norm_apply_le (grad (n := n) v (θ, t)) (j, α))
        (norm_nonneg _) (by positivity)
    have hj (i : Fin d) (θ : Point d) :
        ‖iteratedFDeriv ℝ k (F i) (θ, t)‖ ≤ (2 * d) * H := by
      have hsm (j : Fin d) : ContDiffAt ℝ k (liftDeriv n j v) (θ, t) :=
        (nearAt (nearDirection hv.1 _) (z := (θ, t)) ht).of_le (by simp)
      have hCLM : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by simpa [J] using PiLp.norm_apply_le x α)
      have hid : iteratedFDeriv ℝ k (F i) (θ, t) =
          ∑ j, project n (basis i) j •
            (J.compContinuousMultilinearMap (iteratedFDeriv ℝ k (liftDeriv n j v) (θ, t))) := by
        unfold F
        have hn (j : Fin d) : ContDiffAt ℝ k (fun z => project n (basis i) j •
            J (liftDeriv n j v z)) (θ, t) :=
          (J.contDiff.contDiffAt.comp _ (hsm j)).const_smul _
        rw [iteratedFDeriv_fun_sum_apply (fun j _ => hn j)]
        apply Finset.sum_congr rfl
        intro j _
        have hj : ContDiffAt ℝ k (fun z => J (liftDeriv n j v z)) (θ, t) :=
          J.contDiff.contDiffAt.comp _ (hsm j)
        rw [iteratedFDeriv_const_smul_apply' hj]
        exact congrArg (fun L : (Arg d) [×k]→L[ℝ] ℂ => project n (basis i) j • L)
          (J.iteratedFDeriv_comp_left (hsm j) le_rfl)
      rw [hid]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * H)
        fun j _ => ?_).trans_eq (by simp; ring))
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (projectCoordBound n hn i j) ?_ (norm_nonneg _) (by positivity)
      exact (J.norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hCLM).trans (hhigh j θ))
    have hFmem (i : Fin d) (w : List (Fin d)) :
        MemLp (cellDerivs w (fun θ => F i (θ, t))) 2 (torus d) :=
      smoothMem ((TorusSmoothData.proof d _ (sliceSmooth (hF i) (hper i) ht)).1 w).1
    have hlowLp (i : Fin d) : normLp 2 (torus d) (fun θ => F i (θ, t)) ^ 2 ≤
        (2 * d) ^ 2 * e := by
      rw [normLpTwoSq (show MemLp (fun θ => F i (θ, t)) 2 (torus d) from hFmem i [])]
      unfold e average
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _ => sq_nonneg _
      · exact heint.const_mul _
      · exact ae_of_all _ fun θ => by
          change ‖F i (θ, t)‖ ^ 2 ≤ (2 * (d : ℝ)) ^ 2 * ‖grad (n := n) v (θ, t)‖ ^ 2
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hlo i θ) _
    have hhighLp (i j : Fin d) :
        normLp 2 (torus d) (cellDerivs (List.replicate k j) (fun θ => F i (θ, t))) ^ 2 ≤
          (2 * d) ^ 2 * H ^ 2 := by
      rw [normLpTwoSq (hFmem i _), ← mul_pow]
      refine (integral_mono (memLp_two_iff_integrable_sq_norm (hFmem i _).aestronglyMeasurable
        |>.1 (hFmem i _)) (integrable_const ((2 * (d : ℝ) * H) ^ 2)) (fun θ => ?_)).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _) ((phaseWordBound (hF i) ht _ θ).trans
          (by rw [List.length_replicate]; exact hj i θ)) _
      · simp [measureReal_def, (TorusQuotientMeasure.proof d).2]
    have hterms (i : Fin d) (a : Fin 2 → Fin d) :
        normLp 2 (torus d) (cellDerivs (List.ofFn a) (fun θ => F i (θ, t))) ≤ Real.sqrt (C₁ * D) := by
      have ha : List.ofFn a = [a 0, a 1] := by simp [List.ofFn_succ]
      rw [ha]
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by dsimp [C₁]; positivity)]
      refine (phaseFrequencySplit _ (sliceSmooth (hF i) (hper i) ht) _ _ k hk _ hLcut).trans ?_
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ => hhighLp i j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      dsimp [C₁, D]
      have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (pow_nonneg hLc.le (2 * k - 4)))
      have hl' := mul_le_mul_of_nonneg_left (hlowLp i) (pow_nonneg hLc.le 4)
      calc
        _ ≤ Lcut ^ 4 * ((2 * d) ^ 2 * e) +
            (Lcut ^ (2 * k - 4))⁻¹ * (d * ((2 * d) ^ 2 * H ^ 2)) := add_le_add hl' hh'
        _ ≤ _ := by
          have h1 := mul_nonneg (pow_nonneg hLc.le 4) he
          have h2 := mul_nonneg (inv_nonneg.mpr (pow_nonneg hLc.le (2 * k - 4))) (sq_nonneg H)
          nlinarith [mul_nonneg h1 (show 0 ≤ (2 * (d : ℝ)) ^ 2 * d by positivity),
            mul_nonneg h2 (sq_nonneg (2 * (d : ℝ)))]
    have hbase := hcontrol n κ hn hκ hdio u hu [] (by simp)
    simp only [cellDerivs, hq] at hbase
    have hsum : ∑ i : Fin d, ∑ a : Fin 2 → Fin d,
          normLp 2 (torus d) (cellDerivs (List.ofFn a) (fun θ => F i (θ, t))) ≤
          A * Real.sqrt (C₁ * D) :=
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hterms i a).trans_eq
        (by simp [A, mul_assoc])
    have hcenter : (fun θ => u θ - average u) = fun θ => J (U θ) := by
      funext θ
      rw [show average u = J (average (fun x => v (x, t))) from
        J.integral_comp_comm ((smoothMem hs).integrable (by simp))]
      exact (map_sub J _ _).symm
    rw [hcenter] at hbase
    have hsq := pow_le_pow_left₀ (show 0 ≤ normLp 2 (torus d) (fun θ => J (U θ)) from lpNorm_nonneg)
      (hbase.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) 2
    have hJ : MemLp (fun θ => J (U θ)) 2 (torus d) :=
      smoothMem ⟨J.contDiff.comp hU.1, fun θ z => congrArg J (hU.2 θ z)⟩
    rw [normLpTwoSq hJ,
      mul_pow, mul_pow, Real.sq_sqrt (by dsimp [C₁]; positivity)] at hsq
    simpa [J, average, mul_assoc] using hsq
  have hsu : (average fun θ => ‖U θ‖ ^ 2) =
      ∑ α : Fin m, average (fun θ => ‖U θ α‖ ^ 2) := by
    unfold average
    simp_rw [PiLp.norm_sq_eq_of_L2]
    exact integral_finsetSum _ fun α _ =>
      (memLp_two_iff_integrable_sq_norm ((smoothMem hU).eval_piLp α).aestronglyMeasurable).1
        ((smoothMem hU).eval_piLp α)
  rw [hsu]
  refine (Finset.sum_le_sum fun α _ => hα α).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hκ₂ : 0 < κ ^ 2 := pow_pos hκ _
  rw [div_pow]
  calc
    _ = (m * (C₀ ^ 2 * A ^ 2 * C₁)) / κ ^ 2 * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hκ₂.le) hD


public theorem averageMeasurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : ContinuousOn f (cylinder d)) :
    AEStronglyMeasurable (fun t => average (fun θ => f (θ, t))) (volume.restrict (Ioi 0)) := by
  have hm : MeasurableSet (cell d) := by
    rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
      ext; simp [cell]]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
      (PiLp.continuous_apply 2 _ i).measurable
  have ha : AEStronglyMeasurable f (cylinderMeasure d) := by
    rw [cylinderMeasure, torus, Measure.prod_restrict]
    exact (hf.mono fun _ hz => hz.2.le).aestronglyMeasurable (hm.prod measurableSet_Ioi)
  exact ha.prod_swap.integral_prod_right'

public theorem faceBound {A : Coeff d m} (hA : SmoothCoefficients A) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : CoefficientBound 0 M A) {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d m} (hv : LiftClass n v) (he : LiftEquation A n v) {t : ℝ} (ht : 0 < t) :
    |∑ i, n i * average (fun θ => inner ℝ (liftFlux A n v i (θ, t)) (v (θ, t)))| ≤
      ((d : ℝ) * (m * (d * m * M))) * Real.sqrt (average fun θ => ‖grad (n := n) v (θ, t)‖ ^ 2) *
        Real.sqrt (average fun θ => ‖v (θ, t) - average (fun x => v (x, t))‖ ^ 2) := by
  let u := fun θ => v (θ, t)
  let F := fun (i : Fin d) θ => liftFlux A n v i (θ, t)
  let U := fun θ => u θ - average u
  let N := fun θ => ∑ i, n i • F i θ
  let W := fun θ => grad (n := n) v (θ, t)
  let K := (d : ℝ) * (m * (d * m * M))
  have hK : 0 ≤ K := by positivity
  have hu := sliceSmooth hv.1 hv.2.1 ht.le
  have hU : TorusSmooth U := ⟨hu.1.sub contDiff_const, fun θ z => by simp [U, u, hu.2 θ z]⟩
  have hF (i : Fin d) := sliceSmooth (fluxNear hA hv i) (fluxPeriodic hA hv i) ht.le
  have hN : TorusSmooth N :=
    ⟨ContDiff.sum fun i _ => (hF i).1.const_smul _, fun θ z =>
      Finset.sum_congr rfl fun i _ => congrArg (fun y : Value m => n i • y) ((hF i).2 θ z)⟩
  have hW : TorusSmooth W := by
    refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
    · rintro ⟨i, α⟩
      exact (EuclideanSpace.proj α).contDiff.comp
        (sliceSmooth (nearDirection hv.1 _) (directionPeriodic hv.1 hv.2.1 _) ht.le).1
    · intro θ z
      exact PiLp.ext fun (i, α) => congrArg (fun x : Value m => x α)
        (directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i) t ht.le θ z)
  have hbound (θ) : ‖N θ‖ ≤ K * ‖W θ‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (m : ℝ) * (d * m * M) * ‖W θ‖) fun i _ => ?_).trans_eq (by simp [K, mul_assoc]))
    rw [norm_smul, ← one_mul ((m : ℝ) * (d * m * M) * _)]
    exact mul_le_mul ((PiLp.norm_apply_le n i).trans_eq hn) (fluxRowBound hA hM hM₀ n v i _)
      (norm_nonneg _) zero_le_one
  have hi : Integrable N (torus d) := (smoothMem hN).integrable (by simp)
  have ha : average N = 0 := by
    unfold average N
    rw [integral_finsetSum _ (fun i _ => show Integrable (fun θ => n i • F i θ) (torus d) from
      ((smoothMem (hF i)).integrable (by simp)).smul (n i))]
    simp only [integral_smul]
    exact meanNormalFlux hA hM₀ hM hn hv he ht
  have hpair :
      ∑ i, n i * average (fun θ => inner ℝ (F i θ) (u θ)) =
        average (fun θ => inner ℝ (N θ) (U θ)) := by
    have hsum : ∑ i, n i * average (fun θ => inner ℝ (F i θ) (u θ)) =
        average (fun θ => inner ℝ (N θ) (u θ)) := by
      unfold average N
      simp_rw [sum_inner, real_inner_smul_left]
      have hI (i : Fin d) : Integrable (fun θ => n i * inner ℝ (F i θ) (u θ)) (torus d) := by
        have hs : TorusSmooth (fun θ => inner ℝ (F i θ) (u θ)) :=
          ⟨(hF i).1.inner ℝ hu.1, fun θ z => congrArg₂ (inner ℝ) ((hF i).2 θ z) (hu.2 θ z)⟩
        exact ((smoothMem hs).integrable (by simp)).const_mul _
      rw [integral_finsetSum _ (fun i _ => hI i)]
      simp_rw [integral_const_mul]
    rw [hsum]
    have hswap : (fun θ => inner ℝ (N θ) (average u)) =
        fun θ => innerSL ℝ (average u) (N θ) := funext fun θ => real_inner_comm _ _
    have hh : (∫ θ, inner ℝ (N θ) (average u) ∂torus d) = 0 := by
      rw [hswap, (innerSL ℝ (average u)).integral_comp_comm hi, ← average, ha, map_zero]
    have hInt : Integrable (fun θ => inner ℝ (N θ) (u θ)) (torus d) :=
      (smoothMem (show TorusSmooth (fun θ => inner ℝ (N θ) (u θ)) from
        ⟨hN.1.inner ℝ hu.1, fun θ z => congrArg₂ (inner ℝ) (hN.2 θ z) (hu.2 θ z)⟩)).integrable (by simp)
    have hConst : Integrable (fun θ => inner ℝ (N θ) (average u)) (torus d) :=
      hswap ▸ (innerSL ℝ (average u)).integrable_comp hi
    change (∫ θ, inner ℝ (N θ) (u θ) ∂torus d) =
      ∫ θ, inner ℝ (N θ) (u θ - average u) ∂torus d
    simp_rw [inner_sub_right]
    rw [integral_sub hInt hConst, hh, sub_zero]
  rw [show |∑ i, n i * average (fun θ => inner ℝ (liftFlux A n v i (θ, t)) (v (θ, t)))| =
    |average (fun θ => inner ℝ (N θ) (U θ))| from congrArg abs hpair]
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun θ => ‖W θ‖) (g := fun θ => ‖U θ‖) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _) (by simpa using (smoothMem hW).norm)
    (by simpa using (smoothMem hU).norm)
  have hProd : Integrable (fun θ => ‖W θ‖ * ‖U θ‖) (torus d) :=
    (smoothMem hW).norm.integrable_mul (smoothMem hU).norm
  have hInt : Integrable (fun θ => inner ℝ (N θ) (U θ)) (torus d) :=
    (smoothMem ⟨hN.1.inner ℝ hU.1, fun θ z => congrArg₂ (inner ℝ) (hN.2 θ z) (hU.2 θ z)⟩).integrable (by simp)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm (hProd.const_mul K)
    (fun θ => (abs_real_inner_le_norm _ _).trans (mul_assoc K _ _ ▸
      mul_le_mul_of_nonneg_right (hbound θ) (norm_nonneg _)))).trans ?_)
  change (∫ θ, K * (‖W θ‖ * ‖U θ‖) ∂torus d) ≤ _
  rw [integral_const_mul]
  change K * _ ≤ K * _ * _
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [average, Real.rpow_two, W, U, u] using hHolder


public theorem jetMono {n : Point d} (v : LiftFunction d m) {a b : ℕ} (hab : a ≤ b) :
    liftGradJet n v a ≤ liftGradJet n v b := by
  unfold liftGradJet
  apply Finset.sum_le_sum
  intro i _
  let f := fun j : ℕ => normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j (liftDeriv n i v))
  change (∑ j : Fin (a + 1), f j) ≤ ∑ j : Fin (b + 1), f j
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => lpNorm_nonneg)

public theorem totalEnergy {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (r : ℕ) : (∫ z, ‖grad (n := n) v z‖ ^ 2 ∂cylinderMeasure d) ≤ liftGradJet n v r ^ 2 := by
  let f := fun (i : Fin d) => liftDeriv n i v
  have hrow (i : Fin d) : MemLp (f i) 2 (cylinderMeasure d) := by
    let L := (continuousMultilinearCurryFin0 ℝ (Arg d) (Value m)).toContinuousLinearEquiv
    have hi := L.toContinuousLinearMap.comp_memLp'
      (show MemLp (iteratedFDeriv ℝ 0 (f i)) 2 (cylinderMeasure d) from hv.2.2 i 0)
    simpa [L, Function.comp_def] using hi
  have hsq (z : Arg d) : ‖grad (n := n) v z‖ ^ 2 = ∑ i, ‖f i z‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    rfl
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hrow i).aestronglyMeasurable).1 (hrow i))]
  simp_rw [← normLpTwoSq (hrow _)]
  refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => lpNorm_nonneg)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => lpNorm_nonneg) ?_ 2)
  unfold liftGradJet
  exact Finset.sum_le_sum fun i _ => by
    have hj : MemLp (iteratedFDeriv ℝ 0 (f i)) 2 (cylinderMeasure d) := hv.2.2 i 0
    have hEq : normLp 2 (cylinderMeasure d) (f i) =
        normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ 0 (f i)) :=
      congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (hrow i).aestronglyMeasurable
        hj.aestronglyMeasurable (ae_of_all _ fun _ => norm_iteratedFDeriv_zero.symm))
    change normLp 2 (cylinderMeasure d) (f i) ≤ _
    rw [hEq]
    exact Finset.single_le_sum (f := fun j : Fin (r + 1) => normLp 2 (cylinderMeasure d)
        (iteratedFDeriv ℝ j.val (liftDeriv n i v))) (fun _ _ => lpNorm_nonneg)
        (Finset.mem_univ (0 : Fin (r + 1)))

public theorem youngCut (k : ℕ) (hk : 2 ≤ k) {L e H : ℝ} (hL : 0 < L)
    (he : 0 ≤ e) :
    Real.sqrt e * Real.sqrt (L ^ 4 * e + (L ^ (2 * k - 4))⁻¹ * H ^ 2) ≤
      L ^ 2 * e + (L ^ (2 * k - 2))⁻¹ * H ^ 2 := by
  let X := L ^ 2 * e
  let Y := (L ^ (2 * k - 2))⁻¹ * H ^ 2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (add_nonneg hX hY)
  change (Real.sqrt e * _) ^ 2 ≤ (X + Y) ^ 2
  rw [mul_pow, Real.sq_sqrt he, Real.sq_sqrt (by positivity)]
  have hp : L ^ 2 * (L ^ (2 * k - 2))⁻¹ = (L ^ (2 * k - 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hL.ne'), ← div_eq_inv_mul,
      eq_div_iff (pow_ne_zero _ hL.ne'), ← pow_add]
    congr 1
    omega
  calc
    _ = X ^ 2 + X * Y := by dsimp [X, Y]; rw [← hp]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hX hY, sq_nonneg Y]

public theorem dyadicDecay (q : ℕ) {U a : ℝ} (hU : 0 < U) (ha : 1 ≤ a)
    {E : ℝ → ℝ} (hm : ∀ {s t}, 0 ≤ s → s ≤ t → E t ≤ E s) (hB : ∀ s ≥ 0, E s ≤ U)
    (hstep : ∀ j : ℕ, E (a * 16 ^ (j + 1)) ≤ (16 ^ q)⁻¹ / 2 *
      (E (a * 16 ^ j) + U / (16 ^ q) ^ j)) :
    ∀ s ≥ 0, E s ≤ U * (1 + 16 * a) ^ q / (1 + s) ^ q := by
  have ha₀ : 0 < a := by linarith
  have hd (j : ℕ) : E (a * 16 ^ j) ≤ U / (16 ^ q) ^ j := by
    induction j with
    | zero => simpa using hB a ha₀.le
    | succ j ih =>
      refine (hstep j).trans ?_
      rw [pow_succ' (16 ^ q : ℝ) j]
      calc
        _ ≤ (16 ^ q)⁻¹ / 2 * (U / (16 ^ q) ^ j + U / (16 ^ q) ^ j) :=
          mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) (by positivity)
        _ = U / ((16 : ℝ) ^ q * ((16 : ℝ) ^ q) ^ j) := by field_simp; ring
  intro s hs
  by_cases hsmall : s < a
  · refine (hB s hs).trans ?_
    apply (le_div_iff₀ (by positivity)).2
    gcongr
    linarith
  have hex : ∃ j : ℕ, s < a * 16 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (s / a) (by norm_num : (1 : ℝ) < 16)
    exact ⟨j, by simpa only [mul_comm a] using (div_lt_iff₀ ha₀).1 hj⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, a * 16 ^ j ≤ s ∧ s < a * 16 ^ (j + 1) := by
    let h := Nat.find hex
    have hpos : 0 < h := by
      by_contra! hz
      have heq : h = 0 := by omega
      have hh : s < a * 16 ^ h := Nat.find_spec hex
      rw [heq, pow_zero, mul_one] at hh
      exact hsmall hh
    exact ⟨h - 1, le_of_not_gt (Nat.find_min hex (by omega)), by
      rw [show h - 1 + 1 = h by omega]
      exact Nat.find_spec hex⟩
  refine (hm (mul_nonneg ha₀.le (by positivity)) hj.1).trans ((hd j).trans ?_)
  have hp : 1 + s ≤ (1 + 16 * a) * 16 ^ j := by
    rw [pow_succ'] at hj
    have hx : 1 ≤ (16 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith [hj.2]
  have hb := pow_le_pow_left₀ (show 0 ≤ 1 + s by linarith) hp q
  rw [mul_pow, ← pow_mul, Nat.mul_comm j q, pow_mul] at hb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hU.le

end BoundaryLayers.TailAux
