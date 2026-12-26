/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Slab Green pairing and affine corrector algebra. SZ17 L565–585, L642–672; AKMP L1598–1607. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

private abbrev Arg (d : ℕ) := Point d × ℝ

variable {d m : ℕ}

private theorem near_direction_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (a : Arg d)
    {t : ℝ} (ht : 0 ≤ t) : Periodic (fun θ => fderiv ℝ f (θ, t) a) := by
  intro θ k
  let z : Arg d := (θ, t)
  let e : Arg d := (lattice k, 0)
  have h : EqOn (fun y => f (y + e)) f (cylinder d) := by
    rintro ⟨y, s⟩ hs
    simpa [e] using hp s hs y k
  have hz : z ∈ cylinder d := ht
  have h₁ := (smoothNear_at hf hz).differentiableAt (by simp)
  have hz' : z + e ∈ cylinder d := by simpa [z, e, cylinder] using ht
  have h₂ := (smoothNear_at hf hz').differentiableAt (by simp)
  have hdiff := ((cylinder_uniqueDiff d) z hz)
  have he := fderivWithin_congr' (𝕜 := ℝ) h hz
  have h₂' : DifferentiableAt ℝ (fun y => f (y + e)) z :=
    h₂.comp z (differentiableAt_id.add_const _)
  rw [fderivWithin_eq_fderiv hdiff h₂',
    fderivWithin_eq_fderiv hdiff h₁, fderiv_comp_add_right] at he
  simpa [z, e, Prod.add_def] using congrArg (fun L : Arg d →L[ℝ] E => L a) he

private theorem near_flux {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    (i : Fin d) : SmoothNear (cylinder d) (liftFlux A n u i) := by
  obtain ⟨U, hU, hsub, h⟩ := hu
  refine ⟨U, hU, hsub, (contDiffOn_piLp 2).2 fun α => ?_⟩
  change ContDiffOn ℝ ∞ (fun z : Arg d => ∑ j, ∑ β,
    A (z.1 - z.2 • n) i j α β * liftDeriv n j u z β) U
  have hs : ContDiff ℝ ∞ (fun z : Arg d => z.1 - z.2 • n) := by fun_prop
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hA.2 i j α β).comp hs).contDiffOn.mul ((contDiffOn_piLp 2).1
      ((h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) β)

private theorem flux_periodic {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t))) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) : Periodic (fun θ => liftFlux A n u i (θ, t)) := by
  intro θ k
  apply PiLp.ext
  intro α
  change (∑ j, ∑ β, A (θ + lattice k - t • n) i j α β * liftDeriv n j u (θ + lattice k, t) β) = _
  rw [show θ + lattice k - t • n = θ - t • n + lattice k by abel, hA.1]
  have h (j : Fin d) : liftDeriv n j u (θ + lattice k, t) = liftDeriv n j u (θ, t) :=
    near_direction_periodic hu hp (project n (basis j), -n j) ht θ k
  simp_rw [h]
  rfl

private def phaseBox (d : ℕ) : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private theorem phaseBox_compact (d : ℕ) : IsCompact (phaseBox d) := by
  have h : phaseBox d = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
      (univ.pi fun _ => Icc (0 : ℝ) 1) := by
    ext x
    exact (mem_univ_pi : (PiLp.homeomorph 2 (fun _ : Fin d => ℝ) x) ∈
      univ.pi (fun _ => Icc (0 : ℝ) 1) ↔ _).symm
  rw [h]
  exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem cell_subset_phaseBox (d : ℕ) : cell d ⊆ phaseBox d :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

private theorem average_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => average (fun θ => f (θ, s)))
      (average (fun θ => fderiv ℝ f (θ, t) (0, 1))) t := by
  obtain ⟨U, hU, hsub, hU'⟩ := hf
  let S : (ℝ × Point d) ≃L[ℝ] Arg d := ContinuousLinearEquiv.prodComm ℝ ℝ (Point d)
  let W : Set ℝ := {s | ∀ θ ∈ phaseBox d, (θ, s) ∈ U}
  have hW : IsOpen W :=
    isOpen_segmentDomain (phaseBox_compact d) (hU.preimage S.continuous)
  have htW : t ∈ W := fun θ _ => hsub (show (θ, t) ∈ cylinder d from ht)
  have hF : SmoothNear (W ×ˢ phaseBox d) (f ∘ S) :=
    ⟨S ⁻¹' U, hU.preimage S.continuous, fun z hz => hz.1 _ hz.2,
      hU'.comp S.contDiff.contDiffOn (fun _ hz => hz)⟩
  have h := hasFDerivAt_compactIntegral (μ := (volume : Measure (Point d)))
    (phaseBox_compact d) (cell_measurable d) (cell_subset_phaseBox d) hW hF htW
  have hd := h.hasDerivAt
  change HasDerivAt (fun s => average (fun θ => f (θ, s))) _ t at hd
  convert hd using 1
  have hi : Integrable (fun θ => partialFirst (f ∘ S) (t, θ)) (torus d) := by
    apply IntegrableOn.mono_set _ (cell_subset_phaseBox d)
    apply ContinuousOn.integrableOn_compact (phaseBox_compact d)
    intro θ hθ
    have hC : ContDiffAt ℝ ∞ (f ∘ S) (t, θ) :=
      smoothNear_at hF ⟨htW, hθ⟩
    have hC' := hC.fderiv_right (m := ∞) (by simp)
    exact ((hC'.continuousAt.clm_comp continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  change (∫ θ, fderiv ℝ f (θ, t) (0, 1) ∂torus d) =
    (∫ θ, partialFirst (f ∘ S) (t, θ) ∂torus d) 1
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) (cell_measurable d)] with θ hθ
  rw [partialFirst, ContinuousLinearMap.comp_apply, fderiv_comp (t, θ)
    ((hU'.contDiffAt (hU.mem_nhds (htW θ (cell_subset_phaseBox d hθ)))).differentiableAt (by simp))
    (S.differentiableAt), ContinuousLinearEquiv.fderiv]
  rfl

private theorem average_lift_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Arg d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (n : Point d) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) :
    average (fun θ => liftDeriv n i f (θ, t)) =
      -n i • average (fun θ => fderiv ℝ f (θ, t) (0, 1)) := by
  let u := fun θ => f (θ, t)
  have hu : TorusSmooth u := ⟨sliceSmooth hf ht, hp t ht⟩
  have hb (θ : Point d) : liftDeriv n i f (θ, t) =
      (∑ j, project n (basis i) j • derivCoord j u θ) -
        n i • fderiv ℝ f (θ, t) (0, 1) := by
    unfold liftDeriv
    rw [show ((project n (basis i), -n i) : Arg d) =
      (project n (basis i), 0) - n i • ((0, 1) : Arg d) by ext <;> simp,
      map_sub, map_smul, ← phase_derivative ((smoothNear_at hf
        (show (θ, t) ∈ cylinder d from ht)).differentiableAt (by simp))]
    congr 1
    conv_lhs => rw [← sum_basis (project n (basis i))]
    simp [derivCoord, u, map_sum, map_smul]
  have hD := TorusAverageDeriv.proof d u hu
  have hi : Integrable (fun θ => n i • fderiv ℝ f (θ, t) (0, 1)) (torus d) :=
    ((TorusSmoothData.proof d _ ⟨sliceSmooth (smoothNear_direction hf (0, 1)) ht,
      near_direction_periodic hf hp _ ht⟩).1 []).2.smul (n i)
  simp_rw [hb]
  unfold average
  let p (j : Fin d) := fun θ => project n (basis i) j • derivCoord j u θ
  let q := fun θ => n i • fderiv ℝ f (θ, t) (0, 1)
  change (∫ θ, (∑ j, p j θ) - q θ ∂torus d) = _
  have hj (j : Fin d) : Integrable (p j) (torus d) := (hD j).1.smul _
  rw [integral_sub (integrable_finsetSum _ fun j _ => hj j) hi,
    integral_finsetSum _ (fun j _ => hj j)]
  have hp0 (j : Fin d) : (∫ θ, p j θ ∂torus d) = 0 := by
    rw [show p j = fun θ => project n (basis i) j • derivCoord j u θ from rfl,
      integral_smul, ← average, (hD j).2, smul_zero]
  simp only [hp0, Finset.sum_const_zero, zero_sub, integral_smul, neg_smul]

private theorem average_conormal_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Fin d → Arg d → E} (n : Point d)
    (hf : ∀ i, SmoothNear (cylinder d) (F i))
    (hp : ∀ i t, 0 ≤ t → Periodic (fun θ => F i (θ, t)))
    (he : ∀ θ t, 0 < t → ∑ i, liftDeriv n i (F i) (θ, t) = 0) :
    ∀ t ≥ 0, average (fun θ => ∑ i, n i • F i (θ, t)) =
      average (fun θ => ∑ i, n i • F i (θ, 0)) := by
  let f (t : ℝ) := ∑ i, n i • average (fun θ => F i (θ, t))
  have ht (t : ℝ) (ht : 0 ≤ t) :
      average (fun θ => ∑ i, n i • F i (θ, t)) = f t := by
    unfold average f
    have hi (i : Fin d) : Integrable (fun θ => n i • F i (θ, t)) (torus d) :=
      (((TorusSmoothData.proof d _ ⟨sliceSmooth (hf i) ht, hp i t ht⟩).1 []).2.smul (n i))
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_smul, average]
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (∑ i, n i • average (fun θ => fderiv ℝ (F i) (θ, t) (0, 1))) t :=
    HasDerivAt.fun_sum fun i _ => (average_deriv (hf i) ht).const_smul (n i)
  have hz (t : ℝ) (ht : 0 < t) : deriv f t = 0 := by
    rw [(hd t ht.le).deriv]
    have he' := fun i => average_lift_direction (hf i) (hp i) n i ht.le
    have hi (i : Fin d) : Integrable (fun θ => liftDeriv n i (F i) (θ, t)) (torus d) :=
      ((TorusSmoothData.proof d _ ⟨sliceSmooth (smoothNear_direction (hf i) _) ht.le,
        near_direction_periodic (hf i) (hp i) _ ht.le⟩).1 []).2
    have hea (i : Fin d) : n i • average (fun θ => fderiv ℝ (F i) (θ, t) (0, 1)) =
        -average (fun θ => liftDeriv n i (F i) (θ, t)) := by
      rw [he' i, neg_smul, neg_neg]
    simp only [hea]
    rw [Finset.sum_neg_distrib]
    unfold average
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp [he _ _ ht]
  intro t ht₀
  rw [ht t ht₀, ht 0 le_rfl]
  have H : ∀ s > 0, f s = f 1 := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => hz t ht) hs zero_lt_one
  have h₀ : f 0 = f 1 := tendsto_nhds_unique
    ((hd 0 le_rfl).continuousAt.continuousWithinAt (s := Ioi 0))
    (tendsto_const_nhds.congr' (Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi 0] 0)
      fun x hx => (H x hx).symm))
  rcases eq_or_lt_of_le ht₀ with h | h
  · simp [← h]
  · exact (H t h).trans h₀.symm

private theorem vec_coord (f : Fin m → ℝ) (i : Fin m) : vec f i = f i := rfl

private theorem sum_coord {ι : Type*} (s : Finset ι) (f : ι → Value m) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (EuclideanSpace.proj i : Value m →L[ℝ] ℝ) f s

private theorem conormal_pairing {A : Coeff d m} {n : Point d} {u w : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u)
    (hw : SmoothNear (cylinder d) w)
    (hpu : ∀ t ≥ 0, Periodic (fun θ => u (θ, t)))
    (hpw : ∀ t ≥ 0, Periodic (fun θ => w (θ, t)))
    (heu : LiftEquation A n u) (hew : LiftEquation (adjoint A) n w) :
    let F (z : Arg d) := ∑ i, n i • liftFlux A n u i z
    let G (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n w i z
    ∀ t ≥ 0, average (fun θ => inner ℝ (G (θ, t)) (u (θ, t)) -
      inner ℝ (F (θ, t)) (w (θ, t))) =
        average (fun θ => inner ℝ (G (θ, 0)) (u (θ, 0)) -
          inner ℝ (F (θ, 0)) (w (θ, 0))) := by
  have hA' : SmoothCoefficients (adjoint A) :=
    ⟨fun θ k => congrArg (fun T : Tensor d m => fun i j => (T j i).transpose) (hA.1 θ k),
      fun i j α β => hA.2 j i β α⟩
  let F := liftFlux A n u
  let G := liftFlux (adjoint A) n w
  let Q (i : Fin d) (z : Arg d) := inner ℝ (G i z) (u z) - inner ℝ (F i z) (w z)
  have hpair {f g : Arg d → Value m} (hf : SmoothNear (cylinder d) f)
      (hg : SmoothNear (cylinder d) g) : SmoothNear (cylinder d) (fun z => inner ℝ (f z) (g z)) := by
    obtain ⟨U, hU, hs, hU'⟩ := hf
    obtain ⟨V, hV, ht, hV'⟩ := hg
    exact ⟨U ∩ V, hU.inter hV, subset_inter hs ht,
      (hU'.mono inter_subset_left).inner ℝ (hV'.mono inter_subset_right)⟩
  have hQ (i : Fin d) : SmoothNear (cylinder d) (Q i) := by
    obtain ⟨U, hU, hs, hU'⟩ := hpair (near_flux hA' hw i) hu
    obtain ⟨V, hV, ht, hV'⟩ := hpair (near_flux hA hu i) hw
    exact ⟨U ∩ V, hU.inter hV, subset_inter hs ht,
      (hU'.mono inter_subset_left).sub (hV'.mono inter_subset_right)⟩
  have hcross (z : Arg d) : ∑ i, inner ℝ (G i z) (liftDeriv n i u z) =
      ∑ i, inner ℝ (F i z) (liftDeriv n i w z) := by
    simp only [F, G, liftFlux, adjoint, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      vec_coord, Matrix.transpose_apply, Finset.mul_sum]
    let H (i : Fin d) (α : Fin m) (j : Fin d) (β : Fin m) :=
      liftDeriv n i u z α * (A (z.1 - z.2 • n) j i β α * liftDeriv n j w z β)
    change (∑ i, ∑ α, ∑ j, ∑ β, H i α j β) = _
    calc
      _ = ∑ i, ∑ j, ∑ β, ∑ α, H i α j β := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ β, ∑ i, ∑ α, H i α j β := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro β _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro α _
        dsimp [H]
        ring
  have hdiv (θ : Point d) (t : ℝ) (ht : 0 < t) :
      ∑ i, liftDeriv n i (Q i) (θ, t) = 0 := by
    let z : Arg d := (θ, t)
    have hz : z ∈ cylinder d := ht.le
    have hcalc (i : Fin d) : liftDeriv n i (Q i) z =
        (inner ℝ (liftDeriv n i (G i) z) (u z) + inner ℝ (G i z) (liftDeriv n i u z)) -
          (inner ℝ (liftDeriv n i (F i) z) (w z) + inner ℝ (F i z) (liftDeriv n i w z)) := by
      have hG := (smoothNear_at (near_flux hA' (n := n) hw i) hz).differentiableAt (by simp)
      have hF := (smoothNear_at (near_flux hA (n := n) hu i) hz).differentiableAt (by simp)
      have h₁ := hG.hasFDerivAt.inner ℝ ((smoothNear_at hu hz).differentiableAt (by simp)).hasFDerivAt
      have h₂ := hF.hasFDerivAt.inner ℝ ((smoothNear_at hw hz).differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ ((fun z => inner ℝ (G i z) (u z)) - fun z => inner ℝ (F i z) (w z))
        z (project n (basis i), -n i) = _
      rw [(h₁.sub h₂).fderiv]
      simp [liftDeriv, F, G, add_comm]
    change (∑ i, liftDeriv n i (Q i) z) = 0
    simp only [hcalc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_inner]
    dsimp [F, G, z]
    rw [heu θ t ht, hew θ t ht, inner_zero_left, inner_zero_left, zero_add, zero_add, sub_eq_zero]
    exact hcross z
  have he := average_conormal_const n hQ (fun i t ht θ k => by
    simp only [Q, G, F, flux_periodic hA' hw hpw i ht θ k, flux_periodic hA hu hpu i ht θ k,
      hpu t ht θ k, hpw t ht θ k]) hdiv
  simpa only [Q, F, G, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sum_inner, real_inner_smul_left] using he

private def shifted (n : Point d) : Arg d →L[ℝ] Point d :=
  ContinuousLinearMap.fst ℝ _ _ - (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight n

private theorem shifted_dir (n : Point d) (i : Fin d) :
    shifted n (project n (basis i), -n i) = basis i := by
  change project n (basis i) - (-n i) • n = basis i
  rw [project, real_inner_comm, inner_basis_left, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem lift_comp_shifted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {n : Point d} {z : Arg d} (hf : DifferentiableAt ℝ f (shifted n z))
    (i : Fin d) :
    liftDeriv n i (f ∘ shifted n) z = derivCoord i f (shifted n z) := by
  rw [liftDeriv, fderiv_comp z hf (shifted n).differentiableAt, (shifted n).fderiv,
    ContinuousLinearMap.comp_apply, shifted_dir, derivCoord]

private theorem near_sum {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Arg d → E} (hf : ∀ i, SmoothNear (cylinder d) (f i)) :
    SmoothNear (cylinder d) (fun z => ∑ i, f i z) := by
  classical
  choose U hU hsub hdiff using hf
  exact ⟨⋂ i, U i, isOpen_iInter_of_finite hU, fun z hz => mem_iInter.mpr fun i => hsub i hz,
    ContDiffOn.sum fun i _ => (hdiff i).mono (iInter_subset U i)⟩

private theorem lift_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Arg d → E} {z : Arg d} (hf : ∀ i, DifferentiableAt ℝ (f i) z)
    (n : Point d) (i : Fin d) :
    liftDeriv n i (fun z => ∑ j, f j z) z = ∑ j, liftDeriv n i (f j) z := by
  unfold liftDeriv
  rw [fderiv_fun_sum (fun j _ => hf j), sum_apply]

private theorem lift_flux_sum {ι : Type} [Fintype ι]
    {f : ι → LiftFunction d m} {z : Arg d} (hf : ∀ i, DifferentiableAt ℝ (f i) z)
    (A : Coeff d m) (n : Point d) (i : Fin d) :
    liftFlux A n (fun z => ∑ j, f j z) i z = ∑ j, liftFlux A n (f j) i z := by
  apply PiLp.ext
  intro α
  simp only [liftFlux, vec_coord, lift_sum hf, sum_coord, Finset.mul_sum]
  calc
    (∑ k : Fin d, ∑ β : Fin m, ∑ j : ι,
      A (z.1 - z.2 • n) i k α β * liftDeriv n k (f j) z β) =
        ∑ k : Fin d, ∑ j : ι, ∑ β : Fin m, A (z.1 - z.2 • n) i k α β * liftDeriv n k (f j) z β :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem lift_flux_shifted {A : Coeff d m} {f : Field d m} {n : Point d}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (z : Arg d) :
    liftFlux A n (f ∘ shifted n) i z = flux A f i (shifted n z) := by
  apply PiLp.ext
  intro α
  simp only [liftFlux, flux, vec_coord, lift_comp_shifted (hf.differentiable (by simp) _)]
  rfl

private theorem adjoint_smooth {A : Coeff d m} (hA : SmoothCoefficients A) :
    SmoothCoefficients (adjoint A) :=
  ⟨fun θ k => congrArg (fun T : Tensor d m => fun i j => (T j i).transpose) (hA.1 θ k),
    fun i j α β => hA.2 j i β α⟩

private def correctedAffine (χ : Corrector d m) (k : Fin d) (β : Fin m) : Field d m :=
  fun y => affine k β y + χ k β y

private theorem correctedAffine_smooth {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (correctedAffine χ k β) := by
  have h : ContDiff ℝ ∞ (fun y : Point d => y k • (basis β : Value m)) :=
    (EuclideanSpace.proj k : Point d →L[ℝ] ℝ).contDiff.smul contDiff_const
  exact h.add (hχ k β).1

private def affineLift (χ : Corrector d m) (n : Point d) (β : Fin m) : LiftFunction d m :=
  fun z => -(z.2 • basis β) + ∑ k, n k • χ k β (shifted n z)

private def layerSum (V : CylinderCorrector d m) (n : Point d) (β : Fin m) : LiftFunction d m :=
  fun z => ∑ k, n k • V k β z

private theorem affineLift_rep {χ : Corrector d m} {n : Point d} (hn : ‖n‖ = 1) (β : Fin m) :
    affineLift χ n β = fun z =>
      (∑ k, n k • correctedAffine χ k β (shifted n z)) -
        inner ℝ z.1 n • basis β := by
  funext z
  have h : ∑ k : Fin d, n k * (shifted n z) k = inner ℝ z.1 n - z.2 := by
    have hi : inner ℝ (shifted n z) n = inner ℝ z.1 n - z.2 := by
      change inner ℝ (z.1 - z.2 • n) n = _
      rw [inner_sub_left, real_inner_smul_left, norm_unit_inner n hn, mul_one]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hi
  simp only [affineLift, correctedAffine, affine, smul_add, smul_smul,
    Finset.sum_add_distrib, ← Finset.sum_smul, h, sub_smul]
  abel

private theorem affineLift_smooth {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (n : Point d) (β : Fin m) :
    ContDiff ℝ ∞ (affineLift χ n β) := by
  unfold affineLift
  exact ((contDiff_snd.smul contDiff_const).neg).add (ContDiff.sum fun k _ =>
    ((hχ k β).1.comp (shifted n).contDiff).const_smul _)

private theorem affineLift_periodic {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (n : Point d) (β : Fin m) (t : ℝ) :
    Periodic (fun θ => affineLift χ n β (θ, t)) := by
  intro θ k
  have h : shifted n (θ + lattice k, t) = shifted n (θ, t) + lattice k := by
    change θ + lattice k - t • n = θ - t • n + lattice k
    abel
  have hp (i : Fin d) := (hχ i β).2.1 (shifted n (θ, t)) k
  simp only [affineLift, h, hp]

private theorem affineLift_flux {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) {n : Point d} (hn : ‖n‖ = 1) (β : Fin m)
    (i : Fin d) (z : Arg d) :
    liftFlux A n (affineLift χ n β) i z =
      ∑ k, n k • flux A (correctedAffine χ k β) i (shifted n z) := by
  have hb : ∀ j, liftDeriv n j (fun z : Arg d => inner ℝ z.1 n • (basis β : Value m)) z = 0 := by
    intro j
    let N : Arg d →L[ℝ] Value m :=
      ((innerSL ℝ n).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)).smulRight (basis β)
    have he : (fun z : Arg d => inner ℝ z.1 n • (basis β : Value m)) = N := by
      funext z
      change inner ℝ z.1 n • basis β = inner ℝ n z.1 • basis β
      rw [real_inner_comm z.1 n]
    rw [he, liftDeriv, N.fderiv]
    change inner ℝ n (project n (basis j)) • basis β = 0
    rw [project, inner_sub_right, real_inner_smul_right, norm_unit_inner n hn, mul_one, sub_self, zero_smul]
  have hg (j : Fin d) : liftDeriv n j (affineLift χ n β) z =
      ∑ k, n k • derivCoord j (correctedAffine χ k β) (shifted n z) := by
    rw [affineLift_rep hn]
    have hfun (k : Fin d) : DifferentiableAt ℝ
        (fun z => n k • correctedAffine χ k β (shifted n z)) z :=
      (((correctedAffine_smooth hχ k β).comp (shifted n).contDiff).const_smul _).differentiable (by simp) _
    let N : Arg d →L[ℝ] Value m :=
      ((innerSL ℝ n).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)).smulRight (basis β)
    have hdiff : DifferentiableAt ℝ
        (fun z : Arg d => inner ℝ z.1 n • (basis β : Value m)) z := by
      have he : (fun z : Arg d => inner ℝ z.1 n • (basis β : Value m)) = N := by
        funext z
        change inner ℝ z.1 n • basis β = inner ℝ n z.1 • basis β
        rw [real_inner_comm z.1 n]
      rw [he]
      exact N.differentiableAt
    have he (k : Fin d) : liftDeriv n j (fun z => n k • correctedAffine χ k β (shifted n z)) z =
        n k • derivCoord j (correctedAffine χ k β) (shifted n z) := by
      change fderiv ℝ (n k • (correctedAffine χ k β ∘ shifted n)) z
        (project n (basis j), -n j) = _
      rw [fderiv_const_smul
        (((correctedAffine_smooth hχ k β).comp (shifted n).contDiff).differentiable (by simp) _)]
      change n k • liftDeriv n j (correctedAffine χ k β ∘ shifted n) z = _
      rw [lift_comp_shifted ((correctedAffine_smooth hχ k β).differentiable (by simp) _)]
    have h₁ : DifferentiableAt ℝ
        (fun z => ∑ k, n k • correctedAffine χ k β (shifted n z)) z :=
      DifferentiableAt.fun_sum (fun k _ => hfun k)
    have hh := fderiv_sub h₁ hdiff
    change fderiv ℝ ((fun z => ∑ k, n k • correctedAffine χ k β (shifted n z)) -
      fun z => inner ℝ z.1 n • basis β) z (project n (basis j), -n j) = _
    rw [hh, sub_apply, ← liftDeriv, ← liftDeriv, hb, sub_zero,
      lift_sum hfun]
    simp only [he]
  apply PiLp.ext
  intro α
  simp only [liftFlux, flux, vec_coord, hg, sum_coord, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  let F (j k : Fin d) (γ : Fin m) :=
    A (shifted n z) i j α γ * (n k * derivCoord j (correctedAffine χ k β) (shifted n z) γ)
  change (∑ j, ∑ γ, ∑ k, F j k γ) = _
  calc
    _ = ∑ j, ∑ k, ∑ γ, F j k γ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ γ, F j k γ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro γ _
      dsimp [F]
      ring

private theorem flux_cell_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    {f : Field d m} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (flux A f i) := by
  refine (contDiff_piLp 2).2 fun α => ?_
  change ContDiff ℝ ∞ (fun y => ∑ j, ∑ γ, A y i j α γ * derivCoord j f y γ)
  exact ContDiff.sum fun j _ => ContDiff.sum fun β _ => (hA.2 i j α β).mul
    ((contDiff_piLp 2).1 ((hf.fderiv_right (by simp)).clm_apply contDiff_const) β)

private theorem affineLift_equation {A : Coeff d m} {χ : Corrector d m}
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) {n : Point d}
    (hn : ‖n‖ = 1) (β : Fin m) : LiftEquation A n (affineLift χ n β) := by
  intro θ t _
  let φ (i k : Fin d) := flux A (correctedAffine χ k β) i
  have hs (i k : Fin d) : ContDiff ℝ ∞ (φ i k) :=
    flux_cell_smooth hA (correctedAffine_smooth hχ k β) i
  have hf (i : Fin d) : liftFlux A n (affineLift χ n β) i =
      fun z => ∑ k, n k • φ i k (shifted n z) :=
    funext (affineLift_flux hχ hn β i)
  have he (i k : Fin d) : liftDeriv n i (fun z => n k • φ i k (shifted n z)) (θ, t) =
      n k • derivCoord i (φ i k) (shifted n (θ, t)) := by
    change fderiv ℝ (n k • (φ i k ∘ shifted n)) (θ, t) (project n (basis i), -n i) = _
    rw [fderiv_const_smul ((hs i k).comp (shifted n).contDiff |>.differentiable (by simp) _)]
    change n k • liftDeriv n i (φ i k ∘ shifted n) (θ, t) = _
    rw [lift_comp_shifted ((hs i k).differentiable (by simp) _)]
  have hsum (i : Fin d) := lift_sum
    (z := (θ, t)) (fun k => (((hs i k).comp (shifted n).contDiff).const_smul (n k)).differentiable (by simp) _) n i
  have hrow (i : Fin d) : liftDeriv n i (liftFlux A n (affineLift χ n β) i) (θ, t) =
      ∑ k, n k • derivCoord i (φ i k) (shifted n (θ, t)) := by
    rw [hf]
    change liftDeriv n i (fun z => ∑ k, n k • (φ i k ∘ shifted n) z) (θ, t) = _
    rw [hsum i]
    exact Finset.sum_congr rfl fun k _ => he i k
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  have h k : ∑ i, derivCoord i (φ i k) (shifted n (θ, t)) = 0 :=
    neg_eq_zero.mp ((hχ k β).2.2.2.2 _)
  simp [h]

private theorem near_add {f g : LiftFunction d m} (hf : SmoothNear (cylinder d) f)
    (hg : SmoothNear (cylinder d) g) : SmoothNear (cylinder d) (f + g) := by
  obtain ⟨U, hU, hs, hU'⟩ := hf
  obtain ⟨V, hV, ht, hV'⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hs ht,
    (hU'.mono inter_subset_left).add (hV'.mono inter_subset_right)⟩

private theorem flux_add_at {A : Coeff d m} {n : Point d} {v w : LiftFunction d m}
    {z : Arg d} (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) (i : Fin d) :
    liftFlux A n (v + w) i z = liftFlux A n v i z + liftFlux A n w i z := by
  apply PiLp.ext
  intro α
  simp only [liftFlux, liftDeriv, vec_coord, PiLp.add_apply, fderiv_add hv hw, add_apply,
    mul_add, Finset.sum_add_distrib]

private theorem flux_smul_at {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    {z : Arg d} (hv : DifferentiableAt ℝ v z) (a : ℝ) (i : Fin d) :
    liftFlux A n (a • v) i z = a • liftFlux A n v i z := by
  apply PiLp.ext
  intro α
  simp only [liftFlux, liftDeriv, vec_coord, PiLp.smul_apply, fderiv_const_smul hv,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro γ _
  ring

private theorem layerSum_smooth {A : Coeff d m} {V : CylinderCorrector d m}
    {χ : Corrector d m} {n : Point d} (hV : DirichletLayers A χ n V) (β : Fin m) :
    SmoothNear (cylinder d) (layerSum V n β) :=
  near_sum fun k => by
    obtain ⟨U, hU, hs, hU'⟩ := ((hV.2 k β).1.1.1)
    exact ⟨U, hU, hs, hU'.const_smul _⟩

private theorem layerSum_flux {A : Coeff d m} {V : CylinderCorrector d m}
    {χ : Corrector d m} {n : Point d} (hV : DirichletLayers A χ n V) (β : Fin m)
    (i : Fin d) {z : Arg d} (hz : z ∈ cylinder d) :
    liftFlux (adjoint A) n (layerSum V n β) i z =
      ∑ k, n k • liftFlux (adjoint A) n (V k β) i z := by
  have hdiff (k : Fin d) := (smoothNear_at ((hV.2 k β).1.1.1) hz).differentiableAt (by simp)
  unfold layerSum
  change liftFlux (adjoint A) n (fun z => ∑ k, (n k • V k β) z) i z = _
  rw [lift_flux_sum (fun k => (hdiff k).const_smul (n k))]
  exact Finset.sum_congr rfl fun k _ => flux_smul_at (hdiff k) (n k) i

private theorem layerSum_equation {A : Coeff d m} {V : CylinderCorrector d m}
    {χ : Corrector d m} {n : Point d} (hA : SmoothCoefficients A)
    (hV : DirichletLayers A χ n V) (β : Fin m) : LiftEquation (adjoint A) n (layerSum V n β) := by
  intro θ t ht
  let z : Arg d := (θ, t)
  have hU : IsOpen {z : Arg d | 0 < z.2} := isOpen_lt continuous_const continuous_snd
  have hE (i : Fin d) : (liftFlux (adjoint A) n (layerSum V n β) i) =ᶠ[𝓝 z]
      (fun z => ∑ k, n k • liftFlux (adjoint A) n (V k β) i z) :=
    Filter.mem_of_superset (hU.mem_nhds ht) fun y hy => layerSum_flux hV β i (show y ∈ cylinder d from (show 0 < y.2 from hy).le)
  have hd (i k : Fin d) : DifferentiableAt ℝ (liftFlux (adjoint A) n (V k β) i) z :=
    (smoothNear_at (near_flux (adjoint_smooth hA) ((hV.2 k β).1.1.1) i)
      (show z ∈ cylinder d from ht.le)).differentiableAt (by simp)
  have hD (i : Fin d) : liftDeriv n i (liftFlux (adjoint A) n (layerSum V n β) i) z =
      ∑ k, n k • liftDeriv n i (liftFlux (adjoint A) n (V k β) i) z := by
    rw [liftDeriv, (hE i).fderiv_eq]
    change liftDeriv n i (fun z => ∑ k, (n k • liftFlux (adjoint A) n (V k β) i) z) z = _
    rw [lift_sum (fun k => (hd i k).const_smul (n k))]
    apply Finset.sum_congr rfl
    intro k _
    rw [liftDeriv, fderiv_const_smul (hd i k), smul_apply]
    rfl
  change (∑ i, liftDeriv n i (liftFlux (adjoint A) n (layerSum V n β) i) z) = 0
  simp_rw [hD]
  rw [Finset.sum_comm]
  have he (k : Fin d) := (hV.2 k β).1.2.1 θ t ht
  simp only [← Finset.smul_sum, z, he, smul_zero, Finset.sum_const_zero]

private theorem equation_add {A : Coeff d m} {n : Point d} {u w : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u)
    (hw : SmoothNear (cylinder d) w) (heu : LiftEquation A n u)
    (hew : LiftEquation A n w) : LiftEquation A n (u + w) := by
  intro θ t ht
  let z : Arg d := (θ, t)
  have hz : z ∈ cylinder d := ht.le
  have hU : IsOpen {z : Arg d | 0 < z.2} := isOpen_lt continuous_const continuous_snd
  have he (i : Fin d) : liftFlux A n (u + w) i =ᶠ[𝓝 z]
      liftFlux A n u i + liftFlux A n w i :=
    Filter.mem_of_superset (hU.mem_nhds ht) fun y hy =>
      flux_add_at ((smoothNear_at hu (show y ∈ cylinder d from (show 0 < y.2 from hy).le)).differentiableAt (by simp))
        ((smoothNear_at hw (show y ∈ cylinder d from (show 0 < y.2 from hy).le)).differentiableAt (by simp)) i
  have hd (i : Fin d) :
      liftDeriv n i (liftFlux A n (u + w) i) z =
        liftDeriv n i (liftFlux A n u i) z + liftDeriv n i (liftFlux A n w i) z := by
    rw [liftDeriv, (he i).fderiv_eq,
      fderiv_add ((smoothNear_at (near_flux hA hu i) hz).differentiableAt (by simp))
        ((smoothNear_at (near_flux hA hw i) hz).differentiableAt (by simp)), add_apply]
    rfl
  change (∑ i, liftDeriv n i (liftFlux A n (u + w) i) z) = 0
  simp only [hd, Finset.sum_add_distrib, z, heu θ t ht, hew θ t ht, add_zero]

private theorem grad_envelope (hslab : LiftGradSlab.Stmt) {n : Point d}
    {v : LiftFunction d m} (hv : LiftClass n v) :
    ∃ S : ℝ → ℝ, MemLp S 2 (volume.restrict (Ioi 0)) ∧ (∀ t, 0 ≤ S t) ∧
      ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ S t := by
  obtain ⟨C, _, h⟩ := hslab d 0 m
  let s (i : Fin d) (t : ℝ) := sSup (range (fun θ => ‖liftDeriv n i v (θ, t)‖))
  have hs (i : Fin d) : Integrable (fun t => s i t ^ 2) (volume.restrict (Ioi 0)) := by
    simpa [s] using ((h n v hv).2 i).1
  let S (t : ℝ) := Real.sqrt (∑ i, s i t ^ 2)
  have hS (t : ℝ) : S t ^ 2 = ∑ i, s i t ^ 2 := Real.sq_sqrt (by positivity)
  have hmeas : AEStronglyMeasurable S (volume.restrict (Ioi 0)) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (integrable_finsetSum _ (fun i _ => hs i)).aestronglyMeasurable)
  refine ⟨S, (memLp_two_iff_integrable_sq hmeas).2 ?_, fun _ => Real.sqrt_nonneg _, ?_⟩
  · simpa only [hS] using integrable_finsetSum _ (fun i _ => hs i)
  · intro i θ t ht
    have hh (x : Point d) := (h n v hv).1 i x t ht
    simp only [norm_iteratedFDeriv_zero] at hh
    have hbound : BddAbove (range fun x => ‖liftDeriv n i v (x, t)‖) :=
      ⟨_, forall_mem_range.mpr hh⟩
    have he : ‖liftDeriv n i v (θ, t)‖ ≤ s i t := le_csSup hbound (mem_range_self θ)
    refine he.trans ?_
    have hb : s i t ^ 2 ≤ S t ^ 2 := by
      rw [hS]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (s k t)) (Finset.mem_univ i)
    nlinarith [Real.sqrt_nonneg (∑ i, s i t ^ 2)]

private theorem layer_growth (hslab : LiftGradSlab.Stmt) {n : Point d}
    (hn : ‖n‖ = 1) {v : LiftFunction d m} (hv : LiftClass n v) :
    ∃ C ≥ 0, ∀ θ t, 0 ≤ t → ‖v (θ, t) - v (θ, 0)‖ ≤ C * Real.sqrt t := by
  obtain ⟨S, hS, hS₀, hSbound⟩ := grad_envelope hslab hv
  let C := (d : ℝ) * Real.sqrt (∫ t in Ioi (0 : ℝ), S t ^ 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro θ t ht
  let F (s : ℝ) := fderiv ℝ v (θ, s) (0, 1)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun r => v (θ, r)) (F s) s :=
    depth_derivative ((smoothNear_at hv.1 (show (θ, s) ∈ cylinder d from
      (uIcc_of_le ht ▸ hs).1)).differentiableAt (by simp))
  have hcont : ContinuousOn F (uIcc 0 t) := by
    intro s hs
    exact ((smoothNear_at (smoothNear_direction hv.1 (0, 1)) (show (θ, s) ∈ cylinder d from
      (uIcc_of_le ht ▸ hs).1 : (θ, s) ∈ cylinder d)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hb (s : ℝ) (hs : 0 ≤ s) : ‖F s‖ ≤ (d : ℝ) * S s := by
    have he : (∑ i, n i • ((project n (basis i), -n i) : Arg d)) = -(0, 1) := by
      simp_rw [← liftDirection_basis, sum_liftDirection, liftDirection, project, norm_unit_inner n hn]
      simp
    have hh := congrArg (fderiv ℝ v (θ, s)) he
    simp only [map_sum, map_smul, map_neg] at hh
    change (∑ i, n i • liftDeriv n i v (θ, s)) = -F s at hh
    rw [← norm_neg, ← hh]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin d, S s := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        have hi : |n i| ≤ 1 := hn ▸ PiLp.norm_apply_le n i
        exact (mul_le_mul_of_nonneg_left (hSbound i θ s hs) (abs_nonneg _)).trans
          (by simpa using mul_le_mul_of_nonneg_right hi (hS₀ s))
      _ = _ := by simp
  have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hSloc := hS.mono_measure hμ
  have hones : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc 0 t)) := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hS₀) (ae_of_all _ fun _ => zero_le_one) (by simpa using hSloc) (by simpa using hones)
  have he : (∫ x in Ioc (0 : ℝ) t, S x) ≤
      Real.sqrt (∫ x in Ioc (0 : ℝ) t, S x ^ 2) * Real.sqrt t := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.volume_Ioc, ENNReal.toReal_ofReal, ht] using hh
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
    intervalIntegral.integral_of_le ht]
  refine (norm_integral_le_of_norm_le ((hSloc.integrable (by norm_num)).const_mul (d : ℝ)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact hb s hs.1.le
  · rw [integral_const_mul]
    have hh := integral_mono_measure hμ (ae_of_all _ fun x => sq_nonneg (S x)) hS.integrable_sq
    calc
      _ ≤ (d : ℝ) * (Real.sqrt (∫ x in Ioc (0 : ℝ) t, S x ^ 2) * Real.sqrt t) := by gcongr
      _ ≤ _ := by dsimp [C]; rw [mul_assoc]; gcongr

private theorem small_weighted_slice {S : ℝ → ℝ}
    (hS : MemLp S 2 (volume.restrict (Ioi 0))) (hS₀ : ∀ t, 0 ≤ S t) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ t > max T 1, (1 + Real.sqrt t) * S t < ε := by
  by_contra! h
  let U := Ioi (max T 1)
  have hμ : volume.restrict U ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun t ht => zero_lt_one.trans (lt_of_le_of_lt (le_max_right T 1) ht)) le_rfl
  have hi := ((hS.mono_measure hμ).integrable_sq).const_mul (4 / ε ^ 2)
  apply (not_integrableOn_Ioi_inv (a := max T 1)) (hi.mono' measurable_inv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := max T 1))] with t ht
  have ht₁ : 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht₀ : 0 < t := by linarith
  have hr : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht₁.le
  have hh : ε ≤ 2 * Real.sqrt t * S t := (h t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (hS₀ t))
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht₀.le), inv_eq_one_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ ht₀ (sq_pos_of_pos hε)).2
  have hh' : ε ^ 2 ≤ (2 * Real.sqrt t * S t) ^ 2 := by gcongr
  rw [mul_pow, mul_pow, Real.sq_sqrt ht₀.le] at hh'
  nlinarith

private theorem slice_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Arg d → E} (hf : SmoothNear (cylinder d) f)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun θ => f (θ, t)) (torus d) :=
  ((sliceSmooth hf ht).continuous.continuousOn.integrableOn_compact
    (phaseBox_compact d)).mono_set (cell_subset_phaseBox d)

private theorem average_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Point d → E}
    {C : ℝ} (hb : ∀ θ, ‖f θ‖ ≤ C) : ‖average f‖ ≤ C := by
  have : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  have hh := norm_integral_le_of_norm_le_const (μ := torus d) (ae_of_all _ hb)
  simpa [average, Measure.real, (TorusQuotientMeasure.proof d).2] using hh

private theorem periodic_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Point d → E} (hf : TorusSmooth f) : ∃ K ≥ 0, ∀ θ, ‖f θ‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := (TorusSmoothData.proof d f hf).2 0
  exact ⟨K, hK, fun θ => h [] (by simp) θ⟩

private theorem coeff_bound {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ K ≥ 0, ∀ y i j α β, |A y i j α β| ≤ K := by
  classical
  let I := Fin d × Fin d × Fin m × Fin m
  have h (p : I) : TorusSmooth (fun y => A y p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    ⟨hA.2 _ _ _ _, fun y z => congrArg (fun B : Tensor d m => B p.1 p.2.1 p.2.2.1 p.2.2.2) (hA.1 y z)⟩
  choose K hK hbound using fun p => periodic_bound (h p)
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK p, ?_⟩
  intro y i j α β
  exact (hbound (i,j,α,β) y).trans (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ (i,j,α,β)))

private theorem conormal_bound {A : Coeff d m} {n : Point d} {u : LiftFunction d m}
    (hn : ‖n‖ = 1) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hA : ∀ y i j α β, |A y i j α β| ≤ K) {z : Arg d}
    (hu : ∀ i, ‖liftDeriv n i u z‖ ≤ D) :
    ‖∑ i, n i • liftFlux A n u i z‖ ≤ ((d : ℝ)^2 * (m : ℝ)^2 * K) * D := by
  have hflux (i : Fin d) : ‖liftFlux A n u i z‖ ≤ (d : ℝ) * (m : ℝ)^2 * K * D := by
    rw [← sum_basis (liftFlux A n u i z)]
    refine (norm_sum_le _ _).trans ?_
    have hcoord (α : Fin m) : |liftFlux A n u i z α| ≤ (d : ℝ) * (m : ℝ) * K * D := by
      change |∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j u z β| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j : Fin d, ∑ β : Fin m, K * D := by
          apply Finset.sum_le_sum
          intro j _
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum
          intro β _
          rw [abs_mul]
          exact mul_le_mul (hA _ _ _ _ _) ((PiLp.norm_apply_le (liftDeriv n j u z) β).trans (hu j))
            (abs_nonneg _) hK
        _ = _ := by simp; ring
    calc
      _ ≤ ∑ α : Fin m, (d : ℝ) * (m : ℝ) * K * D := by
        apply Finset.sum_le_sum
        intro α _
        simpa [norm_smul, basis] using hcoord α
      _ = _ := by simp; ring
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, (d : ℝ) * (m : ℝ)^2 * K * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |n i| ≤ 1 := hn ▸ PiLp.norm_apply_le n i
      exact (mul_le_mul_of_nonneg_left (hflux i) (abs_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right hi (show 0 ≤ (d : ℝ) * (m : ℝ)^2 * K * D by positivity))
    _ = _ := by simp; ring

private theorem normal_flux_smooth {A : Coeff d m} {n : Point d} {u : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u) :
    SmoothNear (cylinder d) (fun z => ∑ i, n i • liftFlux A n u i z) :=
  near_sum fun i => by
    obtain ⟨U, hU, hs, hU'⟩ := near_flux (n := n) hA hu i
    exact ⟨U, hU, hs, hU'.const_smul _⟩

private theorem normal_flux_mean {A : Coeff d m} {n : Point d} {u : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u)
    (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ, t))) (he : LiftEquation A n u) :
    ∀ t ≥ 0, average (fun θ => ∑ i, n i • liftFlux A n u i (θ, t)) =
      average (fun θ => ∑ i, n i • liftFlux A n u i (θ, 0)) :=
  average_conormal_const n (near_flux hA hu) (fun i _ ht => flux_periodic hA hu hp i ht) he

private theorem mean_inner_const {f : Point d → Value m} (hf : Integrable f (torus d)) (a : Value m) :
    average (fun θ => inner ℝ (f θ) a) = inner ℝ (average f) a := by
  have h := ((innerSL ℝ a).integral_comp_comm hf)
  change (∫ x, inner ℝ a (f x) ∂torus d) = inner ℝ a (∫ x, f x ∂torus d) at h
  simpa only [average, real_inner_comm _ a] using h.symm.symm

end BoundaryLayers
