/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.SmoothRepresentative
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Coefficients
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Series
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.CellUniqueness
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Smooth recovery of the weak gradient jets, SZ16 L1051–1059 and AKMP L821–825. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section

namespace BoundaryLayers
namespace LiftSmooth

variable {d m : ℕ}

private def positive (d : ℕ) : Set (Point d × ℝ) := univ ×ˢ Ioi 0

private theorem positive_open : IsOpen (positive d) := isOpen_univ.prod isOpen_Ioi
private theorem positive_subset : positive d ⊆ cylinder d := fun _ h => h.2.le

private theorem positive_ae : ∀ᵐ z ∂cylinderMeasure d, z ∈ positive d := by
  change ∀ᵐ z ∂(torus d).prod (volume.restrict (Ioi (0 : ℝ))), z ∈ positive d
  have h := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 0) measurableSet_Ioi
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae h] with z hz
  exact ⟨mem_univ _, hz⟩

variable {a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ}

private theorem synth_measurable (hc : ∀ w p k, Continuous (a w p k))
    (w : List (Option (Fin d))) (p : Fin d × Fin m) : Measurable (synth a w p) := by
  apply Measurable.tsum
  intro k
  exact ((hc w p k).comp continuous_snd).measurable.mul
    ((TorusCharacterCalc.proof d k).1.1.continuous.comp continuous_fst).measurable

private theorem scalar_slice_memLp (W : LiftLp d m) (p : Fin d × Fin m) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (fun x => (W (x, t) p : ℂ)) 2 (torus d) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  let μ := torus d
  let ν := volume.restrict (Ioi (0 : ℝ))
  let L : Vec (Fin d × Fin m) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj p)
  have hW : MemLp (⇑W) 2 (μ.prod ν) := Lp.memLp W
  have hs := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  filter_upwards [hs.prod_left_ae, hW.aestronglyMeasurable.prodMk_right] with t ht hm
  have h : MemLp (fun x => W (x, t)) 2 μ := (memLp_two_iff_integrable_sq_norm hm).2 ht
  exact h.continuousLinearMap_comp L

private theorem synth_identify (K : List (Option (Fin d)) → LiftLp d m)
    (hc : ∀ w p k, Continuous (a w p k))
    (hae : ∀ w p k, a w p k =ᵐ[volume.restrict (Ioi (0 : ℝ))] rawCoeff (K w) p k)
    (hp : ∀ w p k i t, 0 ≤ t → a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (hb : ∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C)
    (w : List (Option (Fin d))) (p : Fin d × Fin m) :
    (fun z => (synth a w p z).re) =ᵐ[cylinderMeasure d] fun z => K w z p := by
  let μ := torus d
  let ν := volume.restrict (Ioi (0 : ℝ))
  let : IsProbabilityMeasure μ := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hslice : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, synth a w p (x, t) = (K w (x, t) p : ℂ) := by
    filter_upwards [scalar_slice_memLp (K w) p, ae_all_iff.2 (hae w p),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht ha ht'
    obtain ⟨hs, hs'⟩ := synth_slice hp hb w p t ht'.le
    obtain ⟨C, _, hC⟩ := (TorusSmoothData.proof d _ hs).2 0
    have hm : MemLp (fun x => synth a w p (x, t)) 2 μ :=
      MemLp.of_bound hs.1.continuous.aestronglyMeasurable C
        (Eventually.of_forall fun x => hC [] (by simp) x)
    exact cell_coeff_unique hm ht (fun k => (hs' k).trans (ha k))
  let f := synth a w p
  let g : Point d × ℝ → ℂ := fun z => (K w z p : ℂ)
  have hg : AEStronglyMeasurable g (μ.prod ν) :=
    (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj p).continuous).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (K w))
  let G := hg.mk g
  have hG := hg.stronglyMeasurable_mk.measurable
  have hGG := hg.ae_eq_mk
  have hmeas : MeasurableSet {z : Point d × ℝ | f z = G z} :=
    measurableSet_eq_fun (synth_measurable hc w p) hG
  have he : f =ᵐ[μ.prod ν] G := by
    have hswap : ∀ᵐ z ∂ν.prod μ, g (z.2,z.1) = G (z.2,z.1) :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hGG
    have hcols := Measure.ae_ae_of_ae_prod hswap
    have hh : ∀ᵐ z ∂ν.prod μ, f (z.2, z.1) = G (z.2, z.1) :=
      (Measure.ae_prod_iff_ae_ae (hmeas.preimage measurable_swap)).2
        (by filter_upwards [hslice, hcols] with t ht hc'; exact Filter.EventuallyEq.trans ht hc')
    exact (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hh
  exact (he.trans hGG.symm).mono fun z hz => congrArg Complex.re hz

private def rowJet (a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ)
    (w : List (Option (Fin d))) (i : Fin d) (z : Point d × ℝ) : Value m :=
  vec fun j => (synth a w (i, j) z).re

private theorem rowJet_regular
    (hs : ∀ w p, ContDiffOn ℝ ∞ (synth a w p) (cylinder d))
    (hd : ∀ w p z, z ∈ cylinder d →
        HasFDerivWithinAt (synth a w p) (jetLinear (fun i => synth a (i :: w) p z)) (cylinder d) z)
    (w : List (Option (Fin d))) (i : Fin d) :
    ContDiffOn ℝ ∞ (rowJet a w i) (cylinder d) ∧
    ∀ z ∈ cylinder d, HasFDerivWithinAt (rowJet a w i)
      (jetLinear (fun j => rowJet a (j :: w) i z)) (cylinder d) z := by
  refine ⟨(contDiffOn_piLp 2).2 (fun j => Complex.reCLM.contDiff.comp_contDiffOn (hs w (i,j))), ?_⟩
  intro z hz
  apply (hasFDerivWithinAt_piLp 2).2
  intro j
  have h := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z (hd w (i,j) z hz)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [jetLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, map_sum, map_smul]
  rfl

private theorem rowJet_ae (K : List (Option (Fin d)) → LiftLp d m)
    (ha : ∀ w p, (fun z => (synth a w p z).re) =ᵐ[cylinderMeasure d] fun z => K w z p)
    (w : List (Option (Fin d))) (i : Fin d) :
    rowJet a w i =ᵐ[cylinderMeasure d] fun z => vec fun j => K w z (i,j) := by
  have hh : ∀ᵐ z ∂cylinderMeasure d, ∀ j : Fin m, (synth a w (i,j) z).re = K w z (i,j) :=
    ae_all_iff.2 fun j => ha w (i,j)
  exact hh.mono fun z hz => PiLp.ext hz

private theorem rowJet_memLp (K : List (Option (Fin d)) → LiftLp d m)
    (ha : ∀ w p, (fun z => (synth a w p z).re) =ᵐ[cylinderMeasure d] fun z => K w z p)
    (w : List (Option (Fin d))) (i : Fin d) :
    MemLp (rowJet a w i) 2 (cylinderMeasure d) := by
  let L : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin m => EuclideanSpace.proj (i,j))
  have h : MemLp (fun z => L (K w z)) 2 (cylinderMeasure d) :=
    (Lp.memLp (K w)).continuousLinearMap_comp L
  exact h.ae_eq (rowJet_ae K ha w i).symm

private theorem rowJet_periodic
    (hp : ∀ w p k i t, 0 ≤ t → a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (hb : ∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C)
    (w : List (Option (Fin d))) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    Periodic (fun θ => rowJet a w i (θ,t)) := by
  intro x k
  apply PiLp.ext
  intro j
  exact congrArg Complex.re ((synth_slice hp hb w (i,j) t ht).1.2 x k)

private theorem row_extension_jets {F : LiftFunction d m} {i : Fin d}
    (hF : EqOn F (rowJet a [] i) (cylinder d))
    (hd : ∀ w z, z ∈ cylinder d →
      HasFDerivWithinAt (rowJet a w i) (jetLinear (fun j => rowJet a (j :: w) i z)) (cylinder d) z) :
    ∀ w, EqOn (liftDerivs w F) (rowJet a w i) (positive d) := by
  intro w
  induction w with
  | nil => exact hF.mono positive_subset
  | cons j w ih =>
    intro z hz
    have he : liftDerivs w F =ᶠ[𝓝 z] rowJet a w i :=
      Filter.mem_of_superset (positive_open.mem_nhds hz) ih
    have hh := (hd w z (positive_subset hz)).hasFDerivAt
      (mem_of_superset (positive_open.mem_nhds hz) positive_subset)
    change fderiv ℝ (liftDerivs w F) z (liftAxis j) = _
    rw [he.fderiv_eq, hh.fderiv, jetLinear_axis]

private theorem iterated_axes {F : LiftFunction d m} {U : Set (Point d × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (z : Point d × ℝ) (hz : z ∈ U) :
    ∀ (r : ℕ) (v : Fin r → Option (Fin d)),
      iteratedFDeriv ℝ r F z (fun j => liftAxis (v j)) = liftDerivs (List.ofFn v) F z := by
  intro r
  induction r generalizing z with
  | zero =>
    intro v
    simp [iteratedFDeriv_zero_apply, liftDerivs]
  | succ r ih =>
    intro v
    have hcd : ContDiffAt ℝ ∞ F z := (hF z hz).contDiffAt (hU.mem_nhds hz)
    have hdiff := hcd.differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl r)
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have he : (fun y => iteratedFDeriv ℝ r F y
        (Fin.tail (fun j => liftAxis (v j)))) =ᶠ[𝓝 z] liftDerivs (List.ofFn (Fin.tail v)) F := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact ih y hy (Fin.tail v)
    rw [he.fderiv_eq, List.ofFn_succ]
    rfl

private theorem multilinear_axis_bound (r : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Point d × ℝ) (Value m)) :
    ‖L‖ ≤ (1 + ∑ i : Option (Fin d), ‖axisDual i‖) ^ r *
      ∑ v : Fin r → Option (Fin d), ‖L (fun j => liftAxis (v j))‖ := by
  let C : ℝ := 1 + ∑ i : Option (Fin d), ‖axisDual i‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hi (i : Option (Fin d)) : ‖axisDual i‖ ≤ C :=
    (Finset.single_le_sum (f := fun i => ‖axisDual i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  apply L.opNorm_le_bound (by positivity)
  intro z
  have hL : L z = ∑ v : Fin r → Option (Fin d),
      (∏ j, axisDual (v j) (z j)) • L (fun j => liftAxis (v j)) := by
    have he : z = fun j => ∑ i : Option (Fin d), axisDual i (z j) • liftAxis i :=
      funext fun j => (axis_expansion (z j)).symm
    conv_lhs => rw [he]
    change L.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ]
    rfl
  rw [hL]
  calc
    _ ≤ ∑ v : Fin r → Option (Fin d),
        ‖(∏ j, axisDual (v j) (z j)) • L (fun j => liftAxis (v j))‖ := norm_sum_le _ _
    _ ≤ ∑ v : Fin r → Option (Fin d), (C ^ r * ∏ j, ‖z j‖) *
        ‖L (fun j => liftAxis (v j))‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_smul, norm_prod]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ∏ j, C * ‖z j‖ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
          ((axisDual (v j)).le_opNorm (z j)).trans
            (mul_le_mul_of_nonneg_right (hi _) (norm_nonneg _)))
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem row_energy {F : LiftFunction d m}
    (hF : SmoothNear (cylinder d) F)
    (hj : ∀ w, MemLp (liftDerivs w F) 2 (cylinderMeasure d))
    (r : ℕ) : MemLp (iteratedFDeriv ℝ r F) 2 (cylinderMeasure d) := by
  obtain ⟨U, hU, hsub, hsm⟩ := hF
  have hcont : ContinuousOn (iteratedFDeriv ℝ r F) U :=
    (hsm.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen r hU hz).symm)
  have hae : ∀ᵐ z ∂cylinderMeasure d, z ∈ U := positive_ae.mono fun z hz => hsub (positive_subset hz)
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ r F) (cylinderMeasure d) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hcont.aestronglyMeasurable hU.measurableSet
  let C : ℝ := (1 + ∑ i : Option (Fin d), ‖axisDual i‖) ^ r
  have hbound : MemLp (fun z => C * ∑ v : Fin r → Option (Fin d), ‖liftDerivs (List.ofFn v) F z‖)
      2 (cylinderMeasure d) :=
    by simpa only [Finset.sum_apply] using
      (memLp_finsetSum' (Finset.univ : Finset (Fin r → Option (Fin d)))
        (fun v _ => (hj (List.ofFn v)).norm)).const_mul C
  apply hbound.mono hm
  filter_upwards [hae] with z hz
  have h := multilinear_axis_bound r (iteratedFDeriv ℝ r F z)
  simp_rw [iterated_axes hU hsm z hz] at h
  exact h.trans (le_abs_self _)

private theorem stack_deriv {F : Fin d → LiftFunction d m}
    (hF : ∀ i, SmoothNear (cylinder d) (F i)) (w : List (Option (Fin d))) :
    EqOn (liftDerivs w (liftStack F)) (liftStack (fun i => liftDerivs w (F i))) (positive d) := by
  induction w with
  | nil => intro z _; rfl
  | cons j w ih =>
    intro z hz
    have he : liftDerivs w (liftStack F) =ᶠ[𝓝 z] liftStack (fun i => liftDerivs w (F i)) :=
      Filter.mem_of_superset (positive_open.mem_nhds hz) ih
    change fderiv ℝ (liftDerivs w (liftStack F)) z (liftAxis j) = _
    rw [he.fderiv_eq]
    apply PiLp.ext
    intro p
    obtain ⟨U, hU, hsub, hsm⟩ := hF p.1
    have hcd (w' : List (Option (Fin d))) : ContDiffOn ℝ ∞ (liftDerivs w' (F p.1)) U := by
      induction w' with
      | nil => exact hsm
      | cons k w' ih' => exact (ih'.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    -- Coordinate evaluation commutes with the derivative of the stacked smooth fields.
    have hstack : ContDiffOn ℝ ∞ (liftStack (fun i => liftDerivs w (F i))) (positive d) := by
      apply (contDiffOn_piLp 2).2
      intro q
      obtain ⟨V, hV, hVsub, hVsm⟩ := hF q.1
      have hJ (u : List (Option (Fin d))) : ContDiffOn ℝ ∞ (liftDerivs u (F q.1)) V := by
        induction u with
        | nil => exact hVsm
        | cons k u hu => exact (hu.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
      exact (EuclideanSpace.proj q.2).contDiff.comp_contDiffOn
        ((hJ w).mono (positive_subset.trans hVsub))
    have hh := ((hstack z hz).contDiffAt (positive_open.mem_nhds hz)).differentiableAt (by simp)
    have hrow := ((hcd w z (hsub (positive_subset hz))).contDiffAt
      (hU.mem_nhds (hsub (positive_subset hz)))).differentiableAt (by simp)
    have h₁ := ((EuclideanSpace.proj p).hasFDerivAt.comp z hh.hasFDerivAt).fderiv
    have h₂ := ((EuclideanSpace.proj p.2).hasFDerivAt.comp z hrow.hasFDerivAt).fderiv
    have heq : (⇑(EuclideanSpace.proj p) ∘ liftStack (fun i => liftDerivs w (F i))) =
        (⇑(EuclideanSpace.proj p.2) ∘ liftDerivs w (F p.1)) := rfl
    rw [heq, h₂] at h₁
    exact congrArg (fun L : (Point d × ℝ) →L[ℝ] ℝ => L (liftAxis j)) h₁.symm

end LiftSmooth

open LiftSmooth

/-- All weak coordinate jets have a periodic smooth representative on the closed cylinder. -/
public theorem LiftEnergySmooth.proof : LiftEnergySmooth.Stmt := by
  intro d m K hK
  obtain ⟨a, hc, hae, hd, hp, hb⟩ := coefficient_family K hK
  obtain ⟨hs, hsd⟩ := synth_regular hc hd hp hb
  have ha (w : List (Option (Fin d))) (p : Fin d × Fin m) :
      (fun z => (synth a w p z).re) =ᵐ[cylinderMeasure d] fun z => K w z p :=
    synth_identify K hc hae hp hb w p
  have hrows (w : List (Option (Fin d))) (i : Fin d) := rowJet_regular hs hsd w i
  choose F hF he using fun i : Fin d => LiftSmoothExtension.proof d m (rowJet a [] i) (hrows [] i).1
  have hj (i : Fin d) (w : List (Option (Fin d))) :
      EqOn (liftDerivs w (F i)) (rowJet a w i) (positive d) :=
    row_extension_jets (he i) (fun w => (hrows w i).2) w
  have hjae (i : Fin d) (w : List (Option (Fin d))) :
      liftDerivs w (F i) =ᵐ[cylinderMeasure d] rowJet a w i := positive_ae.mono (hj i w)
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine ⟨hF i, ?_, ?_⟩
    · intro t ht x k
      change F i (x + lattice k, t) = F i (x,t)
      rw [he i (show (x + lattice k,t) ∈ cylinder d from ht),
        he i (show (x,t) ∈ cylinder d from ht)]
      exact rowJet_periodic hp hb [] i t ht x k
    · intro r
      exact row_energy (hF i) (fun w => (rowJet_memLp K ha w i).ae_eq (hjae i w).symm) r
  · intro w
    have hrow : ∀ᵐ z ∂cylinderMeasure d, ∀ i : Fin d,
        liftDerivs w (F i) z = vec fun j => K w z (i,j) :=
      ae_all_iff.2 fun i => (hjae i w).trans (rowJet_ae K ha w i)
    filter_upwards [positive_ae (d := d), hrow] with z hz hr
    rw [stack_deriv hF w hz]
    apply PiLp.ext
    intro p
    exact congrArg (fun v : Value m => v p.2) (hr p.1)

end BoundaryLayers
