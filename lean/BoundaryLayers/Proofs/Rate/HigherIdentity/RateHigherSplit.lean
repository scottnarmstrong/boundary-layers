/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherResidual
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Rate.HigherIdentity.RateHigherResidual
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The normalized four-component decomposition of SZ16 L3616–3678. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

open HigherIdentity

variable {d m : ℕ}

public theorem HigherIdentity.reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

public theorem HigherIdentity.domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  rw [hD]
  exact isOpen_lt hρ.continuous continuous_const

private theorem fluxLinear {A : Coeff d m} {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (a b : ℝ) (i : Fin d) :
    flux A (a • u + b • v) i x = a • flux A u i x + b • flux A v i x := by
  let C := contract (A x) i
  have h (j : Fin d) : derivCoord j (a • u + b • v) x =
      a • derivCoord j u x + b • derivCoord j v x := by
    change derivCoord j (fun y => a • u y + b • v y) x = _
    rw [derivAdd (u := fun y => a • u y) (v := fun y => b • v y)
      (hu.const_smul a) (hv.const_smul b), derivScale hu, derivScale hv]
  change C (fun j => derivCoord j (a • u + b • v) x) =
    a • C (fun j => derivCoord j u x) + b • C (fun j => derivCoord j v x)
  simp only [h]
  change C (a • (fun j => derivCoord j u x) + b • (fun j => derivCoord j v x)) = _
  rw [map_add, map_smul, map_smul]

private theorem classicalLinear {Ω : Domain d} {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {F G f g u v : Field d m} (hu : ClassicalNeumann Ω A F f u)
    (hv : ClassicalNeumann Ω A G g v) (a b : ℝ) :
    ClassicalNeumann Ω A (a • F + b • G) (a • f + b • g) (a • u + b • v) := by
  obtain ⟨V, hV, hKV, huV⟩ := hu.1
  obtain ⟨W, hW, hKW, hvW⟩ := hv.1
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hW
  have hKU : closure Ω.interior ⊆ U := subset_inter hKV hKW
  have hus : ContDiffOn ℝ ∞ u U := huV.mono inter_subset_left
  have hvs : ContDiffOn ℝ ∞ v U := hvW.mono inter_subset_right
  have hflux (i : Fin d) :
      EqOn (flux A (a • u + b • v) i) (fun y => a • flux A u i y + b • flux A v i y) U :=
    fun _ hx => fluxLinear (diffOnAt hU hus hx) (diffOnAt hU hvs hx) a b i
  refine ⟨⟨U, hU, hKU, (hus.const_smul a).add (hvs.const_smul b)⟩, ?_, ?_,
    (hu.2.2.2.1.smul a).add (hv.2.2.2.1.smul b), ?_⟩
  · intro x hx
    have hxu := hKU (subset_closure hx)
    have hd (i : Fin d) :
        derivCoord i (flux A (a • u + b • v) i) x =
          a • derivCoord i (flux A u i) x + b • derivCoord i (flux A v i) x := by
      have he := (hflux i).eventuallyEq_of_mem (hU.mem_nhds hxu)
      have hdu := diffOnAt hU (smoothCoord (fun i j α β => (hA i j α β).contDiffOn) hus hU i) hxu
      have hdv := diffOnAt hU (smoothCoord (fun i j α β => (hA i j α β).contDiffOn) hvs hU i) hxu
      calc
        derivCoord i (flux A (a • u + b • v) i) x =
            derivCoord i (fun y => a • flux A u i y + b • flux A v i y) x :=
          congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) he.fderiv_eq
        _ = _ := by
          rw [derivAdd (u := fun y => a • flux A u i y) (v := fun y => b • flux A v i y)
            (hdu.const_smul a) (hdv.const_smul b), derivScale hdu, derivScale hdv]
    change (-(∑ i, derivCoord i (flux A (a • u + b • v) i) x)) = a • F x + b • G x
    simp only [hd, Finset.sum_add_distrib, ← Finset.smul_sum, neg_add_rev, ← smul_neg]
    rw [show -(∑ i, derivCoord i (flux A u i) x) = F x from hu.2.1 hx,
      show -(∑ i, derivCoord i (flux A v i) x) = G x from hv.2.1 hx, add_comm]
  · intro x hx
    have hxu := hKU (frontier_subset_closure hx)
    change (∑ i, Ω.normal x i • flux A (a • u + b • v) i x) = a • f x + b • g x
    simp only [hflux _ hxu, smul_add, Finset.sum_add_distrib,
      smul_comm (Ω.normal x _), ← Finset.smul_sum]
    rw [show (∑ i, Ω.normal x i • flux A u i x) = f x from hu.2.2.1 x hx,
      show (∑ i, Ω.normal x i • flux A v i x) = g x from hv.2.2.1 x hx]
  · change (∫ x, a • u x + b • v x ∂bulk Ω) = 0
    rw [integral_add (f := fun x => a • u x) (g := fun x => b • v x)
      (hu.2.2.2.1.smul a) (hv.2.2.2.1.smul b), integral_smul, integral_smul,
      hu.2.2.2.2, hv.2.2.2.2, smul_zero, smul_zero, add_zero]

private theorem fluxDivLinear {U : Set (Point d)} (hU : IsOpen U)
    {G J : FluxField d m} (hG : ContDiffOn ℝ ∞ G U) (hJ : ContDiffOn ℝ ∞ J U)
    (a b : ℝ) {x : Point d} (hx : x ∈ U) :
    fluxDiv (a • G + b • J) x = a • fluxDiv G x + b • fluxDiv J x := by
  unfold fluxDiv
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg := diffOnAt hU (rowOn hG i) hx
  have hj := diffOnAt hU (rowOn hJ i) hx
  have hrow : fluxRow (a • G + b • J) i = fun y => a • fluxRow G i y + b • fluxRow J i y := by
    funext y
    ext α
    rfl
  rw [hrow, derivAdd (u := fun y => a • fluxRow G i y) (v := fun y => b • fluxRow J i y)
    (hg.const_smul a) (hj.const_smul b), derivScale hg, derivScale hj]

private theorem normalLinear (n : Point d → Point d) (G J : FluxField d m) (a b : ℝ) (x : Point d) :
    normalFlux n (a • G + b • J) x = a • normalFlux n G x + b • normalFlux n J x := by
  have hrow (i : Fin d) :
      fluxRow (a • G + b • J) i x = a • fluxRow G i x + b • fluxRow J i x := by
    ext α
    rfl
  simp only [normalFlux, hrow, smul_add, Finset.sum_add_distrib,
    smul_comm (n x _), ← Finset.smul_sum]

private theorem smoothNearNormal {Ω : Domain d} {G : FluxField d m}
    (hG : SmoothNear (closure Ω.interior) G) : SmoothNear (boundary Ω) (normalFlux Ω.normal G) := by
  obtain ⟨V, hV, hKV, hGV⟩ := hG
  obtain ⟨W, hW, hKW, hNW⟩ := Ω.smoothNormal
  refine ⟨V ∩ W, hV.inter hW, subset_inter (frontier_subset_closure.trans hKV) hKW, ?_⟩
  unfold normalFlux
  exact ContDiffOn.sum fun i _ =>
    (coordOn (hNW.mono inter_subset_right) i).smul ((rowOn hGV i).mono inter_subset_left)

private theorem solveNatural (hsolve : RateClassicalNeumann.Stmt)
    (Ω : Domain d) (B : Coeff d m) (ell : ℝ) (hd : 2 ≤ d)
    (hB : Elliptic ell B) (hBs : SmoothCoeffNear (closure Ω.interior) B)
    (G : FluxField d m) (hG : SmoothNear (closure Ω.interior) G) :
    ∃ v, RateNaturalNeumann Ω B G v := by
  obtain ⟨U, hU, hKU, hGU⟩ := hG
  have hF : SmoothNear (closure Ω.interior) (-fluxDiv G) :=
    ⟨U, hU, hKU, (ContDiffOn.sum fun i _ => derivOn hU (rowOn hGU i) i).neg⟩
  obtain ⟨hi, hj, he⟩ := DomainDivergence.proof Ω Ω.interior Ω.normal hd (reference Ω)
    G ⟨U, hU, hKU, hGU⟩ (Or.inl Ω.bounded)
  have hcomp : NeumannCompatibility Ω (-fluxDiv G) (normalFlux Ω.normal G) := by
    refine ⟨hi.neg, hj, ?_⟩
    change (∫ x, -fluxDiv G x ∂bulk Ω) + (∫ x, normalFlux Ω.normal G x ∂surface Ω) = 0
    rw [integral_neg, show (∫ x, fluxDiv G x ∂bulk Ω) =
      ∫ x, normalFlux Ω.normal G x ∂surface Ω from he, neg_add_cancel]
  obtain ⟨v, hv, _⟩ := hsolve Ω B ell (-fluxDiv G) (normalFlux Ω.normal G) hd hB hBs hF
    (smoothNearNormal ⟨U, hU, hKU, hGU⟩) hcomp
  exact ⟨v, hv⟩

private theorem centerClassical {Ω : Domain d} {B : Coeff d m}
    {w F g : Field d m} (hs : SmoothNear (closure Ω.interior) w) (hi : Integrable w (bulk Ω))
    (heq : EqOn (ellipticOp B w) F Ω.interior)
    (hbc : EqOn (fun x => conormal B (Ω.normal x) w x) g (boundary Ω)) :
    ClassicalNeumann Ω B F g (fun x => w x - volumeMean Ω.interior w) := by
  let c := volumeMean Ω.interior w
  obtain ⟨U, hU, hKU, hw⟩ := hs
  have hvol : volume Ω.interior < ⊤ := Ω.bounded.measure_lt_top
  have hp : 0 < volume Ω.interior := (domainOpen Ω).measure_pos volume Ω.nonempty
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr hvol.ne
  have hD (j : Fin d) (x : Point d) : derivCoord j (fun y => w y - c) x = derivCoord j w x := by
    simp [derivCoord, fderiv_sub_const]
  have hf (i : Fin d) : flux B (fun y => w y - c) i = flux B w i := by
    funext x
    simp only [flux, hD]
  refine ⟨⟨U, hU, hKU, hw.sub contDiffOn_const⟩, ?_, ?_, hi.sub (integrable_const _), ?_⟩
  · intro x hx
    change -(∑ i, derivCoord i (flux B (fun y => w y - c) i) x) = F x
    rw [show (∑ i, derivCoord i (flux B (fun y => w y - c) i) x) =
      ∑ i, derivCoord i (flux B w i) x by simp only [hf]]
    exact heq hx
  · intro x hx
    change (∑ i, Ω.normal x i • flux B (fun y => w y - c) i x) = g x
    rw [show (∑ i, Ω.normal x i • flux B (fun y => w y - c) i x) =
      ∑ i, Ω.normal x i • flux B w i x by simp only [hf]]
    exact hbc hx
  · change (∫ x, w x - c ∂bulk Ω) = 0
    rw [integral_sub hi (integrable_const _), integral_const, Measure.real,
      show bulk Ω univ = volume Ω.interior from Measure.restrict_apply_univ _]
    change (∫ x, w x ∂bulk Ω) - (volume Ω.interior).toReal • c = 0
    rw [show c = (volume Ω.interior).toReal⁻¹ • (∫ x, w x ∂bulk Ω) from rfl, smul_smul,
      mul_inv_cancel₀ (ENNReal.toReal_pos hp.ne' hvol.ne).ne', one_smul, sub_self]

/-- Solve the two compatible small flux problems and identify the sum by
normalized Neumann uniqueness. SZ16 L3616–3678. -/
public theorem RateHigherSplit.of_inputs (solve : RateClassicalNeumann.Stmt) :
    RateHigherSplit.Stmt := by
  intro d m Ω A H ell χ Φ ψ hd hE hA hχ hΦ hψ ε F g u u₀ v₁ v₂ hε hu hu₀ hv₁ hv₂
  dsimp only
  let B := oscillating A ε
  let p := oscillatingFlux Ω (rateHigherPrimitive Φ u₀) 0 ε
  let M := rateHigherMeanFlux A χ Φ ψ u₀
  let O := rateHigherOscFlux A χ Φ ψ ε u₀
  let L := rateHigherLastFlux A ψ ε u₀
  let G₃ := ε • O
  let G₄ := -(ε ^ 2 • L)
  let G := ε • M + ε • O - ε ^ 2 • L
  let w := fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
    ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x
  let w₀ := fun x => w x - volumeMean Ω.interior w
  have hd₂ : 2 ≤ d := by omega
  have hB : Elliptic ell B := ⟨hE.1, fun x ξ => hE.2 (ε⁻¹ • x) ξ⟩
  have hBs (i j : Fin d) (α β : Fin m) : ContDiff ℝ ∞ (fun x => B x i j α β) :=
    smoothPhase (hA.2 i j α β) ε
  have hBn : SmoothCoeffNear (closure Ω.interior) B :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hBs i j α β).contDiffOn⟩
  obtain ⟨U, hU, hKU, hslow⟩ := hu₀.1
  have hsMOL : ContDiffOn ℝ ∞ M U ∧ ContDiffOn ℝ ∞ O U ∧ ContDiffOn ℝ ∞ L U :=
    rateHigherFluxesSmoothOn hU hA hχ hΦ hψ hslow ε
  obtain ⟨hM, hO, hL⟩ := hsMOL
  have h₃ : ContDiffOn ℝ ∞ G₃ U := hO.const_smul ε
  have h₄ : ContDiffOn ℝ ∞ G₄ U := (hL.const_smul (ε ^ 2)).neg
  obtain ⟨v₃, hv₃⟩ := solveNatural solve Ω B ell hd₂ hB hBn G₃ ⟨U, hU, hKU, h₃⟩
  obtain ⟨v₄, hv₄⟩ := solveNatural solve Ω B ell hd₂ hB hBn G₄ ⟨U, hU, hKU, h₄⟩
  refine ⟨v₃, v₄, hv₃, hv₄, ?_⟩
  have hr := RateHigherResidual.proof Ω A H χ Φ ψ hd hA hχ hΦ hψ ε hε.1 F g u u₀ hu hu₀
  have hres : ClassicalNeumann Ω B (-fluxDiv G) (ε • p + normalFlux Ω.normal G) w₀ :=
    centerClassical hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.2.2
  have hg : G = (1 : ℝ) • (ε • M + G₃) + (1 : ℝ) • G₄ := by simp [G, G₃, G₄, sub_eq_add_neg]
  have hdG {x : Point d} (hx : x ∈ U) :
      fluxDiv G x = ε • fluxDiv M x + fluxDiv G₃ x + fluxDiv G₄ x := by
    rw [hg]
    have hMG : ContDiffOn ℝ ∞ (ε • M + G₃) U := (hM.const_smul ε).add h₃
    have he := fluxDivLinear hU hMG h₄ 1 1 hx
    have hf := fluxDivLinear hU hM h₃ ε 1 hx
    rw [he, one_smul, one_smul]
    simpa only [one_smul] using congrArg (fun v : Value m => v + fluxDiv G₄ x) hf
  have hnG (x : Point d) : normalFlux Ω.normal G x =
      ε • normalFlux Ω.normal M x + normalFlux Ω.normal G₃ x + normalFlux Ω.normal G₄ x := by
    rw [hg, normalLinear Ω.normal (ε • M + G₃) G₄ 1 1 x, one_smul, one_smul]
    have hf := normalLinear Ω.normal M G₃ ε 1 x
    simpa only [one_smul] using congrArg (fun v : Value m => v + normalFlux Ω.normal G₄ x) hf
  let v := ε • v₁ + ε • v₂ + v₃ + v₄
  have hv := classicalLinear hBs
    (classicalLinear hBs (classicalLinear hBs hv₁ hv₂ ε ε) hv₃ 1 1) hv₄ 1 1
  have hv' : ClassicalNeumann Ω B (-fluxDiv G) (ε • p + normalFlux Ω.normal G) v := by
    refine ⟨by simpa [v] using hv.1, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hh := hv.2.1 hx
      change ellipticOp B v x = -fluxDiv G x
      rw [hdG (hKU (subset_closure hx))]
      simpa [v, M, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_neg, neg_add,
        add_assoc, add_left_comm, add_comm] using hh
    · intro x hx
      have hh := hv.2.2.1 x hx
      rw [show (ε • p + normalFlux Ω.normal G) x = ε • p x + normalFlux Ω.normal G x from rfl,
        hnG]
      simpa [v, Pi.add_apply, Pi.smul_apply, add_assoc] using hh
    · simpa [v] using hv.2.2.2.1
    · simpa [v] using hv.2.2.2.2
  have hz : ClassicalNeumann Ω B 0 0 (0 : Field d m) := by
    have hflux (i : Fin d) : flux B (0 : Field d m) i = 0 := by
      funext x
      ext α
      simp [flux, vec, derivCoord, Pi.zero_def]
    refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, ?_, ?_, ?_, ?_⟩
    · intro x _
      change -(∑ i, derivCoord i (flux B 0 i) x) = 0
      simp only [hflux]
      simp [derivCoord, Pi.zero_def]
    · intro x _
      simp [conormal, hflux]
    · exact integrable_zero _ _ _
    · exact integral_zero _ _
  obtain ⟨z, _, uniq⟩ := solve Ω B ell 0 0 hd₂ hB hBn
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩
  have hdiff : ClassicalNeumann Ω B 0 0 (w₀ - v) := by
    simpa only [one_smul, neg_one_smul, add_neg_cancel, sub_eq_add_neg] using
      classicalLinear hBs hres hv' 1 (-1)
  intro x hx
  exact sub_eq_zero.mp ((uniq _ hdiff hx).trans (uniq _ hz hx).symm)

end BoundaryLayers
