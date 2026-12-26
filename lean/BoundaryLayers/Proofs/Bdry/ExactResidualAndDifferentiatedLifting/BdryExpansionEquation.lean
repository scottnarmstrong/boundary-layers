/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Flux and conormal identities for PROOF §5. KLS L614–649 and L695–732,
SLN L10763–10819 and SZ16 L508–522. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem coord_sum {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin d) (a : I → Point d → E) (x : Point d)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) :
    derivCoord i (fun y => ∑ j, a j y) x = ∑ j, derivCoord i (a j) x := by
  exact congrArg (fun L : Point d →L[ℝ] E => L (basis i))
    (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (ha j).hasFDerivAt).fderiv |>.trans
    (sum_apply _ _ _)

private theorem coord_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {a : Point d → ℝ} {v : Point d → E} {x : Point d}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) :
    derivCoord i (fun y => a y • v y) x =
      a x • derivCoord i v x + derivCoord i a x • v x := by
  unfold derivCoord
  rw [(ha.hasFDerivAt.fun_smul hv.hasFDerivAt).fderiv]
  simp

private theorem affine_smooth (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (affine k β) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const

private theorem affine_coord (i k : Fin d) (α β : Fin m) (x : Point d) :
    derivCoord i (affine k β) x α = (if i = k then 1 else 0) * (if α = β then 1 else 0) := by
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  change fderiv ℝ L x (basis i) α = _
  rw [L.fderiv]
  by_cases hik : i = k <;> simp [L, basis, PiLp.single_apply, eq_comm, hik]

private theorem sum_affine_coord (z : Vec (Fin d × Fin m)) (i : Fin d) (α : Fin m)
    (x : Point d) :
    (∑ k, ∑ β, z (k, β) * derivCoord i (affine k β) x α) = z (i, α) := by
  simp [affine_coord, mul_ite]

private def coeffMap (A : Tensor d m) : Vec (Fin d × Fin m) →ₗ[ℝ] Vec (Fin d × Fin m) where
  toFun w := vec fun (i, α) => ∑ j, ∑ β, A i j α β * w (j, β)
  map_add' v w := by
    ext ⟨i, α⟩
    simp [vec, mul_add, Finset.sum_add_distrib]
  map_smul' a w := by
    ext ⟨i, α⟩
    simp [vec, Finset.mul_sum, mul_left_comm]

private theorem coeffMap_sub (A H : Tensor d m) (z : Vec (Fin d × Fin m)) :
    coeffMap (H - A) z = coeffMap H z - coeffMap A z := by
  ext ⟨i, α⟩
  simp [coeffMap, vec, sub_mul, Finset.sum_sub_distrib]

private theorem sum_affine_flux (H : Tensor d m) (z : Vec (Fin d × Fin m)) (x : Point d) :
    (∑ k, ∑ β, z (k, β) • affineFlux H k β x) = coeffMap H z := by
  ext ⟨i, α⟩
  simp [affineFlux, coeffMap, vec, mul_comm]

private theorem euclidean_sum {I J : Type*} [Fintype I] [Fintype J]
    (s : Finset I) (v : I → Vec J) (j : J) :
    (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v s

private def columnDeriv (U : Corrector d m) (f : FluxField d m) : FluxField d m :=
  fun x => vec fun (i, α) => ∑ k, ∑ β, derivCoord i f x (k, β) * U k β x α

private theorem grad_apply (U : Corrector d m) (f : FluxField d m) (x : Point d)
    (hf : DifferentiableAt ℝ f x) (hU : ∀ k β, DifferentiableAt ℝ (U k β) x) :
    gradVec (bdryApply U f) x =
      bdryApply (fun k β => gradVec (U k β)) f x + columnDeriv U f x := by
  ext ⟨i, α⟩
  have hs (k : Fin d) (β : Fin m) : DifferentiableAt ℝ (fun y => f y (k, β)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (k, β)).differentiableAt.comp x hf
  have hc (k : Fin d) (β : Fin m) :
      derivCoord i (fun y => f y (k, β)) x = derivCoord i f x (k, β) :=
    congrArg (fun L : Point d →L[ℝ] ℝ => L (basis i))
      (((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv)
  change derivCoord i (fun y => ∑ k, ∑ β, f y (k, β) • U k β y) x α = _
  rw [coord_sum i (fun k y => ∑ β, f y (k, β) • U k β y) x
    (fun k => DifferentiableAt.fun_sum fun β _ => (hs k β).smul (hU k β))]
  have hrow (k : Fin d) :
      derivCoord i (fun y => ∑ β, f y (k, β) • U k β y) x =
        ∑ β, (f x (k, β) • derivCoord i (U k β) x +
          derivCoord i f x (k, β) • U k β x) := by
    rw [coord_sum i (fun β y => f y (k, β) • U k β y) x
      (fun β => (hs k β).smul (hU k β))]
    exact Finset.sum_congr rfl fun β _ => by rw [coord_smul i (hs k β) (hU k β), hc]
  simp only [hrow, euclidean_sum, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, bdryApply, gradVec, vec, columnDeriv]

/-- KLS L614–629, with a smooth multiplier as in PROOF §5. -/
private theorem expansion_flux (A : Coeff d m) (H : Tensor d m) (U : Corrector d m)
    (ε : ℝ) (u u₀ : Field d m) (f : FluxField d m) (x : Point d)
    (hu : DifferentiableAt ℝ u x) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hf : DifferentiableAt ℝ f x) (hU : ∀ k β, DifferentiableAt ℝ (U k β) x) :
    actOnGradient (oscillating A ε) (gradVec (bdryExpansion u u₀ U f)) x =
      actOnGradient (oscillating A ε) (gradVec u) x -
        actOnGradient (fun _ => H) (gradVec u₀) x +
        (bdryResidual A H ε U u₀ f x - bdryApply (bdryFluxDefect A H U ε) f x) := by
  have hK (k : Fin d) (β : Fin m) : DifferentiableAt ℝ (bdryShift U k β) x :=
    (hU k β).sub ((affine_smooth k β).differentiable (by simp) x)
  have hsum : DifferentiableAt ℝ (bdryApply (bdryShift U) f) x :=
    DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun β _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).differentiableAt.comp x hf).smul (hK k β)
  have hgrad : gradVec (bdryExpansion u u₀ U f) x =
      gradVec u x - gradVec u₀ x - gradVec (bdryApply (bdryShift U) f) x := by
    ext ⟨i, α⟩
    simp only [gradVec, vec, PiLp.toLp_apply, PiLp.sub_apply, derivCoord]
    change fderiv ℝ (u - u₀ - bdryApply (bdryShift U) f) x (basis i) α = _
    rw [fderiv_sub (hu.sub hu₀) hsum, fderiv_sub hu hu₀]
    rfl
  have hshift : bdryApply (fun k β => gradVec (bdryShift U k β)) f x =
      bdryApply (fun k β => gradVec (U k β)) f x - f x := by
    ext ⟨i, α⟩
    simp only [bdryApply, euclidean_sum, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      gradVec, vec, bdryShift, derivCoord,
      fderiv_sub (hU _ _) ((affine_smooth _ _).differentiable (by simp) _),
      sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← sum_affine_coord (f x) i α x]
    rfl
  let L := coeffMap (oscillating A ε x)
  have hdefect : bdryApply (bdryFluxDefect A H U ε) f x =
      L (bdryApply (fun k β => gradVec (U k β)) f x) - coeffMap H (f x) := by
    change (∑ k, ∑ β, f x (k, β) •
      (L (gradVec (U k β) x) - affineFlux H k β x)) = _
    simp only [smul_sub, Finset.sum_sub_distrib, sum_affine_flux, bdryApply, map_sum, map_smul]
  change L (gradVec (bdryExpansion u u₀ U f) x) = L _ - coeffMap H _ +
    (coeffMap (H - oscillating A ε x) (gradVec u₀ x - f x) -
      L (columnDeriv (bdryShift U) f x) - _)
  rw [hgrad, grad_apply _ _ _ hf hK, hshift, hdefect, coeffMap_sub]
  simp only [map_add, map_sub]
  abel

private theorem smooth_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} (hS : IsOpen S) {u : Point d → E}
    (hu : ContDiffOn ℝ ∞ u S) (i : Fin d) :
    ContDiffOn ℝ ∞ (derivCoord i u) S :=
  (hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

private theorem smooth_grad {S : Set (Point d)} (hS : IsOpen S) {u : Field d m}
    (hu : ContDiffOn ℝ ∞ u S) : ContDiffOn ℝ ∞ (gradVec u) S :=
  contDiffOn_euclidean.mpr fun (i, α) =>
    (contDiffOn_euclidean.mp (smooth_coord hS hu i)) α

private theorem smooth_act {S : Set (Point d)} {A : Coeff d m} {W : FluxField d m}
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) S)
    (hW : ContDiffOn ℝ ∞ W S) : ContDiffOn ℝ ∞ (actOnGradient A W) S :=
  contDiffOn_euclidean.mpr fun (i, α) => by
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * W x (j, β)) S
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
      (hA i j α β).mul (contDiffOn_euclidean.mp hW (j, β))

private theorem smooth_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {V : Fin d → Fin m → Point d → E} {f : FluxField d m}
    (hV : ∀ k β, ContDiffOn ℝ ∞ (V k β) S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (bdryApply V f) S :=
  ContDiffOn.sum fun k _ => ContDiffOn.sum fun β _ =>
    (contDiffOn_euclidean.mp hf (k, β)).smul (hV k β)

private def rowMap (i : Fin d) : Vec (Fin d × Fin m) →ₗ[ℝ] Value m where
  toFun z := vec fun α => z (i, α)
  map_add' _ _ := by ext α; rfl
  map_smul' _ _ := by ext α; rfl

private theorem smooth_row {S : Set (Point d)} {V : FluxField d m}
    (hV : ContDiffOn ℝ ∞ V S) (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow V i) S :=
  contDiffOn_euclidean.mpr fun α => contDiffOn_euclidean.mp hV (i, α)

private theorem fluxDiv_sub {S : Set (Point d)} {P Q : FluxField d m}
    (hS : IsOpen S) (hP : ContDiffOn ℝ ∞ P S) (hQ : ContDiffOn ℝ ∞ Q S)
    {x : Point d} (hx : x ∈ S) :
    fluxDiv (P - Q) x = fluxDiv P x - fluxDiv Q x := by
  unfold fluxDiv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd {V : FluxField d m} (hV : ContDiffOn ℝ ∞ V S) :
      DifferentiableAt ℝ (fluxRow V i) x :=
    ((smooth_row hV i).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have hr : fluxRow (P - Q) i = fluxRow P i - fluxRow Q i := by
    funext y
    exact map_sub (rowMap i) (P y) (Q y)
  rw [hr]
  simp [derivCoord, fderiv_sub (hd hP) (hd hQ)]

private theorem fluxDiv_add {S : Set (Point d)} {P Q : FluxField d m}
    (hS : IsOpen S) (hP : ContDiffOn ℝ ∞ P S) (hQ : ContDiffOn ℝ ∞ Q S)
    {x : Point d} (hx : x ∈ S) :
    fluxDiv (P + Q) x = fluxDiv P x + fluxDiv Q x := by
  unfold fluxDiv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd {V : FluxField d m} (hV : ContDiffOn ℝ ∞ V S) :
      DifferentiableAt ℝ (fluxRow V i) x :=
    ((smooth_row hV i).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have hr : fluxRow (P + Q) i = fluxRow P i + fluxRow Q i := by
    funext y
    exact map_add (rowMap i) (P y) (Q y)
  rw [hr]
  simp [derivCoord, fderiv_add (hd hP) (hd hQ)]

private theorem diffAt_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} (hS : IsOpen S) {x : Point d} (hx : x ∈ S)
    {v : Point d → E} (hv : ContDiffOn ℝ ∞ v S) : DifferentiableAt ℝ v x :=
  (hv.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)

private theorem fluxDiv_apply {S : Set (Point d)} (hS : IsOpen S) {x : Point d} (hx : x ∈ S)
    {D : Fin d → Fin m → FluxField d m} {f : FluxField d m}
    (hD : ∀ k β, ContDiffOn ℝ ∞ (D k β) S) (hf : ContDiffOn ℝ ∞ f S)
    (hdiv : ∀ k β, fluxDiv (D k β) x = 0) :
    fluxDiv (bdryApply D f) x = ∑ k, ∑ β, ∑ i,
      derivCoord i f x (k, β) • fluxRow (D k β) i x := by
  let a := fun (k : Fin d) (β : Fin m) (y : Point d) => f y (k, β)
  have ha (k : Fin d) (β : Fin m) : DifferentiableAt ℝ (a k β) x :=
    diffAt_on hS hx (contDiffOn_euclidean.mp hf (k, β))
  have hder (i k : Fin d) (β : Fin m) : derivCoord i (a k β) x = derivCoord i f x (k, β) :=
    congrArg (fun L : Point d →L[ℝ] ℝ => L (basis i))
      (((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).hasFDerivAt.comp x (diffAt_on hS hx hf).hasFDerivAt).fderiv)
  have hrow (i : Fin d) : fluxRow (bdryApply D f) i =
      fun y => ∑ k, ∑ β, a k β y • fluxRow (D k β) i y := by
    funext y
    change rowMap i (∑ k, ∑ β, a k β y • D k β y) = _
    simp only [map_sum, map_smul]
    rfl
  have hcalc (i : Fin d) : derivCoord i (fluxRow (bdryApply D f) i) x = ∑ k, ∑ β,
      (a k β x • derivCoord i (fluxRow (D k β) i) x +
        derivCoord i f x (k, β) • fluxRow (D k β) i x) := by
    rw [hrow, coord_sum i (fun k y => ∑ β, a k β y • fluxRow (D k β) i y) x
      (fun k => DifferentiableAt.fun_sum fun β _ => (ha k β).smul (diffAt_on hS hx (smooth_row (hD k β) i)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coord_sum i (fun β y => a k β y • fluxRow (D k β) i y) x
      (fun β => (ha k β).smul (diffAt_on hS hx (smooth_row (hD k β) i)))]
    exact Finset.sum_congr rfl fun β _ => by
      rw [coord_smul i (ha k β) (diffAt_on hS hx (smooth_row (hD k β) i)), hder]
  unfold fluxDiv
  simp_rw [hcalc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  change a k β x • fluxDiv (D k β) x + _ = _
  rw [hdiv, smul_zero, zero_add]

private theorem div_const {z : Vec (Fin d × Fin m)} :
    fluxDiv (fun _ : Point d => z) = 0 := by
  funext x
  have hrow (i : Fin d) : fluxRow (fun _ : Point d => z) i = fun _ => rowMap i z := rfl
  simp [fluxDiv, hrow, derivCoord]

private theorem op_eq_div (A : Coeff d m) (u : Field d m) (x : Point d) :
    ellipticOp A u x = -fluxDiv (actOnGradient A (gradVec u)) x := rfl

private theorem div_congr {S : Set (Point d)} (hS : IsOpen S) {P Q : FluxField d m}
    (h : EqOn P Q S) {x : Point d} (hx : x ∈ S) : fluxDiv P x = fluxDiv Q x := by
  unfold fluxDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : fluxRow P i =ᶠ[𝓝 x] fluxRow Q i :=
    (h.eventuallyEq_of_mem (hS.mem_nhds hx)).fun_comp (rowMap i)
  exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) he.fderiv_eq

private def normalMap (n : Point d) : Vec (Fin d × Fin m) →ₗ[ℝ] Value m :=
  ∑ i, n i • rowMap i

private theorem normalMap_apply (n : Point d) (z : Vec (Fin d × Fin m)) :
    normalMap n z = ∑ i, n i • rowMap i z := by
  simp [normalMap]

private theorem normal_eq (n : Point d → Point d) (P : FluxField d m) (x : Point d) :
    normalFlux n P x = normalMap (n x) (P x) := by
  rw [normalMap_apply]
  rfl

private theorem fixed_domain (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem open_domain (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, heq, _⟩ := Ω.definingFunction
  rw [heq]
  exact isOpen_lt hρ.continuous continuous_const

private theorem green_homogeneous {Ω : Domain d} (hd : 2 ≤ d) {A : Coeff d m}
    {bc : BoundaryCondition} {F u v : Field d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : BdryTestSolution Ω bc A F u) (hv : SmoothNear (closure Ω.interior) v)
    (ht : bc = .dirichlet → EqOn v 0 (boundary Ω)) :
    (∫ x, gradientPair A (gradVec u) (gradVec v) x ∂bulk Ω) =
      ∫ x, inner ℝ (F x) (v x) ∂bulk Ω := by
  have hg := (DomainGreen.proof Ω Ω.interior Ω.normal hd (fixed_domain Ω)
    A u v hA hu.1 hv (.inl Ω.bounded)).2.2.2
  change (∫ x, gradientPair A (gradVec u) (gradVec v) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp A u x) (v x) ∂bulk Ω) +
      ∫ x, inner ℝ (conormal A (Ω.normal x) u x) (v x) ∂surface Ω at hg
  have hvol : (∫ x, inner ℝ (ellipticOp A u x) (v x) ∂bulk Ω) =
      ∫ x, inner ℝ (F x) (v x) ∂bulk Ω :=
    integral_congr_ae ((ae_restrict_mem (open_domain Ω).measurableSet).mono
      fun x hx => congrArg (fun z => inner ℝ z (v x)) (hu.2.1 hx))
  have hsurf : (∫ x, inner ℝ (conormal A (Ω.normal x) u x) (v x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet :
      MeasurableSet (boundary Ω))] with x hx
    cases bc with
    | dirichlet => simp [ht rfl hx]
    | conormal => simp [hu.2.2.1 x hx]
  rw [hvol, hsurf, add_zero] at hg
  exact hg

private theorem bulk_integrable {Ω : Domain d} {p : Point d → ℝ}
    (hp : ContinuousOn p (closure Ω.interior)) : Integrable p (bulk Ω) :=
  (hp.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure)).mono_set
    subset_closure

/-- The exact interior equation and matching conormal lifting. KLS L614–649,
L695–732 and PROOF §5.3. -/
public theorem BdryExpansionEquation.proof : BdryExpansionEquation.Stmt := by
  classical
  intro d m Ω A H χ U ε bc F u u₀ f hd hA hp hf
  obtain ⟨_, _, _hF, hu, hu₀, hU⟩ := hp
  obtain ⟨Tu, hTu, hΩu, hsu⟩ := hu.1
  obtain ⟨T₀, hT₀, hΩ₀, hs₀⟩ := hu₀.1
  choose T hT hΩT hsT using fun k β => (hU k β).1
  let S := (Tu ∩ T₀) ∩ ⋂ k, ⋂ β, T k β
  have hS : IsOpen S := (hTu.inter hT₀).inter
    (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite (hT k))
  have hΩS : closure Ω.interior ⊆ S := by
    intro x hx
    exact ⟨⟨hΩu hx, hΩ₀ hx⟩, mem_iInter.mpr fun k => mem_iInter.mpr fun β => hΩT k β hx⟩
  have hsuS := hsu.mono (show S ⊆ Tu from fun _ hx => hx.1.1)
  have hs₀S := hs₀.mono (show S ⊆ T₀ from fun _ hx => hx.1.2)
  have hsUS (k : Fin d) (β : Fin m) : ContDiffOn ℝ ∞ (U k β) S :=
    (hsT k β).mono fun _ hx => mem_iInter.mp (mem_iInter.mp hx.2 k) β
  let a := oscillating A ε
  let w := bdryExpansion u u₀ U f
  let G := bdryResidual A H ε U u₀ f
  let D := bdryFluxDefect A H U ε
  let R := G - bdryApply D f
  let P := actOnGradient a (gradVec u)
  let Q := actOnGradient (fun _ => H) (gradVec u₀)
  let W := actOnGradient a (gradVec w)
  have ha (i j : Fin d) (α β : Fin m) : ContDiff ℝ ∞ (fun x => a x i j α β) :=
    (hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)
  have hsa : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => a x i j α β) S :=
    fun i j α β => (ha i j α β).contDiffOn
  have hsK (k : Fin d) (β : Fin m) : ContDiffOn ℝ ∞ (bdryShift U k β) S :=
    (hsUS k β).sub (affine_smooth k β).contDiffOn
  have hsw : ContDiffOn ℝ ∞ w S :=
    (hsuS.sub hs₀S).sub (smooth_apply hsK hf.contDiffOn)
  have hsP : ContDiffOn ℝ ∞ P S := smooth_act hsa (smooth_grad hS hsuS)
  have hsQ : ContDiffOn ℝ ∞ Q S := smooth_act (fun _ _ _ _ => contDiffOn_const)
    (smooth_grad hS hs₀S)
  have hsD (k : Fin d) (β : Fin m) : ContDiffOn ℝ ∞ (D k β) S :=
    (smooth_act hsa (smooth_grad hS (hsUS k β))).sub contDiffOn_const
  have hsG : ContDiffOn ℝ ∞ G S := by
    change ContDiffOn ℝ ∞
      (actOnGradient (fun x => H - a x) (gradVec u₀ - f) -
        actOnGradient a (columnDeriv (bdryShift U) f)) S
    apply ContDiffOn.sub
    · exact smooth_act (fun i j α β => contDiffOn_const.sub (hsa i j α β))
        ((smooth_grad hS hs₀S).sub hf.contDiffOn)
    · apply smooth_act hsa
      apply contDiffOn_euclidean.mpr
      intro (i, α)
      change ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ β,
        derivCoord i f x (k, β) * bdryShift U k β x α) S
      exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun β _ =>
        ((contDiffOn_euclidean.mp (smooth_coord hS hf.contDiffOn i)) (k, β)).mul
          (contDiffOn_euclidean.mp (hsK k β) α)
  have hsR : ContDiffOn ℝ ∞ R S := hsG.sub (smooth_apply hsD hf.contDiffOn)
  have hsSource : ContDiffOn ℝ ∞ (bdryResidualSource A H ε U f) S := by
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun β _ => ContDiffOn.sum fun i _ =>
      ((contDiffOn_euclidean.mp (smooth_coord hS hf.contDiffOn i)) (k, β)).smul
        (smooth_row (hsD k β) i)
  have hflux : EqOn W (P - Q + R) S := fun x hx =>
    expansion_flux A H U ε u u₀ f x (diffAt_on hS hx hsuS) (diffAt_on hS hx hs₀S)
      (diffAt_on hS hx hf.contDiffOn) (fun k β => diffAt_on hS hx (hsUS k β))
  refine ⟨⟨S, hS, hΩS, hsw⟩, ⟨S, hS, hΩS, hsG⟩, ⟨S, hS, hΩS, hsSource⟩,
    ?_, ?_, ?_⟩
  · intro x hx
    have hxS := hΩS (subset_closure hx)
    have hP : fluxDiv P x = -F x := by
      rw [← hu.2.1 hx, op_eq_div, neg_neg]
    have hQ : fluxDiv Q x = -F x := by
      rw [← hu₀.2.1 hx, op_eq_div, neg_neg]
    have hD (k : Fin d) (β : Fin m) : fluxDiv (D k β) x = 0 := by
      change fluxDiv (actOnGradient a (gradVec (U k β)) - affineFlux H k β) x = 0
      have hsAffine : ContDiffOn ℝ ∞ (affineFlux H k β) S := contDiffOn_const
      rw [fluxDiv_sub (P := actOnGradient a (gradVec (U k β))) (Q := affineFlux H k β)
        hS (smooth_act hsa (smooth_grad hS (hsUS k β))) hsAffine hxS]
      rw [show fluxDiv (affineFlux H k β) = 0 from div_const, Pi.zero_apply, sub_zero]
      have he := (hU k β).2.1 hx
      rw [op_eq_div, Pi.zero_apply, neg_eq_zero] at he
      exact he
    change -fluxDiv W x = bdryResidualSource A H ε U f x - fluxDiv G x
    rw [div_congr hS hflux hxS, fluxDiv_add (P := P - Q) hS (hsP.sub hsQ) hsR hxS,
      fluxDiv_sub hS hsP hsQ hxS, hP, hQ, sub_self, zero_add]
    rw [show R = G - bdryApply D f from rfl,
      fluxDiv_sub hS hsG (smooth_apply hsD hf.contDiffOn) hxS,
      fluxDiv_apply hS hxS hsD hf.contDiffOn hD]
    change -(_ - bdryResidualSource A H ε U f x) = _
    exact neg_sub _ _
  · cases bc with
    | dirichlet =>
      intro x hx
      have hK (k : Fin d) (β : Fin m) : bdryShift U k β x = 0 := by
        change U k β x - affine k β x = 0
        rw [(hU k β).2.2.1 hx, sub_self]
      change u x - u₀ x - bdryApply (bdryShift U) f x = 0
      simp [hu.2.2.1 hx, hu₀.2.2.1 hx, bdryApply, hK]
    | conormal =>
      intro x hx
      let N := normalMap (m := m) (Ω.normal x)
      have hn (B : Coeff d m) (v : Field d m) :
          N (actOnGradient B (gradVec v) x) = conormal B (Ω.normal x) v x := by
        rw [normalMap_apply]
        rfl
      have hp₀ : N (P x) = 0 := (hn a u).trans (hu.2.2.1 x hx)
      have hq₀ : N (Q x) = 0 := (hn (fun _ => H) u₀).trans (hu₀.2.2.1 x hx)
      have hb₀ (k : Fin d) (β : Fin m) : N (D k β x) = 0 := by
        change N (actOnGradient a (gradVec (U k β)) x - affineFlux H k β x) = 0
        rw [map_sub, hn, ← normal_eq]
        exact sub_eq_zero.mpr ((hU k β).2.2.1 x hx)
      have hbf : N (bdryApply D f x) = 0 := by
        simp [bdryApply, map_sum, map_smul, hb₀]
      change conormal a (Ω.normal x) w x = normalFlux Ω.normal G x
      rw [← hn, normal_eq]
      change N (W x) = N (G x)
      rw [hflux (hΩS (frontier_subset_closure hx))]
      change N (P x - Q x + (G x - bdryApply D f x)) = N (G x)
      simp [hp₀, hq₀, hbf]
  · intro v hv ht
    obtain ⟨V, hV, hΩV, hsv⟩ := hv
    have hc : SmoothCoeffNear (closure Ω.interior) a := fun i j α β =>
      ⟨univ, isOpen_univ, subset_univ _, (ha i j α β).contDiffOn⟩
    let lhs := gradientPair a (gradVec w) (gradVec v)
    let rhs := fun x => inner ℝ (R x) (gradVec v x)
    let p := gradientPair a (gradVec u) (gradVec v)
    let q := gradientPair (fun _ => H) (gradVec u₀) (gradVec v)
    have hgV := (smooth_grad hV hsv).continuousOn.mono hΩV
    have hpair {Z : FluxField d m} (hZ : ContDiffOn ℝ ∞ Z S) :
        Integrable (fun x => inner ℝ (Z x) (gradVec v x)) (bulk Ω) :=
      bulk_integrable ((hZ.continuousOn.mono hΩS).inner hgV)
    have hpI : Integrable p (bulk Ω) := hpair hsP
    have hqI : Integrable q (bulk Ω) := hpair hsQ
    have hrI : Integrable rhs (bulk Ω) := hpair hsR
    have hEq : lhs =ᵐ[bulk Ω] fun x => p x - q x + rhs x :=
      (ae_restrict_mem (open_domain Ω).measurableSet).mono fun x hx => by
        change inner ℝ (W x) _ = inner ℝ (P x) _ - inner ℝ (Q x) _ + _
        simpa only [Pi.add_apply, Pi.sub_apply, inner_add_left, inner_sub_left] using
          congrArg (fun z => inner ℝ z (gradVec v x)) (hflux (hΩS (subset_closure hx)))
    refine ⟨((hpI.sub hqI).add hrI).congr hEq.symm, hrI, ?_⟩
    change (∫ x, lhs x ∂bulk Ω) = ∫ x, rhs x ∂bulk Ω
    rw [integral_congr_ae hEq]
    change (∫ x, (p - q) x + rhs x ∂bulk Ω) = _
    rw [integral_add (hpI.sub hqI) hrI]
    change (∫ x, p x - q x ∂bulk Ω) + (∫ x, rhs x ∂bulk Ω) = _
    rw [integral_sub hpI hqI]
    have hgreenP : (∫ x, p x ∂bulk Ω) = ∫ x, inner ℝ (F x) (v x) ∂bulk Ω :=
      green_homogeneous hd hc hu ⟨V, hV, hΩV, hsv⟩ ht
    have hgreenQ : (∫ x, q x ∂bulk Ω) = ∫ x, inner ℝ (F x) (v x) ∂bulk Ω :=
      green_homogeneous hd (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩)
        hu₀ ⟨V, hV, hΩV, hsv⟩ ht
    rw [hgreenP, hgreenQ, sub_self, zero_add]

end BoundaryLayers
