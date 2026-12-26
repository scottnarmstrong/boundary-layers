/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherResidual
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The second-order flux identity of SZ16 L3537–3614 and L3732–3738. -/

open MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

namespace HigherIdentity

public theorem derivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {u : Point d → E}
    (hu : ContDiffOn ℝ ∞ u U) (i : Fin d) : ContDiffOn ℝ ∞ (derivCoord i u) U :=
  (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {v : Point d → E}
    (hv : ContDiffOn ℝ ∞ v U) {x : Point d} (hx : x ∈ U) (i j : Fin d) :
    derivCoord i (derivCoord j v) x = derivCoord j (derivCoord i v) x := by
  have hvx := hv.contDiffAt (hU.mem_nhds hx)
  have hh := hvx.isSymmSndFDerivAt (by simp)
  have heq (k l : Fin d) : derivCoord k (derivCoord l v) x =
      fderiv ℝ (fderiv ℝ v) x (basis k) (basis l) := by
    let L := ContinuousLinearMap.apply ℝ E (basis l)
    have hfd : DifferentiableAt ℝ (fderiv ℝ v) x :=
      (hv.fderiv_of_isOpen hU (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableOn
        (by simp) |>.differentiableAt (hU.mem_nhds hx)
    change fderiv ℝ (L ∘ fderiv ℝ v) x (basis k) = _
    rw [(L.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    rfl
  rw [heq, heq]
  exact hh _ _

private theorem skewDiv {U : Set (Point d)} (hU : IsOpen U)
    {P : Fin d → Fin d → Field d m} (hP : ∀ k i, ContDiffOn ℝ ∞ (P k i) U)
    (hskew : ∀ k i, P k i = -P i k) {x : Point d} (hx : x ∈ U) :
    ∑ i, derivCoord i (fun y => ∑ k, derivCoord k (P k i) y) x = 0 := by
  have hs (i : Fin d) : derivCoord i (fun y => ∑ k, derivCoord k (P k i) y) x =
      ∑ k, derivCoord i (derivCoord k (P k i)) x := by
    have h (k : Fin d) := ((derivOn hU (hP k i) k).differentiableOn
      (by simp)).differentiableAt (hU.mem_nhds hx)
    change fderiv ℝ (fun y => ∑ k, derivCoord k (P k i) y) x (basis i) = _
    rw [fderiv_fun_sum (fun k _ => h k)]
    change _ = ∑ k, fderiv ℝ (derivCoord k (P k i)) x (basis i)
    simp
  simp_rw [hs]
  let s := ∑ i, ∑ k, derivCoord i (derivCoord k (P k i)) x
  change s = 0
  have heq : s = -s := by
    calc
      s = ∑ k, ∑ i, derivCoord i (derivCoord k (P k i)) x := Finset.sum_comm
      _ = -s := by
        simp only [s, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mixed hU (hP k i) hx, hskew k i]
        have hn : derivCoord i (-P i k) = -derivCoord i (P i k) := by
          funext y
          simp [derivCoord, fderiv_neg]
        rw [hn]
        simp [derivCoord, fderiv_neg]
  have hh : (2 : ℝ) • s = 0 := by rw [two_smul, ← sub_neg_eq_add, ← heq, sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

public theorem projFDeriv {ι : Type*} [Fintype ι] {v : Point d → Vec ι}
    {x : Point d} (hv : DifferentiableAt ℝ v x) (a : Point d) (j : ι) :
    fderiv ℝ (fun y => v y j) x a = fderiv ℝ v x a j :=
  by
    let L : Vec ι →L[ℝ] ℝ := EuclideanSpace.proj j
    change fderiv ℝ (L ∘ v) x a = L (fderiv ℝ v x a)
    rw [(L.hasFDerivAt.comp x hv.hasFDerivAt).fderiv]
    rfl

private theorem vectorAt {ι : Type*} [Fintype ι] {v : Point d → Vec ι} {x : Point d}
    (hv : ∀ j, DifferentiableAt ℝ (fun y => v y j) x) : DifferentiableAt ℝ v x := by
  change DifferentiableAt ℝ
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm ∘
      fun y j => v y j) x
  exact (ContinuousLinearEquiv.differentiableAt _).comp x (differentiableAt_pi.2 hv)

private theorem derivSum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Point d → E} {x : Point d} (hf : ∀ k, DifferentiableAt ℝ (f k) x)
    (j : Fin d) : derivCoord j (fun y => ∑ k, f k y) x = ∑ k, derivCoord j (f k) x := by
  unfold derivCoord
  rw [fderiv_fun_sum (fun k _ => hf k)]
  simp

private theorem derivProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Point d → ℝ} {v : Point d → E} {x : Point d}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) (j : Fin d) :
    derivCoord j (fun y => a y • v y) x =
      a x • derivCoord j v x + derivCoord j a x • v x := by
  unfold derivCoord
  rw [fderiv_fun_smul ha hv]
  rfl

private theorem derivPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Point d → E} (hv : ContDiff ℝ ∞ v) {ε : ℝ} (hε : 0 < ε) (j : Fin d) (x : Point d) :
    derivCoord j (fun y => v (ε⁻¹ • y)) x = ε⁻¹ • derivCoord j v (ε⁻¹ • x) := by
  simpa only [zero_add, List.length_cons, List.length_nil, Nat.zero_add, pow_one, cellDerivs]
    using (CellRescale.proof d v hv ε 0 hε).2.1 [j] x

private theorem derivAffine (j k : Fin d) (β : Fin m) (x : Point d) :
    derivCoord j (affine k β) x = basis j k • basis β := by
  exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis j))
    (((EuclideanSpace.proj k).hasFDerivAt.smul_const (basis β)).fderiv)

private theorem skewNormal {P : Fin d → Fin d → Field d m} (Ω : Domain d)
    (p : Point d → Vec (NeumannIndex d m)) {x : Point d}
    (hP : ∀ k i, DifferentiableAt ℝ (P k i) x) (hskew : ∀ k i, P k i = -P i k)
    (hp : ∀ i k α y, p y (i, k, α) = -(1 / 2 : ℝ) * P k i y α) :
    TangentialDatum Ω p x = -∑ i, Ω.normal x i • ∑ k, derivCoord k (P k i) x := by
  have hs (i k : Fin d) : derivCoord i (P k i) x = -derivCoord i (P i k) x := by
    rw [hskew k i]
    simp [derivCoord, fderiv_neg]
  have hp' : DifferentiableAt ℝ p x := vectorAt (by
    rintro ⟨i, k, α⟩
    simp_rw [hp]
    exact ((EuclideanSpace.proj α).differentiableAt.comp x (hP k i)).const_mul _)
  ext α
  change (∑ i, ∑ k, fderiv ℝ p x (tangent (Ω.normal x) i k) (i, k, α)) =
    (-∑ i, Ω.normal x i • ∑ k, derivCoord k (P k i) x) α
  have hterm (i k : Fin d) :
      fderiv ℝ p x (tangent (Ω.normal x) i k) (i, k, α) =
        -(1 / 2 : ℝ) * (Ω.normal x i * derivCoord k (P k i) x α +
          Ω.normal x k * derivCoord i (P i k) x α) := by
    rw [← projFDeriv hp']
    simp_rw [hp]
    have hd : DifferentiableAt ℝ (fun y => P k i y α) x :=
      ((EuclideanSpace.proj α : Value m →L[ℝ] ℝ).differentiableAt).comp x (hP k i)
    rw [fderiv_const_mul hd]
    rw [smul_apply, projFDeriv (hP k i)]
    simp only [tangent, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change _ * (_ * derivCoord k (P k i) x α - _ * derivCoord i (P k i) x α) = _
    rw [hs i k]
    simp
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  have hswap : (∑ i, ∑ k, Ω.normal x k * derivCoord i (P i k) x α) =
      ∑ i, ∑ k, Ω.normal x i * derivCoord k (P k i) x α := Finset.sum_comm
  rw [hswap]
  have hsum (v : Fin d → Value m) : (∑ i, v i) α = ∑ i, v i α :=
    map_sum (EuclideanSpace.proj α) v Finset.univ
  simp only [PiLp.neg_apply, hsum, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

public theorem coordSum {ι κ : Type*} [Fintype ι] [Fintype κ] (v : κ → Vec ι) (α : ι) :
    (∑ k, v k) α = ∑ k, v k α :=
  map_sum (EuclideanSpace.proj α) v Finset.univ

@[expose] public def contract (B : Tensor d m) (i : Fin d) : (Fin d → Value m) →ₗ[ℝ] Value m where
  toFun p := vec fun α => ∑ j, ∑ β, B i j α β * p j β
  map_add' p q := by
    ext α
    simp [vec, mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    ext α
    simp [vec, Finset.mul_sum, mul_left_comm]

private theorem contractSingle (B : Tensor d m) (i l : Fin d) (v : Value m) :
    contract B i (fun j => if j = l then v else 0) =
      vec fun α => ∑ β, B i l α β * v β := by
  ext α
  change (∑ j, ∑ β, B i j α β * (if j = l then v else 0) β) = _
  simp only [apply_ite (fun z : Value m => z _), PiLp.zero_apply, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem gradBasis (v : Value m) : ∑ β : Fin m, v β • basis β = v := by
  ext α
  simp [coordSum, basis, mul_ite]

public theorem diffOnAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {v : Point d → E} (hv : ContDiffOn ℝ ∞ v U)
    {x : Point d} (hx : x ∈ U) : DifferentiableAt ℝ v x :=
  (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

public theorem coordOn {U : Set (Point d)} {v : Field d m} (hv : ContDiffOn ℝ ∞ v U)
    (β : Fin m) : ContDiffOn ℝ ∞ (fun x => v x β) U :=
  (EuclideanSpace.proj β : Value m →L[ℝ] ℝ).contDiff.comp_contDiffOn hv

public theorem smoothPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Point d → E} (hv : ContDiff ℝ ∞ v) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x => v (ε⁻¹ • x)) :=
  hv.comp (contDiff_id.const_smul ε⁻¹)

public theorem phaseCombination {ι : Type*} [Fintype ι] {U : Set (Point d)} (hU : IsOpen U)
    {a : ι → Point d → ℝ} (ha : ∀ k, ContDiffOn ℝ ∞ (a k) U)
    {v : ι → Field d m} (hv : ∀ k, ContDiff ℝ ∞ (v k))
    {x : Point d} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    ε • derivCoord j (fun y => ∑ k, a k y • v k (ε⁻¹ • y)) x =
      (∑ k, a k x • derivCoord j (v k) (ε⁻¹ • x)) +
      ε • ∑ k, derivCoord j (a k) x • v k (ε⁻¹ • x) := by
  have hfast (k : ι) := (smoothPhase (hv k) ε).differentiable (by simp) x
  have hslow (k : ι) := diffOnAt hU (ha k) hx
  rw [derivSum (f := fun k y => a k y • v k (ε⁻¹ • y))
    (fun k => (hslow k).smul (hfast k))]
  simp_rw [derivProduct (hslow _) (hfast _), derivPhase (hv _) hε,
    Finset.sum_add_distrib, smul_add]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul]
  rw [mul_left_comm ε (a k x), mul_inv_cancel₀ hε.ne', mul_one]

private theorem firstFlux {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hχ : ∀ l β, ContDiff ℝ ∞ (χ l β)) {u : Field d m} (hu : ContDiffOn ℝ ∞ u U)
    {x : Point d} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    flux (oscillating A ε) u i x +
      ε • flux (oscillating A ε) (firstOrderTerm χ ε u) i x =
      flux (fun _ => H) u i x +
      (∑ l, ∑ β, derivCoord l u x β • fluxDefect A H χ i l β (ε⁻¹ • x)) +
      ε • ∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β •
        secondFlux A χ i k l β (ε⁻¹ • x) := by
  let y := ε⁻¹ • x
  let C := contract (A y) i
  let X (l : Fin d) (β : Fin m) := fun t => derivCoord l u t β
  let D (j : Fin d) (l : Fin d) (β : Fin m) := derivCoord j (derivCoord l u) x β
  have hs (l : Fin d) (β : Fin m) := coordOn (derivOn hU hu l) β
  have hD (j l : Fin d) (β : Fin m) : derivCoord j (X l β) x = D j l β :=
    projFDeriv (diffOnAt hU (derivOn hU hu l) hx) (basis j) β
  have hfirst (j : Fin d) :
      ε • derivCoord j (firstOrderTerm χ ε u) x =
        (∑ l, ∑ β, X l β x • derivCoord j (χ l β) y) +
        ε • ∑ l, ∑ β, D j l β • χ l β y := by
    have hh := phaseCombination hU (a := fun p : Fin d × Fin m => X p.1 p.2)
      (fun p => hs p.1 p.2) (fun p => hχ p.1 p.2) hx hε j
    simp only [Fintype.sum_prod_type, hD] at hh
    exact hh
  have hgrad (j : Fin d) :
      derivCoord j u x = ∑ l, ∑ β, X l β x • derivCoord j (affine l β) y := by
    have hδ (l : Fin d) : basis j l = if l = j then 1 else 0 := by
      simp [basis]
    simp [derivAffine, hδ, smul_ite, X, gradBasis]
  have hslow :
      (fun j => ∑ l, ∑ β, D j l β • χ l β y) =
        ∑ k, ∑ l, ∑ β, D k l β • (fun j => if j = l then χ k β y else 0) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => by
      rw [show D j l β = D l j β from congrArg (fun v : Value m => v β) (mixed hU hu hx j l)]
  have hlead :
      (fun j => derivCoord j u x + ∑ l, ∑ β, X l β x • derivCoord j (χ l β) y) =
        ∑ l, ∑ β, X l β x • (fun j => derivCoord j (fun t => affine l β t + χ l β t) y) := by
    funext j
    rw [hgrad]
    simp only [Finset.sum_apply, Pi.smul_apply]
    have ha (l : Fin d) (β : Fin m) : DifferentiableAt ℝ (affine l β) y :=
      ((EuclideanSpace.proj l : Point d →L[ℝ] ℝ).hasFDerivAt.smul_const (basis β)).differentiableAt
    simp_rw [derivCoord, fderiv_fun_add (ha _ _) ((hχ _ _).differentiable (by simp) y),
      add_apply, smul_add, Finset.sum_add_distrib]
  have hc (l : Fin d) (β : Fin m) :
      C (fun j => derivCoord j (fun t => affine l β t + χ l β t) y) =
        fluxDefect A H χ i l β y + vec (fun α => H i l α β) := by
    change flux A (fun t => affine l β t + χ l β t) i y = _
    simp [fluxDefect]
  have heff : (∑ l, ∑ β, X l β x • vec (fun α => H i l α β)) =
      flux (fun _ => H) u i x := by
    ext α
    simp [coordSum, vec, flux, X, mul_comm]
  change C (fun j => derivCoord j u x) +
    ε • C (fun j => derivCoord j (firstOrderTerm χ ε u) x) = _
  rw [← map_smul, ← map_add]
  have hsum :
      (fun j => derivCoord j u x) + ε • (fun j => derivCoord j (firstOrderTerm χ ε u) x) =
        (fun j => derivCoord j u x + ∑ l, ∑ β, X l β x • derivCoord j (χ l β) y) +
          ε • (fun j => ∑ l, ∑ β, D j l β • χ l β y) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, hfirst, add_assoc]
  rw [hsum, hlead, hslow]
  simp only [map_add, map_smul, map_sum]
  simp only [hc, smul_add, Finset.sum_add_distrib, heff]
  simp only [C, contractSingle]
  change _ = flux (fun _ => H) u i x + (∑ l, ∑ β, X l β x • _) +
    ε • ∑ k, ∑ l, ∑ β, D k l β • secondFlux A χ i k l β y
  rw [add_comm (∑ l, ∑ β, X l β x • fluxDefect A H χ i l β y)]
  rfl

private theorem secondTermFlux {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} {ψ : SecondCorrector d m} (hψ : ∀ k l β, ContDiff ℝ ∞ (ψ k l β))
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U)
    {x : Point d} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    ε ^ 2 • flux (oscillating A ε) (rateSecondOrderTerm ψ ε u) i x =
      (ε • ∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β •
        flux A (ψ k l β) i (ε⁻¹ • x)) +
      ε ^ 2 • fluxRow (rateHigherLastFlux A ψ ε u) i x := by
  let y := ε⁻¹ • x
  let C := contract (A y) i
  let X (k l : Fin d) (β : Fin m) := fun t => derivCoord k (derivCoord l u) t β
  let D (j k l : Fin d) (β : Fin m) := derivCoord j (derivCoord k (derivCoord l u)) x β
  have hs (k l : Fin d) := derivOn hU (derivOn hU hu l) k
  have hD (j k l : Fin d) (β : Fin m) : derivCoord j (X k l β) x = D j k l β :=
    projFDeriv (diffOnAt hU (hs k l) hx) (basis j) β
  have hsecond (j : Fin d) :
      ε • derivCoord j (rateSecondOrderTerm ψ ε u) x =
        (∑ k, ∑ l, ∑ β, X k l β x • derivCoord j (ψ k l β) y) +
        ε • ∑ k, ∑ l, ∑ β, D j k l β • ψ k l β y := by
    have hh := phaseCombination hU
      (a := fun p : Fin d × Fin d × Fin m => X p.1 p.2.1 p.2.2)
      (fun p => coordOn (hs p.1 p.2.1) p.2.2) (fun p => hψ p.1 p.2.1 p.2.2) hx hε j
    simp only [Fintype.sum_prod_type, hD] at hh
    exact hh
  have hlast : C (fun j => ∑ k, ∑ l, ∑ β, D j k l β • ψ k l β y) =
      fluxRow (rateHigherLastFlux A ψ ε u) i x := by
    ext α
    change (∑ j, ∑ γ, A y i j α γ * (∑ k, ∑ l, ∑ β, D j k l β • ψ k l β y) γ) =
      ∑ j, ∑ k, ∑ l, ∑ γ, ∑ β, A y i j α γ * ψ k l β y γ * D j k l β
    simp only [coordSum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun β _ => by ring
  have hh :
      ε • (fun j => derivCoord j (rateSecondOrderTerm ψ ε u) x) =
        (∑ k, ∑ l, ∑ β, X k l β x • (fun j => derivCoord j (ψ k l β) y)) +
        ε • (fun j => ∑ k, ∑ l, ∑ β, D j k l β • ψ k l β y) := by
    funext j
    simpa only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply] using hsecond j
  change ε ^ 2 • C (fun j => derivCoord j (rateSecondOrderTerm ψ ε u) x) = _
  rw [pow_two, ← smul_smul, ← map_smul, hh, map_add, map_smul, hlast, smul_add, smul_smul,
    ← pow_two]
  simp only [map_sum, map_smul]
  rfl

private def skewProduct (Φ : FluxPotential d m) (ε : ℝ) (u : Field d m)
    (k i : Fin d) : Field d m :=
  fun x => ∑ l, ∑ β, derivCoord l u x β • Φ k i l β (ε⁻¹ • x)

private theorem skewProductOn {U : Set (Point d)} (hU : IsOpen U)
    {Φ : FluxPotential d m} (hΦ : ∀ k i l β, ContDiff ℝ ∞ (Φ k i l β))
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) (ε : ℝ) (k i : Fin d) :
    ContDiffOn ℝ ∞ (skewProduct Φ ε u k i) U := by
  unfold skewProduct
  exact ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
    (coordOn (derivOn hU hu l) β).smul (smoothPhase (hΦ k i l β) ε).contDiffOn

private theorem skewProduct_antisymm {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ) (ε : ℝ) (u : Field d m)
    (k i : Fin d) : skewProduct Φ ε u k i = -skewProduct Φ ε u i k := by
  funext x
  change (∑ l, ∑ β, derivCoord l u x β • Φ k i l β (ε⁻¹ • x)) =
    -(∑ l, ∑ β, derivCoord l u x β • Φ i k l β (ε⁻¹ • x))
  simp only [← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ =>
    congrArg (fun v : Value m => derivCoord l u x β • v)
      (congrFun (hΦ.1 k i l β).2.2.2.2 (ε⁻¹ • x))

private theorem skewProductFlux {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) {x : Point d} (hx : x ∈ U)
    {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    ε • ∑ k, derivCoord k (skewProduct Φ ε u k i) x =
      (∑ l, ∑ β, derivCoord l u x β • fluxDefect A H χ i l β (ε⁻¹ • x)) +
      ε • ∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • Φ k i l β (ε⁻¹ • x) := by
  let X (l : Fin d) (β : Fin m) := fun t => derivCoord l u t β
  have hs (l : Fin d) := derivOn hU hu l
  have hD (k l : Fin d) (β : Fin m) : derivCoord k (X l β) x =
      derivCoord k (derivCoord l u) x β :=
    projFDeriv (diffOnAt hU (hs l) hx) (basis k) β
  have hterm (k : Fin d) :
      ε • derivCoord k (skewProduct Φ ε u k i) x =
        (∑ l, ∑ β, X l β x • derivCoord k (Φ k i l β) (ε⁻¹ • x)) +
        ε • ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • Φ k i l β (ε⁻¹ • x) := by
    have hh := phaseCombination hU (a := fun p : Fin d × Fin m => X p.1 p.2)
      (fun p => coordOn (hs p.1) p.2) (fun p => (hΦ.1 k i p.1 p.2).1) hx hε k
    simp only [Fintype.sum_prod_type, hD] at hh
    exact hh
  rw [Finset.smul_sum]
  simp only [hterm, Finset.sum_add_distrib]
  rw [← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => by rw [← Finset.smul_sum, hΦ.2]

public theorem smoothCoord {U : Set (Point d)} {A : Coeff d m}
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) (hU : IsOpen U) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux A u i) U := by
  apply contDiffOn_euclidean.2
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hA i j α β).mul (coordOn (derivOn hU hu j) β)

end HigherIdentity

open HigherIdentity

/-- The three fluxes of the higher-order decomposition are smooth on the
neighborhood of the slow field. SZ16 L3547–3567 and L3611–3613. -/
public theorem rateHigherFluxesSmoothOn {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    {ψ : SecondCorrector d m} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hΦ : HasFluxPotential A H χ Φ) (hψ : HasSecondCorrectors A H χ ψ)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) (ε : ℝ) :
    ContDiffOn ℝ ∞ (rateHigherMeanFlux A χ Φ ψ u) U ∧
    ContDiffOn ℝ ∞ (rateHigherOscFlux A χ Φ ψ ε u) U ∧
    ContDiffOn ℝ ∞ (rateHigherLastFlux A ψ ε u) U := by
  have hD (k l : Fin d) := derivOn hU (derivOn hU hu l) k
  have hthird (k i l : Fin d) (α β : Fin m) :
      ContDiff ℝ ∞ (thirdOrderIntegrand A χ Φ ψ k i l α β) := by
    rw [← contDiffOn_univ]
    have hf : ContDiffOn ℝ ∞ (flux A (ψ k l β) i) univ :=
      smoothCoord (fun i j α β => (hA.2 i j α β).contDiffOn)
        (hψ k l β).1.contDiffOn isOpen_univ i
    have hs : ContDiffOn ℝ ∞ (fun x => secondFlux A χ i k l β x α) univ := by
      change ContDiffOn ℝ ∞ (fun x => ∑ γ, A x i l α γ * χ k β x γ) univ
      exact ContDiffOn.sum fun γ _ =>
        ((hA.2 i l α γ).contDiffOn).mul (coordOn (hχ k β).1.contDiffOn γ)
    exact ((coordOn (hΦ.1 k i l β).1.contDiffOn α).sub hs).sub (coordOn hf α)
  refine ⟨contDiffOn_euclidean.2 ?_, contDiffOn_euclidean.2 ?_, contDiffOn_euclidean.2 ?_⟩
  · rintro ⟨i, α⟩
    change ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ l, ∑ β,
      thirdOrderCoefficient A χ Φ ψ k i l α β * derivCoord k (derivCoord l u) x β) U
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      contDiffOn_const.mul (coordOn (hD k l) β)
  · rintro ⟨i, α⟩
    change ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ l, ∑ β,
      (thirdOrderIntegrand A χ Φ ψ k i l α β (ε⁻¹ • x) -
        thirdOrderCoefficient A χ Φ ψ k i l α β) * derivCoord k (derivCoord l u) x β) U
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (((smoothPhase (hthird k i l α β) ε).contDiffOn).sub contDiffOn_const).mul
        (coordOn (hD k l) β)
  · rintro ⟨i, α⟩
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ k, ∑ l, ∑ γ, ∑ β,
      A (ε⁻¹ • x) i j α γ * ψ k l β (ε⁻¹ • x) γ *
        derivCoord j (derivCoord k (derivCoord l u)) x β) U
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ContDiffOn.sum fun γ _ => ContDiffOn.sum fun β _ =>
        (((smoothPhase (hA.2 i j α γ) ε).contDiffOn).mul
          (coordOn (smoothPhase (hψ k l β).1 ε).contDiffOn γ)).mul
            (coordOn (derivOn hU (hD k l) j) β)

private theorem fluxCombineRows (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (ε : ℝ) (u : Field d m) (i : Fin d) (x : Point d) :
    fluxRow (ε • rateHigherMeanFlux A χ Φ ψ u +
      ε • rateHigherOscFlux A χ Φ ψ ε u - ε ^ 2 • rateHigherLastFlux A ψ ε u) i x =
      ε • ((∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • Φ k i l β (ε⁻¹ • x)) -
        (∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • secondFlux A χ i k l β (ε⁻¹ • x)) -
        (∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • flux A (ψ k l β) i (ε⁻¹ • x))) -
      ε ^ 2 • fluxRow (rateHigherLastFlux A ψ ε u) i x := by
  ext α
  change ε * (∑ k, ∑ l, ∑ β, thirdOrderCoefficient A χ Φ ψ k i l α β *
      derivCoord k (derivCoord l u) x β) +
    ε * (∑ k, ∑ l, ∑ β, (thirdOrderIntegrand A χ Φ ψ k i l α β (ε⁻¹ • x) -
      thirdOrderCoefficient A χ Φ ψ k i l α β) * derivCoord k (derivCoord l u) x β) -
    ε ^ 2 * fluxRow (rateHigherLastFlux A ψ ε u) i x α = _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coordSum]
  rw [← mul_add]
  congr 2
  simp only [thirdOrderIntegrand, sub_mul, Finset.sum_sub_distrib]
  have hs (f : Fin d → Fin d → Fin m → ℝ) :
      (∑ k, ∑ l, ∑ β, f k l β * derivCoord k (derivCoord l u) x β) =
        ∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β * f k l β := by
    simp only [mul_comm]
  rw [hs (fun k l β => Φ k i l β (ε⁻¹ • x) α),
    hs (fun k l β => secondFlux A χ i k l β (ε⁻¹ • x) α),
    hs (fun k l β => flux A (ψ k l β) i (ε⁻¹ • x) α)]
  abel

namespace HigherIdentity

public theorem rowOn {U : Set (Point d)} {G : FluxField d m}
    (hG : ContDiffOn ℝ ∞ G U) (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow G i) U := by
  apply contDiffOn_euclidean.2
  intro α
  exact contDiffOn_euclidean.1 hG (i, α)

private theorem derivSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Point d → E} {x : Point d} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (j : Fin d) :
    derivCoord j (fun y => u y - v y) x = derivCoord j u x - derivCoord j v x := by
  simp only [derivCoord, fderiv_fun_sub hu hv, sub_apply]

public theorem derivAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Point d → E} {x : Point d} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (j : Fin d) :
    derivCoord j (fun y => u y + v y) x = derivCoord j u x + derivCoord j v x := by
  simp only [derivCoord, fderiv_fun_add hu hv, add_apply]

public theorem derivScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} {x : Point d} (hu : DifferentiableAt ℝ u x) (c : ℝ) (j : Fin d) :
    derivCoord j (fun y => c • u y) x = c • derivCoord j u x := by
  simp only [derivCoord, fderiv_fun_const_smul hu, smul_apply]

end HigherIdentity

/-- The bulk and surface equations for the second-order residual.
SZ16 L3537–3614 and L3732–3738. -/
public theorem RateHigherResidual.proof : RateHigherResidual.Stmt := by
  intro d m Ω A H χ Φ ψ _ hA hχ hΦ hψ ε hε F g u u₀ hu hu₀
  dsimp only
  obtain ⟨V, hV, hKV, huV⟩ := hu.1
  obtain ⟨W, hW, hKW, huW⟩ := hu₀.1
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hW
  have hKU : closure Ω.interior ⊆ U := subset_inter hKV hKW
  have hus : ContDiffOn ℝ ∞ u U := huV.mono inter_subset_left
  have h₀s : ContDiffOn ℝ ∞ u₀ U := huW.mono inter_subset_right
  let p := firstOrderTerm χ ε u₀
  let q := rateSecondOrderTerm ψ ε u₀
  let w := fun x => u x - u₀ x - ε • p x - ε ^ 2 • q x
  let G := ε • rateHigherMeanFlux A χ Φ ψ u₀ + ε • rateHigherOscFlux A χ Φ ψ ε u₀ -
    ε ^ 2 • rateHigherLastFlux A ψ ε u₀
  let P := skewProduct Φ ε u₀
  have hp : ContDiffOn ℝ ∞ p U := by
    unfold p firstOrderTerm
    exact ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU h₀s l) β).smul (smoothPhase (hχ l β).1 ε).contDiffOn
  have hq : ContDiffOn ℝ ∞ q U := by
    unfold q rateSecondOrderTerm
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU (derivOn hU h₀s l) k) β).smul
        (smoothPhase (hψ k l β).1 ε).contDiffOn
  have hw : ContDiffOn ℝ ∞ w U :=
    ((hus.sub h₀s).sub (hp.const_smul ε)).sub (hq.const_smul (ε ^ 2))
  obtain ⟨hG₁, hG₂, hG₃⟩ := rateHigherFluxesSmoothOn hU hA hχ hΦ hψ h₀s ε
  have hG : ContDiffOn ℝ ∞ G U :=
    ((hG₁.const_smul ε).add (hG₂.const_smul ε)).sub (hG₃.const_smul (ε ^ 2))
  have hP (k i : Fin d) : ContDiffOn ℝ ∞ (P k i) U :=
    skewProductOn hU (fun k i l β => (hΦ.1 k i l β).1) h₀s ε k i
  have hskew (k i : Fin d) : P k i = -P i k := skewProduct_antisymm hΦ ε u₀ k i
  let B := oscillating A ε
  have hflux (i : Fin d) :
      EqOn (flux B w i) (fun x => flux B u i x - flux (fun _ => H) u₀ i x -
        ε • (∑ k, derivCoord k (P k i) x) + fluxRow G i x) U := by
    intro x hx
    have hgrad (j : Fin d) : derivCoord j w x = derivCoord j u x - derivCoord j u₀ x -
        ε • derivCoord j p x - ε ^ 2 • derivCoord j q x := by
      simp only [w, derivSub (diffOnAt hU ((hus.sub h₀s).sub (hp.const_smul ε)) hx)
        (diffOnAt hU (hq.const_smul (ε ^ 2)) hx),
        derivSub (diffOnAt hU (hus.sub h₀s) hx) (diffOnAt hU (hp.const_smul ε) hx),
        derivSub (diffOnAt hU hus hx) (diffOnAt hU h₀s hx),
        derivScale (diffOnAt hU hp hx), derivScale (diffOnAt hU hq hx)]
    let C := contract (B x) i
    change C (fun j => derivCoord j w x) = _
    simp only [hgrad]
    change C ((fun j => derivCoord j u x) - (fun j => derivCoord j u₀ x) -
      ε • (fun j => derivCoord j p x) - ε ^ 2 • (fun j => derivCoord j q x)) = _
    simp only [map_sub, map_smul]
    change flux B u i x - flux B u₀ i x - ε • flux B p i x -
      ε ^ 2 • flux B q i x = _
    rw [show flux B u i x - flux B u₀ i x - ε • flux B p i x - ε ^ 2 • flux B q i x =
      flux B u i x - (flux B u₀ i x + ε • flux B p i x) - ε ^ 2 • flux B q i x by abel]
    have hf : flux B u₀ i x + ε • flux B p i x = _ :=
      firstFlux (A := A) (H := H) hU (fun l β => (hχ l β).1) h₀s hx hε i
    have hs : ε ^ 2 • flux B q i x = _ :=
      secondTermFlux (A := A) hU (fun k l β => (hψ k l β).1) h₀s hx hε i
    have ht : ε • ∑ k, derivCoord k (P k i) x = _ :=
      skewProductFlux hU hΦ h₀s hx hε i
    have hg : fluxRow G i x = _ := fluxCombineRows A χ Φ ψ ε u₀ i x
    rw [hf, hs, ht, hg]
    simp only [smul_sub]
    abel
  change SmoothNear (closure Ω.interior) w ∧ Integrable w (bulk Ω) ∧
    SmoothNear (closure Ω.interior) G ∧ _ ∧ _
  refine ⟨⟨U, hU, hKU, hw⟩,
    ((hw.continuousOn.mono hKU).integrableOn_compact Ω.bounded.isCompact_closure).mono_set
      subset_closure, ⟨U, hU, hKU, hG⟩, ?_, ?_⟩
  · intro x hx
    have hxU := hKU (subset_closure hx)
    have hdu (i : Fin d) : ContDiffOn ℝ ∞ (flux B u i) U :=
      smoothCoord (A := B) (fun i j α β => (smoothPhase (hA.2 i j α β) ε).contDiffOn)
        hus hU i
    have hd₀ (i : Fin d) := smoothCoord (A := fun _ => H)
      (fun _ _ _ _ => contDiffOn_const) h₀s hU i
    have hk (i : Fin d) : ContDiffOn ℝ ∞ (fun y => ∑ k, derivCoord k (P k i) y) U :=
      ContDiffOn.sum fun k _ => derivOn hU (hP k i) k
    have hd (i : Fin d) :
        derivCoord i (flux B w i) x = derivCoord i (flux B u i) x -
          derivCoord i (flux (fun _ => H) u₀ i) x -
          ε • derivCoord i (fun y => ∑ k, derivCoord k (P k i) y) x +
          derivCoord i (fluxRow G i) x := by
      have he := (hflux i).eventuallyEq_of_mem (hU.mem_nhds hxU)
      have hde := congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) he.fderiv_eq
      change derivCoord i (flux B w i) x = derivCoord i
        (fun y => flux B u i y - flux (fun _ => H) u₀ i y -
          ε • (∑ k, derivCoord k (P k i) y) + fluxRow G i y) x at hde
      rw [hde]
      rw [derivAdd (diffOnAt hU (((hdu i).sub (hd₀ i)).sub ((hk i).const_smul ε)) hxU)
        (diffOnAt hU (rowOn hG i) hxU) i,
        derivSub (diffOnAt hU ((hdu i).sub (hd₀ i)) hxU)
          (diffOnAt hU ((hk i).const_smul ε) hxU) i,
        derivSub (diffOnAt hU (hdu i) hxU) (diffOnAt hU (hd₀ i) hxU) i,
        derivScale (diffOnAt hU (hk i) hxU) ε i]
    have he : (∑ i, derivCoord i (flux B u i) x) =
        ∑ i, derivCoord i (flux (fun _ => H) u₀ i) x :=
      neg_injective ((hu.2.1 hx).trans (hu₀.2.1 hx).symm)
    change -(∑ i, derivCoord i (flux B w i) x) = -∑ i, derivCoord i (fluxRow G i) x
    simp only [hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      he, sub_self, skewDiv hU hP hskew hxU, smul_zero, zero_add]
  · intro x hx
    have hxU := hKU (frontier_subset_closure hx)
    have he : (∑ i, Ω.normal x i • flux B u i x) =
        ∑ i, Ω.normal x i • flux (fun _ => H) u₀ i x :=
      (hu.2.2.1 x hx).trans (hu₀.2.2.1 x hx).symm
    have hh := skewNormal Ω (diagonalDatum (rateHigherPrimitive Φ u₀) ε)
      (fun k i => diffOnAt hU (hP k i) hxU) hskew (by
        intro i k α y
        simp [diagonalDatum, rateHigherPrimitive, P, skewProduct, vec, coordSum, mul_comm])
    change (∑ i, Ω.normal x i • flux B w i x) =
      ε • (TangentialDatum Ω (diagonalDatum (rateHigherPrimitive Φ u₀) ε) x + 0) +
        ∑ i, Ω.normal x i • fluxRow G i x
    simp only [hflux _ hxU, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hh, add_zero, he, sub_self, zero_sub, smul_neg]
    congr 2
    simp only [smul_comm (Ω.normal x _) ε, ← Finset.smul_sum]

end BoundaryLayers
