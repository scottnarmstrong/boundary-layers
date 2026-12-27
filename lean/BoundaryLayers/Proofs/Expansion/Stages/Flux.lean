/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Stages.Basic

/-! The two identities for the fluxes, from the recursion alone. Expansion paper, (7.4). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Stages

variable {d m : ℕ} {A : Coeff d m} {χ : Corrector d m}

/-- The flux of the affine field plus its corrector. -/
private def column (A : Coeff d m) (χ : Corrector d m) (i : Fin d) (p : Fin d × Fin m) : Field d m :=
  flux A (fun z => affine p.1 p.2 z + χ p.1 p.2 z) i

private def affineMap (k : Fin d) (β : Fin m) : Point d →L[ℝ] Value m :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis β)

private theorem affine_eq (k : Fin d) (β : Fin m) : (affine k β : Field d m) = affineMap k β := rfl

private theorem corrected_smooth (hχ : IsCorrector A χ) (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ fun z => affine k β z + χ k β z := by
  rw [affine_eq]
  exact (affineMap k β).contDiff.add (hχ k β).1

private theorem derivCoord_corrected (hχ : IsCorrector A χ) (k j : Fin d) (β : Fin m) (y : Point d) :
    derivCoord j (fun z => affine k β z + χ k β z) y =
      (if k = j then basis β else 0) + derivCoord j (χ k β) y := by
  have hd : DifferentiableAt ℝ (χ k β) y := (hχ k β).1.contDiffAt.differentiableAt (by simp)
  have ha : HasFDerivAt (affine k β) (affineMap k β) y := (affineMap k β).hasFDerivAt
  unfold derivCoord
  rw [(ha.fun_add hd.hasFDerivAt).fderiv, _root_.add_apply]
  congr 1
  simp [affineMap, basis, PiLp.single_apply]

private theorem column_smooth (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (i : Fin d) (p : Fin d × Fin m) :
    ContDiff ℝ ∞ (column A χ i p) := by
  refine contDiff_euclidean.mpr fun α => ?_
  change ContDiff ℝ ∞ fun y => ∑ j, ∑ β, A y i j α β *
    (fderiv ℝ (fun z => affine p.1 p.2 z + χ p.1 p.2 z) y (basis j)) β
  refine ContDiff.sum fun j _ => ContDiff.sum fun β _ => (hA.2 i j α β).mul ?_
  exact contDiff_euclidean.mp
    (((corrected_smooth hχ p.1 p.2).fderiv_right (by simp)).clm_apply contDiff_const) β

private theorem column_div (hχ : IsCorrector A χ) (p : Fin d × Fin m) (y : Point d) :
    ∑ i, derivCoord i (column A χ i p) y = 0 :=
  neg_eq_zero.1 ((hχ p.1 p.2).2.2.2.2 y)

/-- `A(∇v + ∇_y(χ∇v))` is the combination of the corrected fluxes with the derivatives of `v`. -/
private theorem act_eq_sum (hχ : IsCorrector A χ) (v : Field d m) {x : Point d} (hv : ContDiffAt ℝ ∞ v x)
    (y : Point d) (i : Fin d) :
    act (A y) (fun k => derivCoord k v x + fastD k (firstCell χ v) (x, y)) i =
      ∑ p : Fin d × Fin m, derivCoord p.1 v x p.2 • column A χ i p y := by
  have hsm : ContDiffAt ℝ ∞ (firstCell χ v) (x, y) := by
    unfold firstCell
    refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun β _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun x => derivCoord k v x β) x :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) β).contDiff.contDiffAt.comp x
        ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun z : Point d × Point d => χ k β z.2) (x, y) :=
      ((hχ k β).1.comp contDiff_snd).contDiffAt
    exact (h1.comp (x, y) contDiffAt_fst).smul h2
  have hfast : ∀ j, fastD j (firstCell χ v) (x, y) =
      ∑ p : Fin d × Fin m, derivCoord p.1 v x p.2 • derivCoord j (χ p.1 p.2) y := by
    intro j
    have h1 : fastD j (firstCell χ v) (x, y) = derivCoord j (fun y => firstCell χ v (x, y)) y := by
      unfold fastD derivCoord
      have := (hsm.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
      rw [show (fun y => firstCell χ v (x, y)) = firstCell χ v ∘ Prod.mk x from rfl, this.fderiv]
      rfl
    have h2 : HasFDerivAt (fun y => firstCell χ v (x, y))
        (∑ k, ∑ β, derivCoord k v x β • fderiv ℝ (χ k β) y) y := by
      change HasFDerivAt (fun y => ∑ k, ∑ β, derivCoord k v x β • χ k β y) _ y
      exact HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun β _ =>
        (((hχ k β).1.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fun_const_smul _
    rw [h1, derivCoord, h2.fderiv, Fintype.sum_prod_type]
    simp only [_root_.sum_apply, _root_.smul_apply]
    rfl
  have hslow : ∀ j, derivCoord j v x =
      ∑ p : Fin d × Fin m, derivCoord p.1 v x p.2 • (if p.1 = j then basis p.2 else 0 : Value m) := by
    intro j
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · ext γ
      simp [basis, Pi.single_apply]
    · intro k _ hk
      exact Finset.sum_eq_zero fun β _ => by rw [ite_eq_right hk, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hG : (fun j => derivCoord j v x + fastD j (firstCell χ v) (x, y)) =
      fun j => ∑ p : Fin d × Fin m, derivCoord p.1 v x p.2 •
        derivCoord j (fun z => affine p.1 p.2 z + χ p.1 p.2 z) y := by
    funext j
    rw [hfast j, hslow j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [derivCoord_corrected hχ, smul_add]
  rw [hG]
  exact Parameters.act_comb (A y) (fun p : Fin d × Fin m => derivCoord p.1 v x p.2)
    (fun p j => derivCoord j (fun z => affine p.1 p.2 z + χ p.1 p.2 z) y) i

/-- The average of the combination is the homogenized flux. -/
private theorem average_sum_column (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (c : Fin d → Value m)
    (i : Fin d) :
    average (fun y => ∑ p : Fin d × Fin m, c p.1 p.2 • column A χ i p y) = act (effective A χ) c i := by
  have hint : ∀ p, Integrable (column A χ i p) (torus d) :=
    fun p => integrable_torus (column_smooth hA hχ i p).continuous
  have hcomp : ∀ p α, average (column A χ i p) α = effective A χ i p.1 α p.2 := by
    intro p α
    exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) α).integral_comp_comm (hint p)).symm
  unfold average at hcomp ⊢
  rw [integral_finsetSum (f := fun (p : Fin d × Fin m) y => c p.1 p.2 • column A χ i p y) Finset.univ
    fun p _ => (hint p).fun_smul _]
  ext α
  simp only [integral_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hcomp,
    Fintype.sum_prod_type, act, vec]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ => mul_comm _ _

variable {Ω : SmoothDomain d} {col : Collar Ω} {f g : TwoScale d m} {ε : ℝ} {J : ℕ} {P : Patches d}
  {E : Fields d m P}

private theorem F_eq (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E) {j : ℕ} (hj : j ≤ J) (i : Fin d)
    {x : Point d} (hx : x ∈ closure Ω.interior) (y : Point d) :
    E.F j i (x, y) = E.Pc j i (x, y) +
      ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x p.2 • column A χ i p y := by
  rw [hE.next_flux j hj]
  congr 1
  exact act_eq_sum hχ (E.v j) (smoothNear_contDiffAt (hE.bulk_smooth j hj) hx) y i

/-- The two identities. -/
public theorem fluxIdentities (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hf : SmoothDatum f)
    (hE : IsExpansion col A χ f g ε J P E) {j : ℕ} (hj : j ≤ J) : FluxIdentities Ω f ε j E := by
  have hopen := Collar.isOpen_domain Ω
  have hsF : ∀ i, SmoothNear (closedSet Ω) (E.F j i) := fun i => smoothNear_F hA hχ hE hj i
  have hsP : ∀ i, SmoothNear (closedSet Ω) (E.Pc j i) := fun i => smoothNear_Pc hA hχ hE hj i
  have hmem : ∀ x ∈ closure Ω.interior, ∀ y : Point d, (x, y) ∈ closedSet Ω := fun x hx y => ⟨hx, mem_univ _⟩
  -- smoothness on open sets containing all phases over one point
  have hcont : ∀ {h : TwoScale d m}, SmoothNear (closedSet Ω) h → ∀ x ∈ closure Ω.interior,
      ContinuousAt (fun x => average fun y => h (x, y)) x := by
    rintro h ⟨U, hU, hSU, hh⟩ x hx
    exact continuousAt_average hU hh fun y => hSU (hmem x hx y)
  -- the average of the divergence
  have hint : ∀ {h : TwoScale d m}, SmoothNear (closedSet Ω) h → ∀ x ∈ closure Ω.interior,
      Integrable (fun y => h (x, y)) (torus d) := by
    intro h hh x hx
    exact integrable_torus (continuous_iff_continuousAt.2 fun y =>
      ((smoothNear_contDiffAt hh (hmem x hx y)).continuousAt).comp (Continuous.prodMk_right x).continuousAt)
  have hfirst : ∀ x ∈ Ω.interior, (average fun y => ∑ i, slowD i (E.F j i) (x, y)) =
      if j = 0 then -average fun y => f (x, y) else 0 := by
    intro x hx
    have hxc := subset_closure hx
    have hds : ∀ i, SmoothNear (closedSet Ω) (slowD i (E.F j i)) := fun i => (hsF i).fderiv_apply (basis i, 0)
    have h1 : ∀ i, (average fun y => slowD i (E.F j i) (x, y)) =
        derivCoord i (fun x => act (effective A χ) (fun k => derivCoord k (E.v j) x) i +
          average fun y => E.Pc j i (x, y)) x := by
      intro i
      obtain ⟨U, hU, hSU, hh⟩ := hsF i
      have h2 := derivCoord_average hU hh (fun y => hSU (hmem x hxc y)) i
      refine h2.symm.trans ?_
      unfold derivCoord
      refine congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) (Filter.EventuallyEq.fderiv_eq ?_)
      filter_upwards [hopen.mem_nhds hx] with x' hx'
      have hx'c := subset_closure hx'
      have hv := smoothNear_contDiffAt (hE.bulk_smooth j hj) hx'c
      have hcol : Integrable (fun y => ∑ p : Fin d × Fin m,
          derivCoord p.1 (E.v j) x' p.2 • column A χ i p y) (torus d) :=
        integrable_torus (continuous_finsetSum _ fun p _ =>
          (column_smooth hA hχ i p).continuous.const_smul (derivCoord p.1 (E.v j) x' p.2))
      calc (average fun y => E.F j i (x', y))
          = average fun y => E.Pc j i (x', y) +
              ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x' p.2 • column A χ i p y :=
            congrArg average (funext fun y => F_eq hχ hE hj i hx'c y)
        _ = (average fun y => E.Pc j i (x', y)) +
              average fun y => ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x' p.2 • column A χ i p y :=
            integral_add (hint (hsP i) x' hx'c) hcol
        _ = _ := by
            rw [average_sum_column hA hχ (fun k => derivCoord k (E.v j) x') i, add_comm]
            rfl
    have h3 : (average fun y => ∑ i, slowD i (E.F j i) (x, y)) = ∑ i, average fun y => slowD i (E.F j i) (x, y) :=
      integral_finsetSum (f := fun i y => slowD i (E.F j i) (x, y)) Finset.univ fun i _ => hint (hds i) x hxc
    have h4 := hE.bulk_equation j hj x hx
    rw [h3]
    simp only [h1]
    rw [← neg_neg (∑ i, _), h4]
    split_ifs <;> simp
  intro x hx
  constructor
  · have hsum : SmoothNear (closedSet Ω) fun z => ∑ i, slowD i (E.F j i) z :=
      SmoothNear.finset_sum _ fun i _ => (hsF i).fderiv_apply (basis i, 0)
    refine EqOn.of_subset_closure (s := Ω.interior) (t := closure Ω.interior)
      (f := fun x => average fun y => ∑ i, slowD i (E.F j i) (x, y))
      (g := fun x => if j = 0 then -average fun y => f (x, y) else 0)
      hfirst (fun x hx => (hcont hsum x hx).continuousWithinAt) ?_ subset_closure Subset.rfl hx
    split_ifs
    · exact fun x hx => ((hcont (smoothNear_of_contDiff hf.1) x hx).neg).continuousWithinAt
    · exact continuousOn_const
  · intro y
    have hmemx := hmem x hx y
    have hslice : ∀ {h : TwoScale d m} (i : Fin d), ContDiffAt ℝ ∞ h (x, y) →
        HasFDerivAt (fun y => h (x, y))
          ((fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inr ℝ (Point d) (Point d))) y :=
      fun _ hh => (hh.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    have h1 : ∀ i, fastD i (E.F j i) (x, y) = fastD i (E.Pc j i) (x, y) +
        ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x p.2 • derivCoord i (column A χ i p) y := by
      intro i
      have hF := hslice i (smoothNear_contDiffAt (hsF i) hmemx)
      have hP := hslice i (smoothNear_contDiffAt (hsP i) hmemx)
      have hc : HasFDerivAt (fun y => ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x p.2 • column A χ i p y)
          (∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x p.2 • fderiv ℝ (column A χ i p) y) y :=
        HasFDerivAt.fun_sum fun p _ =>
          (((column_smooth hA hχ i p).contDiffAt.differentiableAt (by simp)).hasFDerivAt).fun_const_smul _
      have he : (fun y => E.F j i (x, y)) = fun y => E.Pc j i (x, y) +
          ∑ p : Fin d × Fin m, derivCoord p.1 (E.v j) x p.2 • column A χ i p y :=
        funext fun y => F_eq hχ hE hj i hx y
      rw [he] at hF
      have h2 := congrArg (fun L => L (basis i)) (hF.unique (hP.fun_add hc))
      simpa [fastD, derivCoord, _root_.sum_apply] using h2
    simp only [h1]
    rw [Finset.sum_add_distrib, hE.cell_equation j hj x hx y, Finset.sum_comm]
    have h0 : ∑ p : Fin d × Fin m, ∑ i, derivCoord p.1 (E.v j) x p.2 • derivCoord i (column A χ i p) y = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [← Finset.smul_sum, column_div hχ, smul_zero]
    rw [h0, add_zero]

end BoundaryLayers.Stages

namespace BoundaryLayers

public theorem Expansion.FluxFacts.proof : Expansion.FluxFacts.Stmt := by
  intro d m Ω col ell A χ _ _ hA hχ f g ε J P E hf hE j hj
  exact Stages.fluxIdentities hA hχ hf hE hj

end BoundaryLayers
