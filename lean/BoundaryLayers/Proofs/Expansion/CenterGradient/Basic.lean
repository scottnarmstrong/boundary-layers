/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative bounds and operator algebra for the gradient at the center, expansion paper, Lemma 6.4. -/

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.CenterGradient

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives of a rescaled and multiplied function on an open set. -/
public theorem norm_iteratedFDeriv_scale {U : Set (Point d)} (hU : IsOpen U) {f : Point d → E}
    (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) {x : Point d} (hx : r • x ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => c • f (r • y)) x‖ ≤ |c| * (r ^ n * ‖iteratedFDeriv ℝ n f (r • x)‖) := by
  let g : Point d →L[ℝ] Point d := r • ContinuousLinearMap.id ℝ (Point d)
  have hg : ∀ y, g y = r • y := fun _ => rfl
  have hV : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have hxV : x ∈ g ⁻¹' U := hx
  have hcomp : ContDiffOn ℝ ∞ (f ∘ g) (g ⁻¹' U) := hf.comp_continuousLinearMap g
  have hat : ContDiffAt ℝ n (f ∘ g) x :=
    (hcomp.contDiffAt (hV.mem_nhds hxV)).of_le (by exact_mod_cast le_top)
  have h := g.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hV.uniqueDiffOn (x := x) hxV
    (i := n) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hV hxV, iteratedFDerivWithin_of_isOpen n hU (x := g x) hxV] at h
  have he : (fun y => c • f (r • y)) = c • (f ∘ g) := rfl
  rw [he, iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_eq_abs, h]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgn : ‖g‖ ≤ r := by
    refine g.opNorm_le_bound hr fun y => ?_
    rw [hg, norm_smul, Real.norm_of_nonneg hr]
  rw [mul_comm, hg]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) hgn n

/-- Derivatives of a finite sum at a point. -/
public theorem norm_iteratedFDeriv_sum_le {ι : Type*} (s : Finset ι) (f : ι → Point d → E) (n : ℕ)
    (x : Point d) (hf : ∀ j ∈ s, ContDiffAt ℝ n (f j) x) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ j ∈ s, f j y) x‖ ≤ ∑ j ∈ s, ‖iteratedFDeriv ℝ n (f j) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have h1 := hf a (Finset.mem_insert_self _ _)
      have h2 (j) (hj : j ∈ t) := hf j (Finset.mem_insert_of_mem hj)
      have he : (fun y => ∑ j ∈ insert a t, f j y) = f a + fun y => ∑ j ∈ t, f j y := by
        funext y
        simp [Finset.sum_insert ha]
      rw [he, iteratedFDeriv_add_apply h1 (ContDiffAt.sum h2), Finset.sum_insert ha]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (ih h2))

/-- A coordinate derivative costs one order. -/
public theorem norm_iteratedFDeriv_derivCoord {f : Point d → E} {x : Point d}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (derivCoord i f) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  let L : (Point d →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (basis i)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun T => ?_
    have h1 : ‖basis i‖ = 1 := by simp [basis]
    have := T.le_opNorm (basis i)
    rw [h1, mul_one] at this
    simpa [L] using this
  have he : derivCoord i f = L ∘ fderiv ℝ f := rfl
  rw [he, ← norm_iteratedFDeriv_fderiv]
  refine (L.norm_iteratedFDeriv_comp_left (n := n)
    (h.of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hL

public theorem contDiffAt_flux {A : Coeff d m} {u : Field d m} {x : Point d}
    (hA : ∀ i j α β, ContDiffAt ℝ ∞ (fun y => A y i j α β) x) (hu : ContDiffAt ℝ ∞ u x)
    (i : Fin d) : ContDiffAt ℝ ∞ (flux A u i) x := by
  refine contDiffAt_euclidean.mpr fun α => ?_
  change ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ β, A y i j α β * derivCoord j u y β) x
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ =>
    (hA i j α β).mul ((contDiffAt_euclidean.mp
      ((hu.fderiv_right (by simp)).clm_apply contDiffAt_const : ContDiffAt ℝ ∞ (derivCoord j u) x)) β)

/-- The operator is additive on smooth fields. -/
public theorem ellipticOp_sub {A : Coeff d m} {u v : Field d m} {x : Point d}
    (hA : ∀ i j α β, ContDiffAt ℝ ∞ (fun y => A y i j α β) x) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) :
    ellipticOp A (fun y => u y - v y) x = ellipticOp A u x - ellipticOp A v x := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hrow (i : Fin d) : derivCoord i (flux A (fun y => u y - v y) i) x =
      derivCoord i (flux A u i) x - derivCoord i (flux A v i) x := by
    have he : flux A (fun y => u y - v y) i =ᶠ[𝓝 x] fun y => flux A u i y - flux A v i y := by
      filter_upwards [(hu.of_le h1).eventually (by simp), (hv.of_le h1).eventually (by simp)]
        with y huy hvy
      have hd : ∀ j, derivCoord j (fun y => u y - v y) y = derivCoord j u y - derivCoord j v y := by
        intro j
        simp only [derivCoord]
        rw [fderiv_fun_sub (huy.differentiableAt (by simp)) (hvy.differentiableAt (by simp))]
        rfl
      ext α
      change (∑ j, ∑ β, A y i j α β * derivCoord j (fun y => u y - v y) y β) =
        (∑ j, ∑ β, A y i j α β * derivCoord j u y β) - ∑ j, ∑ β, A y i j α β * derivCoord j v y β
      simp only [hd, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    unfold derivCoord
    rw [he.fderiv_eq, fderiv_fun_sub ((contDiffAt_flux hA hu i).differentiableAt (by simp))
      ((contDiffAt_flux hA hv i).differentiableAt (by simp))]
    rfl
  unfold ellipticOp
  simp only [hrow, Finset.sum_sub_distrib]
  abel

/-- Bounds for the coefficient on the cell hold everywhere. -/
public theorem coefficient_bound_all {A : Coeff d m} (hA : SmoothCoefficients A) {k : ℕ} {M : ℝ}
    (h : CoefficientBound k M A) (n : ℕ) (hn : n ≤ k) (x : Point d) (i j : Fin d) (α β : Fin m) :
    ‖iteratedFDeriv ℝ n (fun y => A y i j α β) x‖ ≤ M := by
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  have hp : (fun t => A (t + lattice z) i j α β) = fun t => A t i j α β :=
    funext fun t => by rw [hA.1 t z]
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun t => A t i j α β) n (lattice z) y
  rw [hp] at he
  rw [← he]
  exact h n hn y hy i j α β

/-- The translated coefficient has the same properties. -/
public theorem translate {A : Coeff d m} {ell M : ℝ} {k : ℕ} (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (h : CoefficientBound k M A) (z : Point d) :
    Elliptic ell (fun x => A (x + z)) ∧ SmoothCoefficients (fun x => A (x + z)) ∧
      CoefficientBound k M (fun x => A (x + z)) ∧
      ∀ n ≤ k, ∀ x i j α β, ‖iteratedFDeriv ℝ n (fun y => A (y + z) i j α β) x‖ ≤ M := by
  have hb : ∀ n ≤ k, ∀ x i j α β, ‖iteratedFDeriv ℝ n (fun y => A (y + z) i j α β) x‖ ≤ M := by
    intro n hn x i j α β
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun t => A t i j α β) n z x]
    exact coefficient_bound_all hA h n hn _ i j α β
  refine ⟨⟨hE.1, fun y ξ => hE.2 (y + z) ξ⟩, ⟨fun y w => ?_, fun i j α β => ?_⟩,
    fun r hr y _ i j α β => hb r hr y i j α β, hb⟩
  · change A (y + lattice w + z) = A (y + z)
    rw [show y + lattice w + z = y + z + lattice w by abel]
    exact hA.1 _ _
  · exact (hA.2 i j α β).comp (contDiff_id.add contDiff_const)

/-- The flux of the part of the source which vanishes at the center. -/
@[expose] public def sourceFlux (B : Coeff d m) (X : Fin d → Field d m) (i : Fin d) (y : Point d) : Value m :=
  act (B y) (fun j => X j y - X j 0) i

public theorem contDiffOn_sourceFlux {B : Coeff d m} {X : Fin d → Field d m} {U : Set (Point d)}
    (hB : ∀ i j α β, ContDiff ℝ ∞ (fun y => B y i j α β)) (hX : ∀ j, ContDiffOn ℝ ∞ (X j) U)
    (i : Fin d) : ContDiffOn ℝ ∞ (sourceFlux B X i) U := by
  refine contDiffOn_euclidean.mpr fun α => ?_
  change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B y i j α β * (X j y - X j 0) β) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hB i j α β).contDiffOn.mul (contDiffOn_euclidean.mp ((hX j).sub contDiffOn_const) β)

/-- Derivative bounds for the source flux. -/
public theorem norm_iteratedFDeriv_sourceFlux {B : Coeff d m} {X : Fin d → Field d m}
    {U : Set (Point d)} (hU : IsOpen U)
    (hB : ∀ i j α β, ContDiff ℝ ∞ (fun y => B y i j α β)) (hX : ∀ j, ContDiffOn ℝ ∞ (X j) U)
    {k : ℕ} {M N : ℝ} (hM : 0 ≤ M)
    (hbB : ∀ n ≤ k, ∀ x i j α β, ‖iteratedFDeriv ℝ n (fun y => B y i j α β) x‖ ≤ M)
    {x : Point d} (hx : x ∈ U)
    (hbX : ∀ n ≤ k, ∀ j, ‖iteratedFDeriv ℝ n (X j) x‖ ≤ N) (h0 : ∀ j, ‖X j 0‖ ≤ N)
    (i : Fin d) (n : ℕ) (hn : n ≤ k) :
    ‖iteratedFDeriv ℝ n (sourceFlux B X i) x‖ ≤ (m * d * m * 2 ^ k * M * 2) * N := by
  have hN : 0 ≤ N := (norm_nonneg _).trans (h0 i)
  have htop : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hXat (j : Fin d) : ContDiffAt ℝ ∞ (X j) x := (hX j).contDiffAt (hU.mem_nhds hx)
  let w (j : Fin d) (β : Fin m) : Point d → ℝ := fun y => (X j y - X j 0) β
  have hwat (j β) : ContDiffAt ℝ ∞ (w j β) x :=
    contDiffAt_euclidean.mp ((hXat j).sub contDiffAt_const) β
  have hwon (j β) : ContDiffOn ℝ ∞ (w j β) U :=
    contDiffOn_euclidean.mp ((hX j).sub contDiffOn_const) β
  have hw (j β) (q : ℕ) (hq : q ≤ k) : ‖iteratedFDeriv ℝ q (w j β) x‖ ≤ 2 * N := by
    let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) β
    have hP : ‖P‖ ≤ 1 := by
      refine P.opNorm_le_bound zero_le_one fun v => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le v β
    have hsub : ContDiffAt ℝ q (fun y => X j y - X j 0) x :=
      ((hXat j).sub contDiffAt_const).of_le (by exact_mod_cast le_top)
    have h1 : ‖iteratedFDeriv ℝ q (w j β) x‖ ≤
        ‖iteratedFDeriv ℝ q (fun y => X j y - X j 0) x‖ :=
      (P.norm_iteratedFDeriv_comp_left hsub le_rfl).trans
        (mul_le_of_le_one_left (norm_nonneg _) hP)
    refine h1.trans ?_
    rcases q with - | q
    · rw [norm_iteratedFDeriv_zero]
      have h2 : ‖X j x‖ ≤ N := by simpa using hbX 0 (Nat.zero_le _) j
      linarith [norm_sub_le (X j x) (X j 0), h0 j]
    · have he : (fun y => X j y - X j 0) = X j - fun _ => X j 0 := rfl
      rw [he, iteratedFDeriv_sub_apply ((hXat j).of_le (by exact_mod_cast le_top))
        contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q), Pi.zero_apply, sub_zero]
      linarith [hbX (q + 1) hq j]
  have hprod (j : Fin d) (α β : Fin m) :
      ‖iteratedFDeriv ℝ n (fun y => B y i j α β * w j β y) x‖ ≤ 2 ^ k * M * (2 * N) := by
    have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (hB i j α β).contDiffOn (hwon j β)
      hU.uniqueDiffOn hx (n := n) htop
    rw [iteratedFDerivWithin_of_isOpen n hU hx] at h
    refine h.trans ?_
    have hterm : ∀ q ∈ Finset.range (n + 1),
        (n.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q (fun y => B y i j α β) U x‖ *
          ‖iteratedFDerivWithin ℝ (n - q) (w j β) U x‖ ≤ (n.choose q : ℝ) * (M * (2 * N)) := by
      intro q hq
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [iteratedFDerivWithin_of_isOpen q hU hx, iteratedFDerivWithin_of_isOpen (n - q) hU hx,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (hbB q (hqn.trans hn) x i j α β) (hw j β _ ((Nat.sub_le _ _).trans hn))
        (norm_nonneg _) hM
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (by positivity)
  let g (α : Fin m) : Point d → ℝ := fun y => ∑ j, ∑ β, B y i j α β * w j β y
  have hpat (j α β) : ContDiffAt ℝ n (fun y => B y i j α β * w j β y) x :=
    (((hB i j α β).contDiffAt).mul (hwat j β)).of_le htop
  have hg (α) : ContDiffAt ℝ n (g α) x :=
    ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ => hpat j α β
  have hgb (α) : ‖iteratedFDeriv ℝ n (g α) x‖ ≤ d * (m * (2 ^ k * M * (2 * N))) := by
    refine (norm_iteratedFDeriv_sum_le _ _ n x
      (fun j _ => ContDiffAt.sum fun β _ => hpat j α β)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (m * (2 ^ k * M * (2 * N))) fun j _ => ?_).trans
      (by simp)
    refine (norm_iteratedFDeriv_sum_le _ _ n x (fun β _ => hpat j α β)).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun β _ => hprod j α β).trans (by simp)
  let e (α : Fin m) : ℝ →L[ℝ] Value m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single α 1)
  have he (α) : ‖e α‖ ≤ 1 := by
    refine (e α).opNorm_le_bound zero_le_one fun t => ?_
    simp [e, norm_smul]
  have hsum : sourceFlux B X i = fun y => ∑ α, e α (g α y) := by
    funext y
    ext α
    change g α y = (∑ a, g a y • EuclideanSpace.single a (1 : ℝ)) α
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.single_apply]
  rw [hsum]
  refine (norm_iteratedFDeriv_sum_le _ _ n x
    (fun α _ => (e α).contDiff.contDiffAt.comp x (hg α))).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (d * (m * (2 ^ k * M * (2 * N)))) fun α _ => ?_).trans
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  refine ((e α).norm_iteratedFDeriv_comp_left (hg α) le_rfl).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (he α)).trans (hgb α)

end BoundaryLayers.CenterGradient
