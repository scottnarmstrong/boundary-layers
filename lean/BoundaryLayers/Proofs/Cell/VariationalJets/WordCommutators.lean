/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Trial
public import BoundaryLayers.Statements.Cell.Torus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate differentiation of the periodic variational equation.
See SZ17 L147–175, L491–504 and PROOF §2 and §8. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

namespace VariationalJets

variable {d m : ℕ}

private theorem commute {u : Field d m} (hu : TorusSmooth u) (i j : Fin d) :
    derivCoord i (derivCoord j u) = derivCoord j (derivCoord i u) := by
  funext x
  have hc : ContDiff ℝ ∞ (fderiv ℝ u) := hu.1.fderiv_right (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ u) x := hc.differentiable (by simp) x
  have h (j : Fin d) : fderiv ℝ (derivCoord j u) x =
      (ContinuousLinearMap.apply ℝ (Value m) (basis j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    (((ContinuousLinearMap.apply ℝ (Value m) (basis j)).hasFDerivAt).comp x
      hf.hasFDerivAt).fderiv
  change fderiv ℝ (derivCoord j u) x (basis i) = fderiv ℝ (derivCoord i u) x (basis j)
  rw [h j, h i]
  exact hu.1.contDiffAt.isSymmSndFDerivAt (by simp) (basis i) (basis j)

private theorem deriv_smooth (hs : TorusSmoothData.Stmt.{0}) {u : Field d m}
    (hu : TorusSmooth u) (i : Fin d) : TorusSmooth (derivCoord i u) :=
  ((hs d u hu).1 [i]).1

/-- Move a coordinate derivative from the test onto the entire flux. -/
private theorem weak_step (hs : TorusSmoothData.Stmt.{0}) (hibp : TorusInnerIBP.Stmt)
    {V : Submodule ℝ (Field d m)} (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V)
    {P : Fin d → Field d m} {g : Field d m}
    (hP : ∀ j, TorusSmooth (P j)) (hg : TorusSmooth g)
    (h : ∀ v ∈ V,
      (∫ x, ∑ j, inner ℝ (derivCoord j v x) (P j x) ∂torus d) =
        ∫ x, inner ℝ (v x) (g x) ∂torus d)
    (i : Fin d) (v : Field d m) (hv : v ∈ V) :
    (∫ x, ∑ j, inner ℝ (derivCoord j v x) (derivCoord i (P j) x) ∂torus d) =
      ∫ x, inner ℝ (v x) (derivCoord i g x) ∂torus d := by
  have hv₀ := (hV v hv).1.1
  have hrow := fun j => hibp d m (derivCoord j v) (P j) (deriv_smooth hs hv₀ j) (hP j) i
  have htest := h (derivCoord i v) ((hV v hv).2 i)
  simp_rw [show ∀ j, derivCoord j (derivCoord i v) = derivCoord i (derivCoord j v)
    from fun j => commute hv₀ j i] at htest
  rw [integral_finsetSum] at htest ⊢
  · have hpair (j : Fin d) :
        (∫ x, inner ℝ (derivCoord i (derivCoord j v) x) (P j x) ∂torus d) =
          -(∫ x, inner ℝ (derivCoord j v x) (derivCoord i (P j) x) ∂torus d) :=
      (hrow j).2.2
    simp_rw [hpair] at htest
    rw [Finset.sum_neg_distrib, (hibp d m v g hv₀ hg i).2.2] at htest
    exact neg_injective htest
  · exact fun j _ => (hrow j).2.1
  · exact fun j _ => (hrow j).1

/-- Differentiate the equation before expanding the Leibniz terms. -/
theorem weak_word (hs : TorusSmoothData.Stmt.{0}) (hibp : TorusInnerIBP.Stmt)
    {V : Submodule ℝ (Field d m)} (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V)
    {P : Fin d → Field d m} {g : Field d m}
    (hP : ∀ j, TorusSmooth (P j)) (hg : TorusSmooth g)
    (h : ∀ v ∈ V,
      (∫ x, ∑ j, inner ℝ (derivCoord j v x) (P j x) ∂torus d) =
        ∫ x, inner ℝ (v x) (g x) ∂torus d)
    (w : List (Fin d)) (v : Field d m) (hv : v ∈ V) :
    (∫ x, ∑ j, inner ℝ (derivCoord j v x) (cellDerivs w (P j) x) ∂torus d) =
      ∫ x, inner ℝ (v x) (cellDerivs w g x) ∂torus d := by
  induction w generalizing v with
  | nil => exact h v hv
  | cons i w ih =>
    exact weak_step hs hibp hV (fun j => ((hs d (P j) (hP j)).1 w).1)
      ((hs d g hg).1 w).1 ih i v hv

/-- The first word differentiates the coefficient. Only nonempty first words occur.
The list retains multiplicities when different position sets give the same pair. -/
def commutators : List (Fin d) → List (List (Fin d) × List (Fin d))
  | [] => []
  | i :: w => ([i], w) ::
    ((commutators w).map (fun p => (i :: p.1, p.2)) ++
     (commutators w).map (fun p => (p.1, i :: p.2)))

theorem commutators_length (w : List (Fin d)) :
    (commutators w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [commutators, List.length_cons, List.length_append, List.length_map, pow_succ]
    omega

theorem commutators_orders {w : List (Fin d)} {p : List (Fin d) × List (Fin d)}
    (hp : p ∈ commutators w) : p.1.length ≤ w.length ∧ p.2.length < w.length := by
  induction w generalizing p with
  | nil => simp [commutators] at hp
  | cons i w ih =>
    simp only [commutators, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp
    · exact ⟨by simpa using (ih hq).1, by simpa using (ih hq).2.le⟩
    · have hq' := ih hq
      simp only [List.length_cons] at *
      exact ⟨by omega, by omega⟩

private theorem word_add (hs : TorusSmoothData.Stmt.{0}) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : Point d → E} (ha : TorusSmooth a) (hb : TorusSmooth b) (w : List (Fin d)) :
    cellDerivs w (fun x => a x + b x) = fun x => cellDerivs w a x + cellDerivs w b x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord]
    rw [fderiv_fun_add (((hs d a ha).1 w).1.1.differentiable (by simp) x)
      (((hs d b hb).1 w).1.1.differentiable (by simp) x)]
    rfl

private theorem word_eval (hs : TorusSmoothData.Stmt.{0}) {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {a : Point d → E} (ha : TorusSmooth a) (w : List (Fin d)) :
    cellDerivs w (fun x => L (a x)) = fun x => L (cellDerivs w a x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord]
    change fderiv ℝ (L ∘ cellDerivs w a) x (basis i) = _
    rw [(L.hasFDerivAt.comp x
      (((hs d a ha).1 w).1.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

private theorem word_sum (hs : TorusSmoothData.Stmt.{0}) {ι : Type}
    (s : Finset ι) (a : ι → Point d → ℝ) (ha : ∀ j ∈ s, TorusSmooth (a j)) (w : List (Fin d)) :
    cellDerivs w (fun x => ∑ j ∈ s, a j x) = fun x => ∑ j ∈ s, cellDerivs w (a j) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord]
    rw [fderiv_fun_sum (fun j hj => (((hs d (a j) (ha j hj)).1 w).1.1.differentiable (by simp) x)),
      sum_apply]

private theorem word_commute (hs : TorusSmoothData.Stmt.{0})
    {u : Field d m} (hu : TorusSmooth u) (j : Fin d) (w : List (Fin d)) :
    cellDerivs w (derivCoord j u) = derivCoord j (cellDerivs w u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    exact commute ((hs d u hu).1 w).1 i j

private theorem deriv_mul {a b : Point d → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i : Fin d) (x : Point d) :
    derivCoord i (fun y => a y * b y) x = derivCoord i a x * b x + a x * derivCoord i b x := by
  unfold derivCoord
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem contDiff_list_sum {ι : Type} (s : List ι) (a : ι → Point d → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
    ContDiff ℝ ∞ (fun y => (s.map (fun j => a j y)).sum) := by
  induction s with
  | nil => exact contDiff_const
  | cons j s ih => exact (ha j).add ih

private theorem deriv_list_sum {ι : Type} (s : List ι) (a : ι → Point d → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (i : Fin d) (x : Point d) :
    derivCoord i (fun y => (s.map (fun j => a j y)).sum) x =
      (s.map (fun j => derivCoord i (a j) x)).sum := by
  induction s with
  | nil => simp [derivCoord]
  | cons j s ih =>
    simp only [List.map_cons, List.sum_cons]
    unfold derivCoord at ih ⊢
    rw [fderiv_fun_add ((ha j).differentiable (by simp) x) ((contDiff_list_sum s a ha).differentiable (by simp) x),
      add_apply, ih]

private theorem word_mul (hs : TorusSmoothData.Stmt.{0}) {a b : Point d → ℝ}
    (ha : TorusSmooth a) (hb : TorusSmooth b) (w : List (Fin d)) (x : Point d) :
    cellDerivs w (fun y => a y * b y) x = a x * cellDerivs w b x +
      ((commutators w).map (fun p => cellDerivs p.1 a x * cellDerivs p.2 b x)).sum := by
  induction w generalizing x with
  | nil => simp [cellDerivs, commutators]
  | cons i w ih =>
    let terms := fun (p : List (Fin d) × List (Fin d)) (y : Point d) =>
      cellDerivs p.1 a y * cellDerivs p.2 b y
    have hterms : ∀ p, ContDiff ℝ ∞ (terms p) := fun p =>
      ((hs d a ha).1 p.1).1.1.mul ((hs d b hb).1 p.2).1.1
    change derivCoord i (cellDerivs w (fun y => a y * b y)) x = _
    rw [show cellDerivs w (fun y => a y * b y) =
      (fun y => a y * cellDerivs w b y + ((commutators w).map (fun p => terms p y)).sum)
      from funext ih]
    rw [derivCoord, fderiv_fun_add ((ha.1.mul ((hs d b hb).1 w).1.1).differentiable (by simp) x)
      ((contDiff_list_sum _ terms hterms).differentiable (by simp) x), add_apply]
    change derivCoord i (fun y => a y * cellDerivs w b y) x +
      derivCoord i (fun y => ((commutators w).map (fun p => terms p y)).sum) x = _
    rw [deriv_mul ha.1 ((hs d b hb).1 w).1.1, deriv_list_sum _ terms hterms]
    simp only [terms, deriv_mul (((hs d a ha).1 _).1.1) (((hs d b hb).1 _).1.1),
      commutators, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
      List.sum_map_add, Function.comp_def, cellDerivs]
    ac_rfl

/-- Apply the coefficient jet indexed by the first subword. -/
def coeffWord (w : List (Fin d)) (A : Coeff d m) : Coeff d m :=
  fun x i j α β => cellDerivs w (fun y => A y i j α β) x

private theorem coeff_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (i j : Fin d) (α β : Fin m) : TorusSmooth (fun y => A y i j α β) :=
  ⟨hA.2 i j α β, fun x z => congrFun (congrFun (congrFun (congrFun (hA.1 x z) i) j) α) β⟩

private theorem coord_smooth {u : Field d m} (hu : TorusSmooth u)
    (β : Fin m) : TorusSmooth (fun y => u y β) :=
  ⟨(contDiff_piLp 2).mp hu.1 β, fun x z => congrArg (fun v : Value m => v β) (hu.2 x z)⟩

theorem flux_smooth (hs : TorusSmoothData.Stmt.{0}) {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoefficients A) (hu : TorusSmooth u) (i : Fin d) : TorusSmooth (flux A u i) := by
  constructor
  · apply (contDiff_piLp 2).mpr
    intro α
    change ContDiff ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β)
    exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul (coord_smooth (deriv_smooth hs hu j) β).1
  · intro x z
    apply PiLp.ext
    intro α
    change (∑ j, ∑ β, A (x + lattice z) i j α β * derivCoord j u (x + lattice z) β) =
      ∑ j, ∑ β, A x i j α β * derivCoord j u x β
    simp_rw [hA.1 x z, fun j => (deriv_smooth hs hu j).2 x z]

private theorem sum_list_comm {ι κ : Type} (s : Finset ι) (l : List κ)
    (f : ι → κ → ℝ) :
    (∑ i ∈ s, (l.map (f i)).sum) = (l.map (fun p => ∑ i ∈ s, f i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem flux_word (hs : TorusSmoothData.Stmt.{0}) {A : Coeff d m} {u F : Field d m}
    (hA : SmoothCoefficients A) (hu : TorusSmooth u) (hF : TorusSmooth F)
    (w : List (Fin d)) (i : Fin d) (x : Point d) :
    cellDerivs w (fun y => flux A u i y + F y) x =
      flux A (cellDerivs w u) i x + cellDerivs w F x +
        ((commutators w).map (fun p => flux (coeffWord p.1 A) (cellDerivs p.2 u) i x)).sum := by
  rw [word_add hs (flux_smooth hs hA hu i) hF]
  apply PiLp.ext
  intro α
  have heval (v : Field d m) (hv : TorusSmooth v) (w' : List (Fin d)) :
      cellDerivs w' (fun y => v y α) x = cellDerivs w' v x α :=
    congrFun (word_eval hs (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α) hv w') x
  have hgrad (j : Fin d) (β : Fin m) (v : List (Fin d)) :
      cellDerivs v (fun y => derivCoord j u y β) x = derivCoord j (cellDerivs v u) x β := by
    rw [← word_commute hs hu j v]
    exact (congrFun (word_eval hs (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) β) (deriv_smooth hs hu j) v) x)
  change (flux A u i |> cellDerivs w) x α + cellDerivs w F x α =
    (flux A (cellDerivs w u) i x α + cellDerivs w F x α) +
      (((commutators w).map (fun p => flux (coeffWord p.1 A) (cellDerivs p.2 u) i x)).sum) α
  rw [← heval _ (flux_smooth hs hA hu i) w]
  change cellDerivs w (fun y => ∑ j, ∑ β,
      A y i j α β * derivCoord j u y β) x + cellDerivs w F x α = _
  rw [word_sum hs _ _ (fun j _ => ⟨ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul (coord_smooth (deriv_smooth hs hu j) β).1,
      fun y z => by simp_rw [hA.1 y z, fun l => (deriv_smooth hs hu l).2 y z]⟩)]
  have hrow (j : Fin d) :
      cellDerivs w (fun y => ∑ β, A y i j α β * derivCoord j u y β) x =
        ∑ β, (cellDerivs w (fun y => A y i j α β * derivCoord j u y β) x) :=
    congrFun (word_sum hs _ _ (fun β _ => ⟨(hA.2 i j α β).mul
      (coord_smooth (deriv_smooth hs hu j) β).1,
      fun y z => by rw [hA.1 y z, (deriv_smooth hs hu j).2 y z]⟩) w) x
  simp_rw [hrow, fun j β => word_mul hs (coeff_smooth hA i j α β)
    (coord_smooth (deriv_smooth hs hu j) β) w x, hgrad,
    Finset.sum_add_distrib, sum_list_comm]
  have hproj (l : List (Value m)) :
      l.sum α = (l.map (fun v : Value m => v α)).sum := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      change v α + l.sum α = v α + (l.map (fun v : Value m => v α)).sum
      rw [ih]
  rw [hproj, List.map_map]
  change (flux A (cellDerivs w u) i x α + _) + _ =
    (flux A (cellDerivs w u) i x α + _) + _
  simp only [Function.comp_def, flux, coeffWord, vec, WithLp.ofLp_toLp, mul_comm]
  ac_rfl

private theorem word_iterated {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a)
    (w : List (Fin d)) (x : Point d) :
    cellDerivs w a x = iteratedFDeriv ℝ w.length a x (fun j => basis (w.get j)) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    let dirs : Fin (w.length + 1) → Point d := fun j => basis ((i :: w).get j)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length a) x :=
      ContDiff.differentiable_iteratedFDeriv (by
        rw [← WithTop.coe_natCast, WithTop.coe_lt_coe]
        exact ENat.natCast_lt_top _) ha x
    change cellDerivs (i :: w) a x = iteratedFDeriv ℝ (w.length + 1) a x dirs
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail dirs =
        (fun j => basis (w.get j)) := by
      ext j
      simp [dirs, Fin.tail]
    rw [htail]
    change fderiv ℝ (cellDerivs w a) x (basis i) = _
    rw [funext ih]
    rfl

theorem coeff_word_bound {A : Coeff d m} {k : ℕ} {M : ℝ}
    (hA : SmoothCoefficients A) (hB : CoefficientBound k M A)
    {w : List (Fin d)} (hw : w.length ≤ k) {x : Point d} (hx : x ∈ cell d)
    (i j : Fin d) (α β : Fin m) : ‖coeffWord w A x i j α β‖ ≤ M := by
  unfold coeffWord
  rw [word_iterated (hA.2 i j α β)]
  simpa using ((iteratedFDeriv ℝ w.length (fun y => A y i j α β) x).le_opNorm_mul_prod_of_le
    (fun l => by simp [basis, EuclideanSpace.single, PiLp.norm_single] :
      ∀ l : Fin w.length, ‖basis (w.get l)‖ ≤ (1 : ℝ) )).trans (by simpa using hB _ hw x hx i j α β)

end VariationalJets

end BoundaryLayers
