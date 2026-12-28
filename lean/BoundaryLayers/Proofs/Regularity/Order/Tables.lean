/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Order.Budgets

/-! Finite tables for the kernel estimates. -/

open Set

noncomputable section

namespace BoundaryLayers.Order

abbrev Budget := ℕ → ℕ

/-- Equality of the first `r + 1` entries suffices to evaluate the function. -/
def Depends {α : Type*} (r : ℕ) (f : Budget → α) : Prop :=
  ∀ u v : Budget, (∀ i ≤ r, u i = v i) → f u = f v

theorem Depends.const {α : Type*} (r : ℕ) (x : α) : Depends r (fun _ => x) :=
  fun _ _ _ => rfl

theorem Depends.apply {α β : Type*} {r : ℕ} (f : α → β) (g : Budget → α)
    (h : Depends r g) : Depends r (fun u => f (g u)) :=
  fun u v huv => congrArg f (h u v huv)

theorem Depends.entry {r i : ℕ} (hi : i ≤ r) : Depends r (fun u => u i) :=
  fun _ _ h => h i hi

theorem Depends.apply₂ {α β γ : Type*} {r : ℕ} (f : α → β → γ) {g : Budget → α} {h : Budget → β}
    (hg : Depends r g) (hh : Depends r h) : Depends r (fun u => f (g u) (h u)) :=
  fun u v huv => congrArg₂ f (hg u v huv) (hh u v huv)

private def extend {r b : ℕ} (f : Fin (r + 1) → Fin (b + 1)) (i : ℕ) : ℕ :=
  if h : i < r + 1 then f ⟨i, h⟩ else 0

def tableBound (r : ℕ) (f : Budget → ℝ) (t : ℝ) : ℝ :=
  ∑ v : Fin (r + 1) → Fin (⌈t⌉₊ + 1), |f (extend v)|

theorem le_tableBound {r : ℕ} {f : Budget → ℝ} {u : Budget} {t : ℝ}
    (hf : Depends r f) (hu : ∀ i ≤ r, u i ≤ ⌈t⌉₊) : f u ≤ tableBound r f t := by
  let v (i : Fin (r + 1)) : Fin (⌈t⌉₊ + 1) :=
    ⟨u i, Nat.lt_succ_of_le (hu i (Nat.le_of_lt_succ i.isLt))⟩
  have hEq : f u = f (extend v) := hf u _ fun i hi => by
    simp only [extend, dite_eq_left (Nat.lt_succ_of_le hi), v]
  rw [hEq]
  unfold tableBound
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |f (extend w)|) (fun _ _ =>
      abs_nonneg _) (Finset.mem_univ v))

theorem algebraTable_depends {r j N : ℕ} {G : ℕ → ℝ}
    {C C' : Budget → ℕ → ℕ → ℝ} {c : Budget → ℕ → ℝ}
    (hC : ∀ i ≤ j, ∀ l ≤ N, Depends r (fun u => C u i l))
    (hC' : Depends r (fun u => C' u j N)) (hc : ∀ i ≤ j, Depends r (fun u => c u i)) :
    Depends r (fun u => algebraTable G (C u) (C' u) (c u) j N) := by
  intro u v huv
  have hce (i : ℕ) (hi : i ≤ j) := hc i hi u v huv
  have hCe (i : ℕ) (hi : i ≤ j) (l : ℕ) (hl : l ≤ N) := hC i hi l hl u v huv
  have hCeq : C' u j N = C' v j N := hC' u v huv
  simp only at hce hCe ⊢
  have hinner (i : ℕ) (hi : i ≤ j) :
      (∑ l ∈ Finset.range (i + 1), |c u l|) = ∑ l ∈ Finset.range (i + 1), |c v l| :=
    Finset.sum_congr rfl fun l hl => congrArg abs (hce l ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hi))
  have hp :
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ((i.factorial : ℝ) * (∑ l ∈ Finset.range (i + 1), |c u l|) * G i ^ i) * |C u (j - i) N|) =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ((i.factorial : ℝ) * (∑ l ∈ Finset.range (i + 1), |c v l|) * G i ^ i) * |C v (j - i) N| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hinner i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hCe (j - i) (Nat.sub_le ..) N le_rfl]
  have hq :
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c u i| * |C u (j - i) 0|) =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c v i| * |C v (j - i) 0| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hce i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hCe (j - i) (Nat.sub_le ..) 0 (Nat.zero_le _)]
  unfold algebraTable
  dsimp only
  rw [hCe j le_rfl N le_rfl, hCeq, hce j le_rfl, hp, hq]

theorem synthesisTable_depends {D r j N : ℕ} {c : ℕ → ℝ}
    {C : Budget → ℕ → ℕ → ℕ → ℝ}
    (hC : ∀ i ≤ j, Depends r (fun u => C u (j + (D + 1) + 2) i N)) :
    Depends r (fun u => synthesisTable D c (C u) j N) := by
  intro u v huv
  exact Finset.sum_congr rfl fun i _ => by
    have hh : C u (j + (D + 1) + 2) (j - i) N = C v (j + (D + 1) + 2) (j - i) N :=
      hC (j - i) (Nat.sub_le ..) u v huv
    rw [hh]

/-- A single coefficient order bounds the dependency of a rectangle of table entries. -/
def TableLocal (j N r : ℕ) (C : Budget → ℕ → ℕ → ℝ) : Prop :=
  ∀ i ≤ j, ∀ l ≤ N, Depends r (fun u => C u i l)

theorem TableLocal.const (j N r : ℕ) (C : ℕ → ℕ → ℝ) :
    TableLocal j N r (fun _ => C) :=
  fun i _ l _ => Depends.const r (C i l)

theorem TableLocal.algebra {j N r : ℕ} (G : ℕ → ℝ)
    {C C' : Budget → ℕ → ℕ → ℝ} {c : Budget → ℕ → ℝ}
    (hC : TableLocal j N r C) (hC' : TableLocal j N r C')
    (hc : ∀ i ≤ j, Depends r (fun u => c u i)) :
    TableLocal j N r (fun u => algebraTable G (C u) (C' u) (c u)) :=
  fun i hi l hl => algebraTable_depends
    (fun k hk t ht => hC k (hk.trans hi) t (ht.trans hl))
    (hC' i hi l hl) (fun k hk => hc k (hk.trans hi))

theorem TableLocal.sum {j N r : ℕ} {C : Budget → ℕ → ℕ → ℝ} (w : ℝ)
    (hC : TableLocal j N r C) :
    TableLocal j N r (fun u i l => w * |C u i l|) :=
  fun i hi l hl => Depends.apply (fun t : ℝ => w * |t|) _ (hC i hi l hl)

theorem TableLocal.maximum {j N r : ℕ} {C C' : Budget → ℕ → ℕ → ℝ}
    (hC : TableLocal j N r C) (hC' : TableLocal j N r C') :
    TableLocal j N r (fun u i l => max (C u i l) (C' u i l)) :=
  fun i hi l hl => Depends.apply₂ (fun a b : ℝ => max a b) (hC i hi l hl) (hC' i hi l hl)

/-- The coefficient orders used by synthesis for a rectangle of derivative and decay indices. -/
def synthesisOrder (D : ℕ) (rO : ℕ → ℕ → ℕ → ℕ) (rI : ℕ → ℕ) (j N : ℕ) : ℕ :=
  (Finset.range (j + 1)).sup fun i =>
    (Finset.range (i + 1)).sup fun h =>
      (Finset.range (N + 1)).sup fun l =>
        let r := rO (i + (D + 1) + 2) h l
        max r (rI r)

theorem synthesisLocal (D : ℕ) (rO : ℕ → ℕ → ℕ → ℕ) (rI : ℕ → ℕ)
    {j N r : ℕ} (hr : synthesisOrder D rO rI j N ≤ r)
    (c : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) (X : ℕ → ℝ → ℝ) :
    TableLocal j N r (fun u => synthesisTable D c (fun s i l =>
      C s i l (u (rO s i l)) (X (rO s i l) (u (rI (rO s i l)))))) := by
  intro i hi l hl
  apply synthesisTable_depends
  intro k hk
  let a := rO (i + (D + 1) + 2) k l
  have ha : max a (rI a) ≤ synthesisOrder D rO rI j N :=
    (Finset.le_sup (f := fun l => max (rO (i + (D + 1) + 2) k l) (rI (rO (i + (D + 1) + 2) k l)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
      ((Finset.le_sup (f := fun h => (Finset.range (N + 1)).sup fun l =>
        max (rO (i + (D + 1) + 2) h l) (rI (rO (i + (D + 1) + 2) h l)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (Finset.le_sup (f := fun i => (Finset.range (i + 1)).sup fun h =>
          (Finset.range (N + 1)).sup fun l =>
            max (rO (i + (D + 1) + 2) h l) (rI (rO (i + (D + 1) + 2) h l)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  exact Depends.apply₂ (C _ _ _) (Depends.apply Nat.cast _ (Depends.entry ((le_max_left _ _).trans (ha.trans hr))))
    (Depends.apply (fun a : ℕ => X _ a) _ (Depends.entry ((le_max_right _ _).trans (ha.trans hr))))

end BoundaryLayers.Order
