/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Estimates
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.FreePart
import BoundaryLayers.Proofs.Expansion.HalfBasics.Solve
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! One more power of the depth in the energy estimate. Expansion paper, Lemma 6.3, Step 3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ}

/-! ## The estimate without weight -/

private theorem cellDerivs_zero (w : List (Fin d)) : cellDerivs w (0 : Field d m) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change fderiv ℝ (cellDerivs w (0 : Field d m)) x (basis i) = 0
    rw [ih]
    simp

/-- The unweighted estimate for solutions with zero trace, from existence and uniqueness. -/
public theorem unweighted (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (r : ℕ) : ∃ k : ℕ, ∀ M₀ : ℝ, 0 ≤ M₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ ν : Point d, ‖ν‖ = 1 → ∀ (G : Fin d → LiftFunction d m) (V : LiftFunction d m), LiftFluxData G →
      HalfSolution A ν 0 G V →
      (∀ i ρ, MemLp (weighted 0 ρ (phaseD ν i V)) 2 (cylinderMeasure d)) ∧
        ∀ i, mass 0 r (phaseD ν i V) ≤ C * ∑ i, mass 0 r (G i) := by
  obtain ⟨k, hk⟩ := Expansion.HalfSolve.proof (d := d) (m := m) ell hd hell r
  refine ⟨k, fun M₀ hM => ?_⟩
  obtain ⟨C, hC, h⟩ := hk M₀ hM
  refine ⟨C * (r + 1), by positivity, fun A hE hA hb ν hν G V hG hV => ?_⟩
  obtain ⟨V', hV', hmem, hbd⟩ := h A hE hA hb ν hν 0 G ⟨contDiff_const, fun _ _ => rfl⟩ hG
  have heq := Expansion.HalfUnique.proof ell A hd hE hA ν hν 0 G V' V (fun i => (hG i).1) hV' hV
  have nV : Near V := ⟨hV.smooth, hV.periodic⟩
  have nV' : Near V' := ⟨hV'.smooth, hV'.periodic⟩
  have nG (i : Fin d) : Near (G i) := ⟨(hG i).1, (hG i).2.1⟩
  have h1 (i : Fin d) : EqOn (phaseD ν i V') (phaseD ν i V) (cylinder d) := fun z hz =>
    congrArg (fun L : Point d × ℝ →L[ℝ] Value m => L (basis i, -ν i)) (fderiv_eqOn nV'.1 nV.1 heq hz)
  have h2 (i : Fin d) (j : ℕ) : iteratedFDeriv ℝ j (phaseD ν i V') =ᵐ[cylinderMeasure d]
      iteratedFDeriv ℝ j (phaseD ν i V) := (ae_pos d).mono fun z hz =>
    JetBound.iteratedFDeriv_eqOn_of_eqOn (nV'.phaseD ν i).1 (nV.phaseD ν i).1 (h1 i) (cylinder_closure d) j
      (show z ∈ cylinder d from le_of_lt hz)
  have h3 (i : Fin d) (j : ℕ) : MemLp (iteratedFDeriv ℝ j (phaseD ν i V)) 2 (cylinderMeasure d) :=
    MemLp.ae_eq (h2 i j) (hmem i j)
  have h4 {f : LiftFunction d m} (hf : Near f) (hj : ∀ j, MemLp (iteratedFDeriv ℝ j f) 2 (cylinderMeasure d))
      (ρ : ℕ) := mass_le_moments hf 0 ρ fun b hb j _ => by
    obtain rfl : b = 0 := Nat.le_zero.mp hb
    simpa only [pow_zero, one_smul] using hj j
  have h5 := hbd 0 fun w _ x => by rw [cellDerivs_zero]; simp
  refine ⟨fun i ρ => (h4 (nV.phaseD ν i) (h3 i) ρ).1, fun i => ?_⟩
  calc mass 0 r (phaseD ν i V)
      ≤ ∑ j ∈ Finset.range (r + 1), normLp 2 (cylinderMeasure d)
          (fun z => z.2 ^ 0 • iteratedFDeriv ℝ j (phaseD ν i V) z) := by
        have h6 := (h4 (nV.phaseD ν i) (h3 i) r).2
        rwa [pow_zero, one_mul, zero_add, Finset.sum_range_one] at h6
    _ = ∑ j ∈ Finset.range (r + 1), normLp 2 (cylinderMeasure d)
          (fun z => z.2 ^ 0 • iteratedFDeriv ℝ j (phaseD ν i V') z) := Finset.sum_congr rfl fun j _ =>
        congrArg ENNReal.toReal (eLpNorm_congr_ae ((h2 i j).mono fun z hz => by rw [hz])).symm
    _ ≤ momentNorm 0 r fun i => phaseD ν i V' :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (r + 1), normLp 2 (cylinderMeasure d)
          (fun z => z.2 ^ 0 • iteratedFDeriv ℝ j (phaseD ν i V') z))
          (fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)
    _ ≤ C * momentNorm 0 r G := by simpa using h5
    _ ≤ C * ∑ i, (r + 1) * mass 0 r (G i) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le
        have h7 (j : ℕ) (hj : j ∈ Finset.range (r + 1)) := (moment_le_mass (nG i) (le_refl 0)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (h4 (nG i) (fun j => (hG i).2.2 j) r).1).2
        refine (Finset.sum_le_sum h7).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ = C * (r + 1) * ∑ i, mass 0 r (G i) := by rw [← Finset.mul_sum]; ring

/-! ## The limit of the bounded weights -/

/-- Bounds with the bounded weights, uniform in `R`, give a bound with the power of the depth. -/
private theorem moment_limit {f : LiftFunction d m} (hf : Near f) (n j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ R : ℝ, 1 ≤ R → MemLp (fun z => cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z) 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) (fun z => cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z) ≤ B) :
    MemLp (fun z => z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z) 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) (fun z => z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z) ≤ B := by
  have he : exponent 2 = 2 := by norm_num [exponent]
  have hR (k : ℕ) : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : eLpNorm (fun z => z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z) 2 (cylinderMeasure d) ≤ ENNReal.ofReal B := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun (k : ℕ) z => cut ((k : ℝ) + 1) z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z)
      (fun k => (h _ (hR k)).1.aestronglyMeasurable) _
      (hf.measurable_moment (fun t => t ^ (n + 1)) (by fun_prop) j)
      (Eventually.of_forall fun z => ((tendsto_cut z.2).pow (n + 1)).smul_const _)).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ((ENNReal.le_ofReal_iff_toReal_le (h _ (hR k)).1.eLpNorm_ne_top hB).mpr ?_)
    have h2 := (h _ (hR k)).2
    rwa [normLp, he] at h2
  refine ⟨h1.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [normLp, he]
  exact ENNReal.toReal_le_of_le_ofReal hB h1

/-! ## One more power of the depth -/

public theorem flux_data {F : Fin d → LiftFunction d m} (hF : ∀ i, Near (F i)) {a : ℕ}
    (h : ∀ i ρ, MemLp (weighted a ρ (F i)) 2 (cylinderMeasure d)) : LiftFluxData F := fun i =>
  ⟨(hF i).1, (hF i).2, fun ρ => memLp_of_weighted (hF i) (h i ρ) ρ le_rfl⟩

/-- One more power of the depth costs one factor `T` and `σ` derivatives. -/
public theorem step (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (σ n r : ℕ) : ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
    ∀ (G : Fin d → LiftFunction d m) (W : LiftFunction d m), (∀ i, Near (G i)) →
      (∀ i b ρ, MemLp (weighted b ρ (G i)) 2 (cylinderMeasure d)) → HalfSolution A ν 0 G W →
      (∀ i ρ, MemLp (weighted n ρ (phaseD ν i W)) 2 (cylinderMeasure d)) →
      ∀ i, MemLp (weighted (n + 1) r (phaseD ν i W)) 2 (cylinderMeasure d) ∧
        mass (n + 1) r (phaseD ν i W) ≤ C * (∑ i, mass (n + 1) r (G i) +
          T * (∑ i, mass n (r + σ) (phaseD ν i W) + ∑ i, mass n (r + σ) (G i))) := by
  obtain ⟨k₁, h₁⟩ := unweighted (d := d) (m := m) ell hd hell r
  refine ⟨max k₁ (r + σ), fun M₀ H hM hH => ?_⟩
  obtain ⟨Cs, hCs, hs⟩ := h₁ M₀ hM
  obtain ⟨Ci, hCi, hi⟩ := inverse_mass d m σ r
  obtain ⟨Ce, hCe, he⟩ := mass_normalFlux d m (r + σ) hM
  obtain ⟨Cg, hCg, hg⟩ := mass_source d m n r hM
  obtain ⟨Cr, hCr, hrec⟩ := size_recover d m n r
  let K₁ : ℝ := (r + 1) * (Ci * H)
  let K : ℝ := 1 + K₁ + Ci * H * Ce
  let K₂ : ℝ := Cs * (d * (Cg * K)) + Cr * K₁ + Cr
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK : 0 ≤ K := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨2 ^ (n + 1) * (((n + 1 : ℕ) + 1) * ((r + 1) * (K₂ + 1))), by positivity,
    fun A hE hA hb ν T hν hT gap G W hG hGm hW hEm => ?_⟩
  have hb₁ : CoefficientBound k₁ M₀ A := fun j hj => hb j (hj.trans (le_max_left _ _))
  have nW : Near W := ⟨hW.smooth, hW.periodic⟩
  have nE (i : Fin d) : Near (phaseD ν i W) := nW.phaseD ν i
  have ne : Near (normalFlux A ν G W) := Near.normalFlux hA hG nW
  choose u hu _ using fun i : Fin d => exists_inverse hH hT gap i (nE i)
  choose Ψ hΨ _ using fun i : Fin d => exists_inverse hH hT gap i ne
  have n₁ : Near fun z => ∑ i, u i z := Near.sum _ fun i _ => (hu i).1
  -- all weighted norms with the power `n` are finite
  have me (ρ : ℕ) : MemLp (weighted n ρ (normalFlux A ν G W)) 2 (cylinderMeasure d) := by
    obtain ⟨M, hM', hb'⟩ := finiteCoefficient hA ρ
    obtain ⟨C', -, h'⟩ := mass_normalFlux d m ρ hM'
    exact (h' hν hA le_rfl hb' hG nW n (fun i => hEm i ρ) fun i => hGm i n ρ).1
  have mu (i : Fin d) (ρ : ℕ) : MemLp (weighted n ρ (u i)) 2 (cylinderMeasure d) := by
    obtain ⟨C', -, h'⟩ := inverse_mass d m σ ρ
    exact (h' hH hT gap (nE i) (hu i) n (hEm i _)).1
  have mΨ (i : Fin d) (ρ : ℕ) : MemLp (weighted n ρ (Ψ i)) 2 (cylinderMeasure d) := by
    obtain ⟨C', -, h'⟩ := inverse_mass d m σ ρ
    exact (h' hH hT gap ne (hΨ i) n (me _)).1
  have m₁ (ρ : ℕ) : MemLp (weighted n ρ fun z => ∑ i, u i z) 2 (cylinderMeasure d) :=
    (mass_sum _ (fun i _ => (hu i).1) n ρ fun i _ => mu i ρ).1
  -- the sizes
  let X : ℝ := ∑ i, mass n (r + σ) (phaseD ν i W)
  let Y : ℝ := ∑ i, mass n (r + σ) (G i)
  let Z : ℝ := ∑ i, mass (n + 1) r (G i)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => mass_nonneg _ _ _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => mass_nonneg _ _ _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => mass_nonneg _ _ _
  let D : ℝ := Z + T * (X + Y)
  have hT0 : 0 ≤ T := by linarith
  have hD : 0 ≤ D := add_nonneg hZ (mul_nonneg hT0 (add_nonneg hX hY))
  have hXD : T * X ≤ D := by
    have := mul_nonneg hT0 hY
    change T * X ≤ Z + T * (X + Y)
    linarith
  have hXYD : T * (X + Y) ≤ D := le_add_of_nonneg_left hZ
  have q1 : mass n r (fun z => ∑ i, u i z) ≤ K₁ * D := by
    refine (mass_sum _ (fun i _ => (hu i).1) n r fun i _ => mu i r).2.trans ?_
    calc ((r : ℝ) + 1) * ∑ i, mass n r (u i)
        ≤ (r + 1) * ∑ i, Ci * (H * T) * mass n (r + σ) (phaseD ν i W) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi hH hT gap (nE i) (hu i) n (hEm i _)).2)
            (by positivity)
      _ = K₁ * (T * X) := by rw [← Finset.mul_sum]; ring
      _ ≤ K₁ * D := mul_le_mul_of_nonneg_left hXD hK₁
  have q2 (i : Fin d) : mass n r (Ψ i) ≤ Ci * H * Ce * D := by
    refine (hi hH hT gap ne (hΨ i) n (me _)).2.trans ?_
    calc Ci * (H * T) * mass n (r + σ) (normalFlux A ν G W) ≤ Ci * (H * T) * (Ce * (X + Y)) :=
          mul_le_mul_of_nonneg_left (he hν hA (le_max_right _ _) hb hG nW n (fun i => hEm i _) fun i => hGm i n _).2
            (by positivity)
      _ = Ci * H * Ce * (T * (X + Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXYD (by positivity)
  have q3 (i : Fin d) : mass n r (phaseD ν i W) ≤ D :=
    calc mass n r (phaseD ν i W) ≤ mass n (r + σ) (phaseD ν i W) := mass_mono (nE i) n (Nat.le_add_right _ _) (hEm i _)
      _ ≤ X := Finset.single_le_sum (f := fun i => mass n (r + σ) (phaseD ν i W)) (fun _ _ => mass_nonneg _ _ _)
          (Finset.mem_univ i)
      _ ≤ T * X := le_mul_of_one_le_left hX hT
      _ ≤ D := hXD
  -- the estimate with the bounded weight
  have key (i : Fin d) (j : ℕ) (hj : j ≤ r) (R : ℝ) (hR : 1 ≤ R) :
      MemLp (fun z => cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j (phaseD ν i W) z) 2 (cylinderMeasure d) ∧
        normLp 2 (cylinderMeasure d) (fun z => cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j (phaseD ν i W) z) ≤
          K₂ * D := by
    have sw : ContDiff ℝ ∞ fun t => cut R t ^ (n + 1) := (contDiff_cut R).pow _
    obtain ⟨c, hc⟩ := weight_bounded hR n
    obtain ⟨V, hV, hDV⟩ := weighted_solution hν hH hT gap hA hG hW hu hΨ
      (memLp_value (memLp_of_weighted ne (me 0) 0 le_rfl)) (memLp_value (memLp_of_weighted n₁ (m₁ 0) 0 le_rfl)) sw hc
    have nV : Near V := ⟨hV.smooth, hV.periodic⟩
    let G' := weightedSource A ν (fun t => cut R t ^ (n + 1)) G (fun z => ∑ i, u i z) Ψ
    have nG' (i : Fin d) : Near (G' i) := Near.weightedSource hA sw hG n₁ (fun i => (hΨ i).1) i
    have mG' (i : Fin d) (ρ : ℕ) : MemLp (weighted 0 ρ (G' i)) 2 (cylinderMeasure d) := by
      obtain ⟨M, hM', hb'⟩ := finiteCoefficient hA ρ
      obtain ⟨C', -, h'⟩ := mass_source d m n ρ hM'
      exact (h' hν hA le_rfl hb' hG n₁ (fun i => (hΨ i).1) i (hGm i _ ρ) (m₁ ρ) (mΨ i ρ) R hR).1
    have q4 (i : Fin d) : mass 0 r (G' i) ≤ Cg * (K * D) := by
      refine (hg hν hA ((Nat.le_add_right r σ).trans (le_max_right _ _)) hb hG n₁ (fun i => (hΨ i).1) i (hGm i _ r)
        (m₁ r) (mΨ i r) R hR).2.trans (mul_le_mul_of_nonneg_left ?_ hCg.le)
      have q5 : mass (n + 1) r (G i) ≤ D :=
        (Finset.single_le_sum (f := fun i => mass (n + 1) r (G i)) (fun _ _ => mass_nonneg _ _ _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_right (mul_nonneg hT0 (add_nonneg hX hY)))
      calc _ ≤ D + K₁ * D + Ci * H * Ce * D := add_le_add (add_le_add q5 q1) (q2 i)
        _ = K * D := by ring
    obtain ⟨mV, hVb⟩ := hs A hE hA hb₁ ν hν G' V (flux_data nG' mG') hV
    have q6 : mass 0 r (phaseD ν i V) ≤ Cs * (d * (Cg * (K * D))) := by
      refine (hVb i).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => q4 i).trans (le_of_eq ?_)) hCs.le)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hνi : |ν i| ≤ 1 := by simpa [hν] using PiLp.norm_apply_le ν i
    have h7 := majorant (Finset.univ : Finset (Fin 3))
      (g := fun z => cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j (phaseD ν i W) z)
      (h := ![weighted 0 r (phaseD ν i V), weighted n r fun z => ∑ i, u i z, weighted n r (phaseD ν i W)])
      ![1, Cr, Cr] ((nE i).measurable_moment _ sw.continuous j)
      (fun l _ => by fin_cases l <;> [exact mV i r; exact m₁ r; exact hEm i r])
      (fun l _ => by fin_cases l <;> [exact zero_le_one; exact hCr.le; exact hCr.le]) fun z hz => ?_
    · refine ⟨h7.1, h7.2.trans ?_⟩
      rw [Fin.sum_univ_three]
      change 1 * mass 0 r (phaseD ν i V) + Cr * mass n r (fun z => ∑ i, u i z) + Cr * mass n r (phaseD ν i W) ≤ _
      calc _ ≤ 1 * (Cs * (d * (Cg * (K * D)))) + Cr * (K₁ * D) + Cr * D := by
            gcongr
            exact q3 i
        _ = K₂ * D := by ring
    · have hz' : z ∈ cylinder d := le_of_lt hz
      refine (hrec R hR (nE i) (nV.phaseD ν i) n₁ (ν i) hνi (hDV i) j hj z hz').trans ?_
      rw [Fin.sum_univ_three]
      change _ ≤ 1 * weighted 0 r (phaseD ν i V) z + Cr * weighted n r (fun z => ∑ i, u i z) z +
        Cr * weighted n r (phaseD ν i W) z
      have h8 : ‖iteratedFDeriv ℝ j (phaseD ν i V) z‖ ≤ 1 * weighted 0 r (phaseD ν i V) z := by
        rw [one_mul, weighted, pow_zero, one_mul]
        exact norm_le_size hj _ z
      linarith
  -- the limit, and all lower powers
  intro i
  have h9 (b : ℕ) (hb : b ≤ n + 1) (j : ℕ) (hj : j ≤ r) :
      MemLp (fun z => z.2 ^ b • iteratedFDeriv ℝ j (phaseD ν i W) z) 2 (cylinderMeasure d) ∧
        normLp 2 (cylinderMeasure d) (fun z => z.2 ^ b • iteratedFDeriv ℝ j (phaseD ν i W) z) ≤ (K₂ + 1) * D := by
    rcases Nat.lt_or_eq_of_le hb with hb | rfl
    · obtain ⟨h10, h11⟩ := moment_le_mass (nE i) (Nat.lt_succ_iff.mp hb) hj (hEm i r)
      refine ⟨h10, (h11.trans (q3 i)).trans ?_⟩
      exact le_mul_of_one_le_left hD (by linarith)
    · obtain ⟨h10, h11⟩ := moment_limit (nE i) n j (mul_nonneg hK₂ hD) fun R hR => key i j hj R hR
      exact ⟨h10, h11.trans (mul_le_mul_of_nonneg_right (by linarith) hD)⟩
  obtain ⟨h12, h13⟩ := mass_le_moments (nE i) (n + 1) r fun b hb j hj => (h9 b hb j hj).1
  refine ⟨h12, h13.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ _b ∈ Finset.range (n + 1 + 1), ∑ _j ∈ Finset.range (r + 1), (K₂ + 1) * D :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun j hj =>
          (h9 b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end BoundaryLayers.WeightedEnergy
