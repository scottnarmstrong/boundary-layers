/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Solution
public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Weights
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.FreePart
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Weighted norms of the flux, of the new source and of the gradient. Expansion paper, Lemma 6.3, Step 3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ} {ν : Point d}

/-! ## Weighted norms -/

section Norms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public theorem weighted_nonneg (a r : ℕ) (f : Point d × ℝ → E) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    0 ≤ weighted a r f z := by
  have h0 : (0 : ℝ) ≤ z.2 := hz
  exact mul_nonneg (by positivity) (size_nonneg _ _ _)

public theorem size_le_weighted (a r : ℕ) (f : Point d × ℝ → E) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    size r f z ≤ weighted a r f z := by
  have h0 : (0 : ℝ) ≤ z.2 := hz
  exact le_mul_of_one_le_left (size_nonneg _ _ _) (one_le_pow₀ (by linarith))

/-- A bound at every point gives a bound of the norms. -/
public theorem mass_of_bound {f : Point d × ℝ → E} (hf : Near f) {a r : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → Point d × ℝ → ℝ} {c : ι → ℝ} (hF : ∀ i ∈ s, MemLp (F i) 2 (cylinderMeasure d)) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ z, 0 < z.2 → weighted a r f z ≤ ∑ i ∈ s, c i * F i z) :
    MemLp (weighted a r f) 2 (cylinderMeasure d) ∧
      mass a r f ≤ ∑ i ∈ s, c i * normLp 2 (cylinderMeasure d) (F i) :=
  majorant s c (hf.measurable_weighted a r) hF hc fun z hz => by
    rw [Real.norm_of_nonneg (weighted_nonneg a r f (show z ∈ cylinder d from hz.le))]
    exact h z hz

public theorem memLp_of_weighted {f : Point d × ℝ → E} (hf : Near f) {a r : ℕ}
    (h : MemLp (weighted a r f) 2 (cylinderMeasure d)) (j : ℕ) (hj : j ≤ r) :
    MemLp (iteratedFDeriv ℝ j f) 2 (cylinderMeasure d) := by
  simpa only [pow_zero, one_smul] using (moment_le_mass hf (Nat.zero_le a) hj h).1

public theorem memLp_value {f : Point d × ℝ → E} (h : MemLp (iteratedFDeriv ℝ 0 f) 2 (cylinderMeasure d)) :
    MemLp f 2 (cylinderMeasure d) := by
  have h1 :=
    (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h
  refine MemLp.ae_eq (Eventually.of_forall fun z => ?_) h1
  simp

public theorem mass_mono {f : Point d × ℝ → E} (hf : Near f) (a : ℕ) {r r' : ℕ} (hr : r ≤ r')
    (h : MemLp (weighted a r' f) 2 (cylinderMeasure d)) : mass a r f ≤ mass a r' f := by
  have h1 := (mass_of_bound hf (a := a) (r := r) (Finset.univ : Finset Unit) (F := fun _ => weighted a r' f)
    (c := fun _ => 1) (fun _ _ => h) (fun _ _ => zero_le_one) fun z hz => ?_).2
  · simpa [mass] using h1
  · have h0 : 0 < z.2 := hz
    simpa [weighted] using mul_le_mul_of_nonneg_left (size_mono hr f z) (by positivity : 0 ≤ (1 + z.2) ^ a)

private theorem size_sum {ι : Type} (s : Finset ι) {f : ι → Point d × ℝ → E} (hf : ∀ i ∈ s, Near (f i)) (r : ℕ)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    size r (fun z => ∑ i ∈ s, f i z) z ≤ (r + 1) * ∑ i ∈ s, size r (f i) z :=
  size_le_of_jetBound (JetBound.finset_sum s (fun i _ => jetBound_size r (f i) (cylinder d)) fun i hi => (hf i hi).1) hz

/-- The norm of a finite sum. -/
public theorem mass_sum {ι : Type} (s : Finset ι) {f : ι → Point d × ℝ → E} (hf : ∀ i ∈ s, Near (f i)) (a r : ℕ)
    (h : ∀ i ∈ s, MemLp (weighted a r (f i)) 2 (cylinderMeasure d)) :
    MemLp (weighted a r fun z => ∑ i ∈ s, f i z) 2 (cylinderMeasure d) ∧
      mass a r (fun z => ∑ i ∈ s, f i z) ≤ (r + 1) * ∑ i ∈ s, mass a r (f i) := by
  have h1 := mass_of_bound (Near.sum s hf) (a := a) (r := r) s (c := fun _ => (r : ℝ) + 1) h
    (fun _ _ => by positivity) fun z hz => ?_
  · rw [Finset.mul_sum]
    exact h1
  · have h0 : 0 < z.2 := hz
    refine (mul_le_mul_of_nonneg_left (size_sum s hf r (show z ∈ cylinder d from hz.le)) (by positivity)).trans
      (le_of_eq ?_)
    rw [← Finset.mul_sum]
    simp only [weighted, ← Finset.mul_sum]
    ring

end Norms

/-! ## The coefficients -/

private theorem jet_entry {A : Coeff d m} (hA : SmoothCoefficients A) {k r : ℕ} (hr : r ≤ k) {M : ℝ}
    (h : CoefficientBound k M A) (i j : Fin d) (α β : Fin m) :
    JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (cylinder d) (fun _ => M) (fun z => A z.1 i j α β) := by
  have h1 : JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => M) (fun y => A y i j α β) := by
    refine JetBound.id_iff.mpr fun n hn x _ => ?_
    obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
    have hp : (fun t => A (t + lattice z) i j α β) = fun t => A t i j α β := funext fun t => by rw [hA.1 t z]
    have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun t => A t i j α β) n (lattice z) y
    rw [hp] at he
    rw [← he]
    exact h n (hn.trans hr) y hy i j α β
  have hs : SmoothNear univ fun y => A y i j α β := ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩
  exact ((h1.comp_dir_of_norm_le_one (ContinuousLinearMap.fst ℝ (Point d) ℝ)
    (ContinuousLinearMap.norm_fst_le ..)).comp_linear hs (ContinuousLinearMap.fst ℝ (Point d) ℝ)
      (ContinuousLinearMap.id ℝ (Point d × ℝ)) rfl).mono_set (subset_univ _)

private theorem near_entry {A : Coeff d m} (hA : SmoothCoefficients A) (i j : Fin d) (α β : Fin m) :
    SmoothNear (cylinder d) fun z : Point d × ℝ => A z.1 i j α β :=
  ⟨univ, isOpen_univ, subset_univ _, ((hA.2 i j α β).comp contDiff_fst).contDiffOn⟩

private theorem abs_normal_le (hν : ‖ν‖ = 1) (i : Fin d) : |ν i| ≤ 1 := by
  simpa [hν] using PiLp.norm_apply_le ν i

/-! ## The normal flux -/

private theorem size_normalFlux (d m r : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ {ν : Point d}, ‖ν‖ = 1 →
    ∀ {A : Coeff d m}, SmoothCoefficients A → ∀ {k : ℕ}, r ≤ k → CoefficientBound k M A →
    ∀ {G : Fin d → LiftFunction d m} {W : LiftFunction d m}, (∀ i, Near (G i)) → Near W → ∀ z ∈ cylinder d,
      size r (normalFlux A ν G W) z ≤ C * (∑ i, size r (phaseD ν i W) z + ∑ i, size r (G i) z) := by
  let c : ℝ := 2 ^ r * d * m ^ 2 * M
  have hc : 0 ≤ c := by positivity
  refine ⟨((r : ℝ) + 1) * (d * c + 1), by positivity, fun {ν} hν {A} hA {k} hk hb {G W} hG hW z hz => ?_⟩
  let X : Point d × ℝ → ℝ := fun z => ∑ i, size r (phaseD ν i W) z
  have hE (j : Fin d) : JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (cylinder d) X (phaseD ν j W) :=
    (jetBound_size r _ _).mono fun z _ =>
      Finset.single_le_sum (f := fun i => size r (phaseD ν i W) z) (fun _ _ => size_nonneg _ _ _) (Finset.mem_univ j)
  have na (i : Fin d) : Near fun z => act (A z.1) (fun j => phaseD ν j W z) i :=
    Near.act hA (fun j => hW.phaseD ν j) i
  have nF (i : Fin d) : Near fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z := (na i).add (hG i)
  have h1 (i : Fin d) := (JetBound.act (fun i j α β => jet_entry hA hk hb i j α β) hE (near_entry hA)
    (fun j => (hW.phaseD ν j).1) i).add (jetBound_size r (G i) (cylinder d)) (na i).1 (hG i).1
  have h2 := size_le_of_jetBound (JetBound.finset_sum Finset.univ (fun i _ => (h1 i).const_smul (nF i).1 (ν i))
    fun i _ => ((nF i).const_smul (ν i)).1) hz
  have hX : 0 ≤ X z := Finset.sum_nonneg fun _ _ => size_nonneg _ _ _
  have hY : 0 ≤ ∑ i, size r (G i) z := Finset.sum_nonneg fun _ _ => size_nonneg _ _ _
  refine h2.trans ?_
  rw [mul_assoc ((r : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i, |ν i| * (2 ^ r * d * m ^ 2 * M * X z + size r (G i) z)
      ≤ ∑ i, (c * X z + size r (G i) z) := Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (add_nonneg (mul_nonneg hc hX) (size_nonneg _ _ _)) (abs_normal_le hν i)
    _ = d * c * X z + ∑ i, size r (G i) z := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc (d : ℝ)]
    _ ≤ (d * c + 1) * (X z + ∑ i, size r (G i) z) := by
        have : 0 ≤ d * c * ∑ i, size r (G i) z := by positivity
        nlinarith

/-- The norm of the normal flux. -/
public theorem mass_normalFlux (d m r : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ {ν : Point d}, ‖ν‖ = 1 →
    ∀ {A : Coeff d m}, SmoothCoefficients A → ∀ {k : ℕ}, r ≤ k → CoefficientBound k M A →
    ∀ {G : Fin d → LiftFunction d m} {W : LiftFunction d m}, (∀ i, Near (G i)) → Near W → ∀ a : ℕ,
      (∀ i, MemLp (weighted a r (phaseD ν i W)) 2 (cylinderMeasure d)) →
      (∀ i, MemLp (weighted a r (G i)) 2 (cylinderMeasure d)) →
      MemLp (weighted a r (normalFlux A ν G W)) 2 (cylinderMeasure d) ∧
        mass a r (normalFlux A ν G W) ≤ C * (∑ i, mass a r (phaseD ν i W) + ∑ i, mass a r (G i)) := by
  obtain ⟨C, hC, h⟩ := size_normalFlux d m r hM
  refine ⟨C, hC, fun {ν} hν {A} hA {k} hk hb {G W} hG hW a h1 h2 => ?_⟩
  have h3 := mass_of_bound (Near.normalFlux (ν := ν) hA hG hW) (a := a) (r := r) (Finset.univ : Finset (Fin d ⊕ Fin d))
    (F := Sum.elim (fun i => weighted a r (phaseD ν i W)) fun i => weighted a r (G i)) (c := fun _ => C)
    (fun i _ => by cases i <;> [exact h1 _; exact h2 _]) (fun _ _ => hC.le) fun z hz => ?_
  · refine ⟨h3.1, h3.2.trans (le_of_eq ?_)⟩
    rw [← Finset.mul_sum, Fintype.sum_sum_type]
    rfl
  · have h0 : 0 < z.2 := hz
    refine (mul_le_mul_of_nonneg_left (h hν hA hk hb hG hW z (show z ∈ cylinder d from hz.le))
      (by positivity : 0 ≤ (1 + z.2) ^ a)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, weighted, ← Finset.mul_sum]
    ring

/-! ## The new source -/

private theorem size_source (d m n r : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ {ν : Point d}, ‖ν‖ = 1 →
    ∀ {A : Coeff d m}, SmoothCoefficients A → ∀ {k : ℕ}, r ≤ k → CoefficientBound k M A →
    ∀ {G : Fin d → LiftFunction d m} {W₁ : LiftFunction d m} {Ψ : Fin d → LiftFunction d m}, (∀ i, Near (G i)) →
      Near W₁ → (∀ i, Near (Ψ i)) → ∀ R : ℝ, 1 ≤ R → ∀ i, ∀ z ∈ cylinder d,
        size r (weightedSource A ν (fun t => cut R t ^ (n + 1)) G W₁ Ψ i) z ≤
          C * (weighted (n + 1) r (G i) z + weighted n r W₁ z + weighted n r (Ψ i) z) := by
  obtain ⟨C₁, hC₁, hw⟩ := jet_weight d r n
  let c : ℝ := 2 ^ r * d * m ^ 2 * M
  have hc : 0 ≤ c := by positivity
  refine ⟨((r : ℝ) + 1) * (2 ^ r * C₁ * (c + 1)), by positivity,
    fun {ν} hν {A} hA {k} hk hb {G W₁ Ψ} hG h₁ hΨ R hR i z hz => ?_⟩
  obtain ⟨w1, w2, -⟩ := hw R hR
  have sw : ContDiff ℝ ∞ fun t => cut R t ^ (n + 1) := (contDiff_cut R).pow _
  have sw' : ContDiff ℝ ∞ (deriv fun t => cut R t ^ (n + 1)) := (contDiff_infty_iff_deriv.mp sw).2
  have hN (j : Fin d) : JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (cylinder d) (size r W₁)
      (fun z => ν j • W₁ z) := ((jetBound_size r W₁ _).const_smul h₁.1 (ν j)).mono fun z _ =>
    mul_le_of_le_one_left (size_nonneg _ _ _) (abs_normal_le hν j)
  have na : Near fun z => act (A z.1) (fun j => ν j • W₁ z) i := Near.act hA (fun j => h₁.const_smul (ν j)) i
  have h1 := (JetBound.act (fun i j α β => jet_entry hA hk hb i j α β) hN (near_entry hA)
    (fun j => (h₁.const_smul (ν j)).1) i).add (jetBound_size r (Ψ i) (cylinder d)) na.1 (hΨ i).1
  have h2 := (w1.smul (jetBound_size r (G i) (cylinder d)) (Near.depth sw).1 (hG i).1).add
    (w2.smul h1 (Near.depth sw').1 (na.add (hΨ i)).1) ((Near.depth sw).smul (hG i)).1
      ((Near.depth sw').smul (na.add (hΨ i))).1
  refine (size_le_of_jetBound h2 hz).trans ?_
  have h0 : (0 : ℝ) ≤ z.2 := hz
  have p1 := weighted_nonneg (n + 1) r (G i) hz
  have p2 := weighted_nonneg n r W₁ hz
  have p3 := weighted_nonneg n r (Ψ i) hz
  rw [mul_assoc ((r : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc 2 ^ r * (C₁ * (1 + z.2) ^ (n + 1)) * size r (G i) z +
        2 ^ r * (C₁ * (1 + z.2) ^ n) * (2 ^ r * d * m ^ 2 * M * size r W₁ z + size r (Ψ i) z)
      = 2 ^ r * C₁ * (weighted (n + 1) r (G i) z + c * weighted n r W₁ z + weighted n r (Ψ i) z) := by
        simp only [weighted, c]
        ring
    _ ≤ 2 ^ r * C₁ * ((c + 1) * (weighted (n + 1) r (G i) z + weighted n r W₁ z + weighted n r (Ψ i) z)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg hc p1, mul_nonneg hc p3]
    _ = _ := by ring

/-- The norm of the new source, uniformly in `R`. -/
public theorem mass_source (d m n r : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ {ν : Point d}, ‖ν‖ = 1 →
    ∀ {A : Coeff d m}, SmoothCoefficients A → ∀ {k : ℕ}, r ≤ k → CoefficientBound k M A →
    ∀ {G : Fin d → LiftFunction d m} {W₁ : LiftFunction d m} {Ψ : Fin d → LiftFunction d m}, (∀ i, Near (G i)) →
      Near W₁ → (∀ i, Near (Ψ i)) → ∀ i, MemLp (weighted (n + 1) r (G i)) 2 (cylinderMeasure d) →
        MemLp (weighted n r W₁) 2 (cylinderMeasure d) → MemLp (weighted n r (Ψ i)) 2 (cylinderMeasure d) →
        ∀ R : ℝ, 1 ≤ R →
        MemLp (weighted 0 r (weightedSource A ν (fun t => cut R t ^ (n + 1)) G W₁ Ψ i)) 2 (cylinderMeasure d) ∧
          mass 0 r (weightedSource A ν (fun t => cut R t ^ (n + 1)) G W₁ Ψ i) ≤
            C * (mass (n + 1) r (G i) + mass n r W₁ + mass n r (Ψ i)) := by
  obtain ⟨C, hC, h⟩ := size_source d m n r hM
  refine ⟨C, hC, fun {ν} hν {A} hA {k} hk hb {G W₁ Ψ} hG h₁ hΨ i m1 m2 m3 R hR => ?_⟩
  have h3 := mass_of_bound (Near.weightedSource (ν := ν) hA ((contDiff_cut R).pow (n + 1)) hG h₁ hΨ i) (a := 0) (r := r)
    (Finset.univ : Finset (Fin 3)) (F := ![weighted (n + 1) r (G i), weighted n r W₁, weighted n r (Ψ i)])
    (c := fun _ => C) (fun j _ => by fin_cases j <;> [exact m1; exact m2; exact m3]) (fun _ _ => hC.le) fun z hz => ?_
  · refine ⟨h3.1, h3.2.trans (le_of_eq ?_)⟩
    rw [← Finset.mul_sum, Fin.sum_univ_three]
    rfl
  · rw [← Finset.mul_sum, Fin.sum_univ_three, weighted, pow_zero, one_mul]
    exact h hν hA hk hb hG h₁ hΨ R hR i z (show z ∈ cylinder d from hz.le)

/-! ## From the weighted solution back to the gradient -/

public theorem cylinder_closure (d : ℕ) : cylinder d ⊆ closure (interior (cylinder d)) := by
  have h : cylinder d = (univ : Set (Point d)) ×ˢ Ici (0 : ℝ) := by
    ext z
    simp [cylinder]
  rw [h, interior_prod_eq, closure_prod_eq, interior_univ, closure_univ, interior_Ici, closure_Ioi]

/-- The bounded weight times a derivative of `f`, when the product of `f` with the weight is known up to a term with
the derivative of the weight. -/
public theorem size_recover (d m n r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ {f g h : LiftFunction d m}, Near f →
    Near g → Near h → ∀ c : ℝ, |c| ≤ 1 →
    EqOn g (fun z => cut R z.2 ^ (n + 1) • f z - (deriv (fun t => cut R t ^ (n + 1)) z.2 * c) • h z) (cylinder d) →
    ∀ j ≤ r, ∀ z ∈ cylinder d, ‖cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z‖ ≤
      ‖iteratedFDeriv ℝ j g z‖ + C * weighted n r h z + C * weighted n r f z := by
  obtain ⟨C₁, hC₁, hw⟩ := jet_weight d r n
  refine ⟨2 ^ r * C₁, by positivity, fun R hR {f g h} hf hg hh c hc he j hj z hz => ?_⟩
  obtain ⟨-, w2, w3⟩ := hw R hR
  have sw : ContDiff ℝ ∞ fun t => cut R t ^ (n + 1) := (contDiff_cut R).pow _
  have sw' : ContDiff ℝ ∞ (deriv fun t => cut R t ^ (n + 1)) := (contDiff_infty_iff_deriv.mp sw).2
  have hz0 : ({z} : Set (Point d × ℝ)) ⊆ cylinder d := singleton_subset_iff.mpr hz
  have nh : Near fun z : Point d × ℝ => deriv (fun t => cut R t ^ (n + 1)) z.2 • c • h z :=
    (Near.depth sw').smul (hh.const_smul c)
  have nw : Near fun z' : Point d × ℝ => cut R z'.2 ^ (n + 1) - cut R z.2 ^ (n + 1) :=
    Near.depth (φ := fun t => cut R t ^ (n + 1) - cut R z.2 ^ (n + 1)) (sw.sub contDiff_const)
  have nf : Near fun z' : Point d × ℝ => (cut R z'.2 ^ (n + 1) - cut R z.2 ^ (n + 1)) • f z' := nw.smul hf
  -- the identity on the cylinder
  have h1 : EqOn (fun z' => cut R z.2 ^ (n + 1) • f z') (fun z' => g z' +
      (deriv (fun t => cut R t ^ (n + 1)) z'.2 • c • h z' - (cut R z'.2 ^ (n + 1) - cut R z.2 ^ (n + 1)) • f z'))
      (cylinder d) := by
    intro z' hz'
    dsimp only
    rw [he hz', sub_smul, smul_smul, sub_add_sub_cancel, sub_sub_cancel]
  have h2 := JetBound.iteratedFDeriv_eqOn_of_eqOn (hf.const_smul _).1 (hg.add (nh.sub nf)).1 h1
    (cylinder_closure d) j hz
  have hcd {u : LiftFunction d m} (hu : Near u) : ContDiffAt ℝ j u z := (hu.at hz).of_le (by exact_mod_cast le_top)
  have h3 : cut R z.2 ^ (n + 1) • iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z +
      iteratedFDeriv ℝ j (fun z' => deriv (fun t => cut R t ^ (n + 1)) z'.2 • c • h z' -
        (cut R z'.2 ^ (n + 1) - cut R z.2 ^ (n + 1)) • f z') z := by
    rw [← iteratedFDeriv_const_smul_apply' (hcd hf), h2]
    exact iteratedFDeriv_add_apply (hcd hg) (hcd (nh.sub nf))
  have b1 : JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r {z} (size r h) (fun z => c • h z) :=
    (((jetBound_size r h (cylinder d)).const_smul hh.1 c).mono fun z _ =>
      mul_le_of_le_one_left (size_nonneg _ _ _) hc).mono_set hz0
  have sn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Point d × ℝ → F} (hu : Near u) :
      SmoothNear {z} u := by
    obtain ⟨U, hU, hs, hd⟩ := hu.1
    exact ⟨U, hU, hz0.trans hs, hd⟩
  have b2 := ((w2.mono_set hz0).smul b1 (sn (Near.depth sw')) (sn (hh.const_smul c))).sub
    ((w3 z hz).smul (jetBound_size r f {z}) (sn nw) (sn hf)) (sn nh) (sn nf)
  have b3 := JetBound.id_iff.mp b2 j hj z rfl
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add_right b3 _).trans (le_of_eq ?_))
  simp only [weighted]
  ring

end BoundaryLayers.WeightedEnergy
