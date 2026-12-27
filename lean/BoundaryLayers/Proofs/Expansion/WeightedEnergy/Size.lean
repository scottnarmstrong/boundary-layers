/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Inverse
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weighted norms of all derivatives on the half-cylinder, with the weight `(1+t)^a`, and the bound of the inverse
in these norms. Expansion paper, (6.8). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sum of the norms of all derivatives of order at most `r`. -/
@[expose] public def size (r : ℕ) (f : Point d × ℝ → E) (z : Point d × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ j f z‖

/-- The derivatives of order at most `r`, with the weight `(1+t)^a`. -/
@[expose] public def weighted (a r : ℕ) (f : Point d × ℝ → E) (z : Point d × ℝ) : ℝ := (1 + z.2) ^ a * size r f z

/-- The norm of `weighted a r f` in `L²`. -/
@[expose] public def mass (a r : ℕ) (f : Point d × ℝ → E) : ℝ := normLp 2 (cylinderMeasure d) (weighted a r f)

public theorem size_nonneg (r : ℕ) (f : Point d × ℝ → E) (z : Point d × ℝ) : 0 ≤ size r f z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

public theorem mass_nonneg (a r : ℕ) (f : Point d × ℝ → E) : 0 ≤ mass a r f := lpNorm_nonneg

public theorem norm_le_size {j r : ℕ} (hj : j ≤ r) (f : Point d × ℝ → E) (z : Point d × ℝ) :
    ‖iteratedFDeriv ℝ j f z‖ ≤ size r f z :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

public theorem size_mono {r r' : ℕ} (h : r ≤ r') (f : Point d × ℝ → E) (z : Point d × ℝ) :
    size r f z ≤ size r' f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _

public theorem jetBound_size (r : ℕ) (f : Point d × ℝ → E) (S : Set (Point d × ℝ)) :
    JetBound (ContinuousLinearMap.id ℝ _) r S (size r f) f :=
  JetBound.id_iff.mpr fun _ hi z _ => norm_le_size hi f z

public theorem size_le_of_jetBound {r : ℕ} {f : Point d × ℝ → E} {S : Set (Point d × ℝ)} {B : Point d × ℝ → ℝ}
    (h : JetBound (ContinuousLinearMap.id ℝ _) r S B f) {z : Point d × ℝ} (hz : z ∈ S) :
    size r f z ≤ (r + 1) * B z := by
  have h1 (j : ℕ) (hj : j ∈ Finset.range (r + 1)) : ‖iteratedFDeriv ℝ j f z‖ ≤ B z :=
    JetBound.id_iff.mp h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) z hz
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## Measurability -/

public theorem ae_pos (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 := by
  have h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
  exact Measure.quasiMeasurePreserving_snd.ae h

omit [NormedSpace ℝ E] in
private theorem measurable_of_continuousOn {f : Point d × ℝ → E} (hf : ContinuousOn f (cylinder d))
    [SecondCountableTopologyEither (Point d × ℝ) E] : AEStronglyMeasurable f (cylinderMeasure d) := by
  have he : cylinderMeasure d = (volume.prod volume).restrict (cell d ×ˢ Ioi (0 : ℝ)) := by
    rw [cylinderMeasure, torus, Measure.prod_restrict]
  rw [he]
  exact (hf.mono fun z hz => (show (0 : ℝ) < z.2 from hz.2).le).aestronglyMeasurable
    (cellMeasurable.prod measurableSet_Ioi)

public theorem Near.continuousOn_iterated {f : Point d × ℝ → E} (hf : Near f) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) (cylinder d) := fun _ hz =>
  ((hf.at hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt

public theorem Near.measurable_moment {f : Point d × ℝ → E} (hf : Near f) (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ) :
    AEStronglyMeasurable (fun z => φ z.2 • iteratedFDeriv ℝ j f z) (cylinderMeasure d) :=
  measurable_of_continuousOn ((hφ.comp continuous_snd).continuousOn.smul (hf.continuousOn_iterated j))

public theorem Near.measurable_weighted {f : Point d × ℝ → E} (hf : Near f) (a r : ℕ) :
    AEStronglyMeasurable (weighted a r f) (cylinderMeasure d) :=
  measurable_of_continuousOn (ContinuousOn.mul (by fun_prop)
    (continuousOn_finsetSum _ fun j _ => (hf.continuousOn_iterated j).norm))

/-! ## Domination -/

private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

omit [NormedSpace ℝ E] in
/-- A function bounded by a sum of square integrable functions is square integrable, with the sum of the norms as a
bound. -/
public theorem majorant {ι : Type*} (s : Finset ι) {g : Point d × ℝ → E} {h : ι → Point d × ℝ → ℝ} (c : ι → ℝ)
    (hg : AEStronglyMeasurable g (cylinderMeasure d)) (hh : ∀ i ∈ s, MemLp (h i) 2 (cylinderMeasure d))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hle : ∀ z, 0 < z.2 → ‖g z‖ ≤ ∑ i ∈ s, c i * h i z) :
    MemLp g 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) g ≤ ∑ i ∈ s, c i * normLp 2 (cylinderMeasure d) (h i) := by
  have h1 : MemLp (fun z => ∑ i ∈ s, c i * h i z) 2 (cylinderMeasure d) :=
    memLp_finsetSum _ fun i hi => (hh i hi).const_mul (c i)
  have h2 : ∀ᵐ z ∂cylinderMeasure d, ‖g z‖ ≤ ‖∑ i ∈ s, c i * h i z‖ :=
    (ae_pos d).mono fun z hz => (hle z hz).trans (le_abs_self _)
  have h3 : MemLp g 2 (cylinderMeasure d) := h1.mono hg h2
  refine ⟨h3, ?_⟩
  have h4 : eLpNorm g 2 (cylinderMeasure d) ≤ ∑ i ∈ s, eLpNorm (fun z => c i * h i z) 2 (cylinderMeasure d) := by
    refine (eLpNorm_mono_ae hg h2).trans ?_
    have h5 : (fun z => ∑ i ∈ s, c i * h i z) = ∑ i ∈ s, fun z => c i * h i z := by
      funext z
      rw [Finset.sum_apply]
    rw [h5]
    exact eLpNorm_sum_le (by norm_num)
  have h6 (i) (hi : i ∈ s) : (eLpNorm (fun z => c i * h i z) 2 (cylinderMeasure d)).toReal =
      c i * normLp 2 (cylinderMeasure d) (h i) := by
    have h7 := lpNorm_const_smul (p := 2) (c i) (h i) (cylinderMeasure d)
    rw [coe_nnnorm, Real.norm_of_nonneg (hc i hi)] at h7
    rw [normLp, exponent_two]
    exact h7
  rw [normLp, exponent_two]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i hi => ((hh i hi).const_mul (c i)).eLpNorm_ne_top)
    h4).trans (le_of_eq ?_)
  rw [ENNReal.toReal_sum fun i hi => ((hh i hi).const_mul (c i)).eLpNorm_ne_top]
  exact Finset.sum_congr rfl h6

/-! ## Moments and masses -/

/-- The moments with weights at most `t^a` are bounded by the mass. -/
public theorem moment_le_mass {f : Point d × ℝ → E} (hf : Near f) {a b r j : ℕ} (hb : b ≤ a) (hj : j ≤ r)
    (h : MemLp (weighted a r f) 2 (cylinderMeasure d)) :
    MemLp (fun z => z.2 ^ b • iteratedFDeriv ℝ j f z) 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) (fun z => z.2 ^ b • iteratedFDeriv ℝ j f z) ≤ mass a r f := by
  have := majorant (Finset.univ : Finset Unit) (g := fun z => z.2 ^ b • iteratedFDeriv ℝ j f z)
    (h := fun _ => weighted a r f) (fun _ => 1) (hf.measurable_moment (fun t => t ^ b) (by fun_prop) j)
    (fun _ _ => h) (fun _ _ => zero_le_one) fun z hz => ?_
  · simpa [mass] using this
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, weighted]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz.le _)]
    have h1 : z.2 ^ b ≤ (1 + z.2) ^ a := calc
      z.2 ^ b ≤ (1 + z.2) ^ b := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hb
    exact mul_le_mul h1 (norm_le_size hj f z) (norm_nonneg _) (pow_nonneg (by linarith) _)

/-- The mass is bounded by the moments with the weights `t^b`, `b ≤ a`. -/
public theorem mass_le_moments {f : Point d × ℝ → E} (hf : Near f) (a r : ℕ)
    (h : ∀ b ≤ a, ∀ j ≤ r, MemLp (fun z => z.2 ^ b • iteratedFDeriv ℝ j f z) 2 (cylinderMeasure d)) :
    MemLp (weighted a r f) 2 (cylinderMeasure d) ∧
      mass a r f ≤ 2 ^ a * ∑ b ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (r + 1),
        normLp 2 (cylinderMeasure d) (fun z => z.2 ^ b • iteratedFDeriv ℝ j f z) := by
  have hmem (p : ℕ × ℕ) (hp : p ∈ Finset.range (a + 1) ×ˢ Finset.range (r + 1)) :
      MemLp (fun z => ‖z.2 ^ p.1 • iteratedFDeriv ℝ p.2 f z‖) 2 (cylinderMeasure d) := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact (h p.1 (by omega) p.2 (by omega)).norm
  have h1 := majorant (Finset.range (a + 1) ×ˢ Finset.range (r + 1)) (g := weighted a r f)
    (h := fun p z => ‖z.2 ^ p.1 • iteratedFDeriv ℝ p.2 f z‖) (fun _ => 2 ^ a) (hf.measurable_weighted a r) hmem
    (fun _ _ => by positivity) fun z hz => ?_
  · refine ⟨h1.1, h1.2.trans (le_of_eq ?_)⟩
    rw [← Finset.mul_sum, Finset.sum_product]
    refine congrArg _ (Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun j hj => ?_)
    exact lpNorm_norm (h b (by simpa [Nat.lt_succ_iff] using hb) j
      (by simpa [Nat.lt_succ_iff] using hj)).aestronglyMeasurable _
  · have hs := size_nonneg r f z
    have h2 : (1 + z.2) ^ a ≤ ∑ b ∈ Finset.range (a + 1), 2 ^ a * z.2 ^ b := by
      rw [add_comm, add_pow]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [one_pow, mul_one, mul_comm]
      gcongr
      exact_mod_cast Nat.choose_le_two_pow a b
    rw [weighted, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hs), Finset.sum_product]
    refine (mul_le_mul_of_nonneg_right h2 hs).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [size, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz.le _)]
    ring

/-! ## Derivatives in fixed directions -/

public theorem size_dir_le {f : Point d × ℝ → E} (hf : Near f) (r : ℕ) {v : Point d × ℝ} (hv : ‖v‖ ≤ 1)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) : size r (fun z => fderiv ℝ f z v) z ≤ size (r + 1) f z := by
  have h1 (j : ℕ) : ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ f z v) z‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f z‖ := by
    have hd : ContDiffAt ℝ j (fderiv ℝ f) z := (hf.at hz).fderiv_right (by exact_mod_cast le_top)
    refine (norm_iteratedFDeriv_clm_apply_const hd le_rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_of_le_one_left (norm_nonneg _) hv
  unfold size
  rw [Finset.sum_range_succ' _ (r + 1)]
  exact (Finset.sum_le_sum fun j _ => h1 j).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- The coordinate directions of the phase and of the depth. -/
@[expose] public def axis (l : Fin d ⊕ Unit) : Point d × ℝ :=
  Sum.elim (fun i => (basis i, 0)) (fun _ => (0, 1)) l

public theorem norm_axis_le (l : Fin d ⊕ Unit) : ‖(axis l : Point d × ℝ)‖ ≤ 1 := by
  cases l <;> simp [axis, Prod.norm_def, basis]

/-- All derivatives are controlled by derivatives in the coordinate directions. -/
public theorem size_succ_le (d r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {u : Point d × ℝ → E}, Near u → ∀ z ∈ cylinder d,
    size (r + 1) u z ≤ C * (‖u z‖ + ∑ l : Fin d ⊕ Unit, size r (fun z => fderiv ℝ u z (axis l)) z) := by
  let b : Module.Basis (Fin d ⊕ Unit) ℝ (Point d × ℝ) :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis).prod (Module.Basis.singleton Unit ℝ)
  have hb (l : Fin d ⊕ Unit) : b l = axis l := by
    cases l <;> simp [b, axis, basis]
  refine ⟨((r + 1 : ℕ) + 1) * JetBound.basisConstant b, mul_pos (by positivity)
    (zero_lt_one.trans_le (JetBound.one_le_basisConstant b)), fun {u} hu z hz => ?_⟩
  let B := ‖u z‖ + ∑ l : Fin d ⊕ Unit, size r (fun z => fderiv ℝ u z (axis l)) z
  have hu' : SmoothNear {z} u := by
    obtain ⟨U, hU, hs, h⟩ := hu.1
    exact ⟨U, hU, singleton_subset_iff.mpr (hs hz), h⟩
  have h0 : JetBound (ContinuousLinearMap.id ℝ _) 0 {z} (fun _ => B) u := by
    rw [JetBound.zero_order_iff]
    rintro w rfl
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => size_nonneg _ _ _)
  have h1 (l) : JetBound (ContinuousLinearMap.id ℝ _) r {z} (fun _ => B)
      (fun z => fderiv ℝ u z (ContinuousLinearMap.id ℝ _ (b l))) := by
    rw [ContinuousLinearMap.id_apply, hb]
    refine (jetBound_size r _ _).mono ?_
    rintro w rfl
    exact (Finset.single_le_sum (f := fun l => size r (fun z => fderiv ℝ u z (axis l)) w)
      (fun _ _ => size_nonneg _ _ _) (Finset.mem_univ l)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h2 := size_le_of_jetBound (JetBound.succ_of_fderiv b h0 h1 hu') (mem_singleton z)
  exact h2.trans (le_of_eq (by simp only [B]; ring))

/-! ## The inverse -/

private theorem eLpNorm_le_of_sq {f g : Point d × ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f (cylinderMeasure d)) (hg : AEStronglyMeasurable g (cylinderMeasure d))
    (h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂cylinderMeasure d ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂cylinderMeasure d) :
    eLpNorm f 2 (cylinderMeasure d) ≤ ENNReal.ofReal c * eLpNorm g 2 (cylinderMeasure d) := by
  have he (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    exact_mod_cast ENNReal.rpow_natCast _ 2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, he]
  have hr : ENNReal.ofReal c = ENNReal.ofReal (c ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
  rw [hr, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private instance : SFinite (torus d) := by unfold torus; infer_instance

/-- The bound on one period, integrated over the depth with a weight. -/
private theorem slices_bound {f g : Point d × ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (cylinder d))
    (hg : ContinuousOn g (cylinder d))
    (h : ∀ t, 0 < t → average (fun y => f (y, t) ^ 2) ≤ c ^ 2 * average fun y => g (y, t) ^ 2) (a : ℕ) :
    ∫⁻ z, ENNReal.ofReal (((1 + z.2) ^ a * f z) ^ 2) ∂cylinderMeasure d ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ z, ENNReal.ofReal (((1 + z.2) ^ a * g z) ^ 2) ∂cylinderMeasure d := by
  have hm {f : Point d × ℝ → ℝ} (hf : ContinuousOn f (cylinder d)) :
      AEMeasurable (fun z => ENNReal.ofReal (((1 + z.2) ^ a * f z) ^ 2)) (cylinderMeasure d) :=
    ((measurable_of_continuousOn (f := fun z => ((1 + z.2) ^ a * f z) ^ 2)
      ((ContinuousOn.mul (by fun_prop) hf).pow 2)).aemeasurable).ennreal_ofReal
  have hi {f : Point d × ℝ → ℝ} (hf : ContinuousOn f (cylinder d)) {t : ℝ} (ht : 0 < t) :
      ∫⁻ y, ENNReal.ofReal (((1 + t) ^ a * f (y, t)) ^ 2) ∂torus d =
        ENNReal.ofReal (((1 + t) ^ a) ^ 2 * average fun y => f (y, t) ^ 2) := by
    have hc : Continuous fun y => f (y, t) := continuousOn_univ.mp
      (hf.comp (by fun_prop : ContinuousOn (fun y : Point d => (y, t)) univ) fun _ _ => ht.le)
    have hint : Integrable (fun y => ((1 + t) ^ a * f (y, t)) ^ 2) (torus d) :=
      (((continuous_const.mul hc).pow 2).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => sq_nonneg _), average, ← integral_const_mul]
    simp only [mul_pow]
  rw [cylinderMeasure, lintegral_prod_symm _ (hm hf), lintegral_prod_symm _ (hm hg),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  dsimp only
  rw [hi hf ht, hi hg ht, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((1 + t) ^ a) ^ 2 * average (fun y => f (y, t) ^ 2)
      ≤ ((1 + t) ^ a) ^ 2 * (c ^ 2 * average fun y => g (y, t) ^ 2) :=
        mul_le_mul_of_nonneg_left (h t ht) (sq_nonneg _)
    _ = _ := by ring

variable {H T : ℝ} {σ : ℕ} {ν : Point d}

private theorem inverse_order_zero (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) {i : Fin d}
    {f u : LiftFunction d m} (hf : Near f) (hu : IsInverse ν i f u) (a : ℕ)
    (h : MemLp (weighted a σ f) 2 (cylinderMeasure d)) :
    MemLp (fun z => (1 + z.2) ^ a * ‖u z‖) 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) (fun z => (1 + z.2) ^ a * ‖u z‖) ≤ (H * T * d ^ σ) * mass a σ f := by
  have hc : 0 ≤ H * T * (d : ℝ) ^ σ := by positivity
  have hdσ : (d : ℝ) ^ σ ≤ ((d : ℝ) ^ σ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero (d ^ σ)
  have huc : ContinuousOn (fun z => ‖u z‖) (cylinder d) := fun z hz =>
    ((hu.1.at hz).continuousAt.norm).continuousWithinAt
  have hfc : ContinuousOn (size σ f) (cylinder d) :=
    continuousOn_finsetSum _ fun j _ => (hf.continuousOn_iterated j).norm
  have hfσ (t : ℝ) (ht : 0 < t) : average (fun y => ‖u (y, t)‖ ^ 2) ≤
      (H * T * (d : ℝ) ^ σ) ^ 2 * average fun y => size σ f (y, t) ^ 2 := by
    refine (hu.slice_bound hH hT gap hf ht.le).trans ?_
    have hcont {g : Point d × ℝ → ℝ} (hg : ContinuousOn g (cylinder d)) :
        Integrable (fun y => g (y, t) ^ 2) (torus d) := by
      have hc : Continuous fun y => g (y, t) := continuousOn_univ.mp
        (hg.comp (by fun_prop : ContinuousOn (fun y : Point d => (y, t)) univ) fun _ _ => ht.le)
      exact ((hc.pow 2).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
    have h1 : average (fun y => ‖iteratedFDeriv ℝ σ f (y, t)‖ ^ 2) ≤ average fun y => size σ f (y, t) ^ 2 :=
      integral_mono (hcont (hf.continuousOn_iterated σ).norm) (hcont hfc) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_size le_rfl f (y, t)) 2
    have h2 : 0 ≤ average fun y => size σ f (y, t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h3 : 0 ≤ average fun y => ‖iteratedFDeriv ℝ σ f (y, t)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [mul_pow (H * T)]
    gcongr
  have hum : AEStronglyMeasurable (fun z => (1 + z.2) ^ a * ‖u z‖) (cylinderMeasure d) :=
    measurable_of_continuousOn (ContinuousOn.mul (by fun_prop) huc)
  have hle := eLpNorm_le_of_sq hc hum h.aestronglyMeasurable (slices_bound huc hfc hfσ a)
  have hfin : ENNReal.ofReal (H * T * (d : ℝ) ^ σ) * eLpNorm (weighted a σ f) 2 (cylinderMeasure d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.eLpNorm_ne_top
  have hmem : MemLp (fun z => (1 + z.2) ^ a * ‖u z‖) 2 (cylinderMeasure d) := hle.trans_lt hfin.lt_top
  refine ⟨hmem, ?_⟩
  have h3 := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h3
  rw [mass, normLp, normLp, exponent_two]
  exact h3

/-- The inverse costs one factor `H T` and `σ` derivatives, with every weight. -/
public theorem inverse_mass (d m σ r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {H T : ℝ} {ν : Point d}, 1 ≤ H → 1 ≤ T →
    ModeGap H σ ν T → ∀ {i : Fin d} {f u : LiftFunction d m}, Near f → IsInverse ν i f u → ∀ a : ℕ,
      MemLp (weighted a (r + σ) f) 2 (cylinderMeasure d) →
        MemLp (weighted a r u) 2 (cylinderMeasure d) ∧ mass a r u ≤ C * (H * T) * mass a (r + σ) f := by
  induction r with
  | zero =>
    refine ⟨(d : ℝ) ^ σ + 1, by positivity, fun {H T ν} hH hT gap {i f u} hf hu a h => ?_⟩
    rw [Nat.zero_add] at h ⊢
    obtain ⟨h1, h2⟩ := inverse_order_zero hH hT gap hf hu a h
    have he : weighted a 0 u = fun z => (1 + z.2) ^ a * ‖u z‖ := by
      funext z
      simp [weighted, size]
    rw [mass, he]
    refine ⟨h1, h2.trans ?_⟩
    have h3 := mass_nonneg a σ f
    have h4 : 0 ≤ H * T := by positivity
    calc H * T * (d : ℝ) ^ σ * mass a σ f ≤ H * T * ((d : ℝ) ^ σ + 1) * mass a σ f := by gcongr; linarith
      _ = _ := by ring
  | succ r ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C', hC', hs⟩ := size_succ_le (E := Value m) d r
    refine ⟨C' * ((d : ℝ) ^ σ + (d + 1) * C), by positivity, fun {H T ν} hH hT gap {i f u} hf hu a h => ?_⟩
    have hHT : 0 ≤ H * T := by positivity
    have hmono (r' : ℕ) (hr : r' ≤ r + 1 + σ) (g : LiftFunction d m) (hg : Near g)
        (hle : ∀ z ∈ cylinder d, size r' g z ≤ size (r + 1 + σ) f z) :
        MemLp (weighted a r' g) 2 (cylinderMeasure d) ∧ mass a r' g ≤ mass a (r + 1 + σ) f := by
      have := majorant (Finset.univ : Finset Unit) (h := fun _ => weighted a (r + 1 + σ) f) (fun _ => 1)
        (hg.measurable_weighted a r') (fun _ _ => h) (fun _ _ => zero_le_one) fun z hz => ?_
      · simpa [mass] using this
      · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, weighted]
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (size_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_left (hle z hz.le) (pow_nonneg (by linarith) _)
    obtain ⟨h0, h0'⟩ := hmono σ (by omega) f hf fun z _ => size_mono (by omega) f z
    obtain ⟨h1, h2⟩ := inverse_order_zero hH hT gap hf hu a h0
    have h3 (l : Fin d ⊕ Unit) := hmono (r + σ) (by omega) _ (hf.dir (axis l)) fun z hz => by
      rw [show r + 1 + σ = r + σ + 1 by omega]
      exact size_dir_le hf (r + σ) (norm_axis_le l) hz
    have h4 (l : Fin d ⊕ Unit) := ih hH hT gap (hf.dir (axis l)) (hu.dir hH hT gap hf (axis l)) a (h3 l).1
    let hh : Option (Fin d ⊕ Unit) → Point d × ℝ → ℝ := fun o =>
      o.elim (fun z => (1 + z.2) ^ a * ‖u z‖) fun l => weighted a r fun z => fderiv ℝ u z (axis l)
    have h5 := majorant (Finset.univ : Finset (Option (Fin d ⊕ Unit))) (g := weighted a (r + 1) u) (h := hh)
      (fun _ => C') (hu.1.measurable_weighted a (r + 1))
      (fun o _ => by cases o with
        | none => exact h1
        | some l => exact (h4 l).1) (fun _ _ => hC'.le) fun z hz => ?_
    · refine ⟨h5.1, h5.2.trans ?_⟩
      rw [Fintype.sum_option]
      have h6 : normLp 2 (cylinderMeasure d) (hh none) ≤ (H * T * d ^ σ) * mass a (r + 1 + σ) f :=
        h2.trans (by gcongr)
      have h7 (l : Fin d ⊕ Unit) : normLp 2 (cylinderMeasure d) (hh (some l)) ≤
          C * (H * T) * mass a (r + 1 + σ) f :=
        (h4 l).2.trans (mul_le_mul_of_nonneg_left (h3 l).2 (by positivity))
      calc _ ≤ C' * ((H * T * d ^ σ) * mass a (r + 1 + σ) f) +
            ∑ _l : Fin d ⊕ Unit, C' * (C * (H * T) * mass a (r + 1 + σ) f) := by
              gcongr with l _
              exact h7 l
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
            nsmul_eq_mul]
          push_cast
          ring
    · have hw : 0 ≤ (1 + z.2) ^ a := pow_nonneg (by linarith) _
      rw [weighted, Real.norm_of_nonneg (mul_nonneg hw (size_nonneg _ _ _)), Fintype.sum_option]
      refine (mul_le_mul_of_nonneg_left (hs hu.1 z hz.le) hw).trans (le_of_eq ?_)
      simp only [hh, Option.elim, weighted, ← Finset.mul_sum]
      ring

end BoundaryLayers.WeightedEnergy
