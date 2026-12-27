/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Choices
public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.Support.Extension
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts

/-! Elementary facts for the proof of the main theorem, expansion paper, Section 8.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.ExpMain

variable {d m : ℕ}

/-! ### Admissible families and data -/

public theorem admissibleTo_mono {Ω : SmoothDomain d} {col : Collar Ω} {q H : ℝ} {J k k' σ : ℕ}
    {Hs : ℕ → ℝ} {P : Patches d} (hk : k' ≤ k) (h : AdmissibleTo col q J k H Hs σ P) :
    AdmissibleTo col q J k' H Hs σ P := by
  obtain ⟨Hs', hle, hP⟩ := h
  exact ⟨Hs', fun i hi => hle i (hi.trans hk), hP⟩

public theorem extension_to (Ω : SmoothDomain d) (col : Collar Ω) (hd : 2 ≤ d) (J B : ℕ) (hJB : J ≤ B)
    (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ) :
    ∃ (H' : ℝ) (Hs' : ℕ → ℝ), ∀ (k : ℕ), ∀ q ∈ Ioc (0 : ℝ) 1, ∀ P, AdmissibleTo col q J k H Hs σ P →
      ∃ P', AdmissibleTo col q B k H' Hs' σ P' ∧ Extends J P P' := by
  obtain ⟨Hs₁, hC⟩ := Expansion.Extension.proof Ω col hd
  obtain ⟨H', hk⟩ := hC J B hJB H
  refine ⟨H', fun i => max (Hs i) (Hs₁ i), fun k q hq P hP => ?_⟩
  obtain ⟨Hs'', hle, hP⟩ := hP
  obtain ⟨P', h1, h2⟩ := hk q hq Hs'' σ P hP
  exact ⟨P', ⟨_, fun i hi => max_le_max (hle i hi) le_rfl, h1⟩, h2⟩

public theorem dataBound_mono {Ω : SmoothDomain d} {k k' : ℕ} {N : ℝ} {f : TwoScale d m}
    (hk : k' ≤ k) (h : DataBound Ω k N f) : DataBound Ω k' N f :=
  fun i hi => h i (hi.trans hk)

public theorem boundaryDataBound_mono {Ω : SmoothDomain d} {col : Collar Ω} {k k' : ℕ} {N : ℝ}
    {g : TwoScale d m} (hk : k' ≤ k) (h : BoundaryDataBound col k N g) :
    BoundaryDataBound col k' N g :=
  fun i hi => h i (hi.trans hk)

public theorem coefficientBound_mono {A : Coeff d m} {k k' : ℕ} {M M' : ℝ} (hk : k' ≤ k)
    (hM : M ≤ M') (h : CoefficientBound k M A) : CoefficientBound k' M' A :=
  fun r hr y hy i j α β => (h r (hr.trans hk) y hy i j α β).trans hM

/-- The coefficients `A(x/s)` have bounded derivatives at the scale `s`. -/
public theorem scaledCoeffBound {A : Coeff d m} (hA : SmoothCoefficients A) {k : ℕ} {M s : ℝ}
    (h : CoefficientBound k M A) (hs : 0 < s) (S : Set (Point d)) :
    ScaledCoeffBound k s S M (oscillating A s) := by
  intro i j α β n hn x _
  have h1 := CenterGradient.norm_iteratedFDeriv_scale (U := (univ : Set (Point d))) isOpen_univ
    (f := fun y => A y i j α β) (hA.2 i j α β).contDiffOn 1 (r := s⁻¹) (inv_nonneg.2 hs.le)
    (x := x) (mem_univ _) n
  have h2 : (fun y : Point d => (1 : ℝ) • A (s⁻¹ • y) i j α β) =
      fun y => oscillating A s y i j α β := by
    funext y
    rw [one_smul]
    rfl
  rw [h2, abs_one, one_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hs.le n)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  exact CenterGradient.coefficient_bound_all hA h n hn _ i j α β

/-! ### Smooth functions near the closure -/

public theorem le_on_closure_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S U : Set (Point d)} (hU : IsOpen U) (hSU : closure S ⊆ U) {f : Point d → E}
    (hf : ContDiffOn ℝ ∞ f U) (i : ℕ) {c b : ℝ} (h : ∀ x ∈ S, c * ‖iteratedFDeriv ℝ i f x‖ ≤ b) :
    ∀ x ∈ closure S, c * ‖iteratedFDeriv ℝ i f x‖ ≤ b := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ i f) U :=
    (hf.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hU.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm)
  exact le_on_closure h (continuousOn_const.mul (hcont.mono hSU).norm) continuousOn_const

public theorem contDiffAt_ellipticOp {B : Coeff d m} (hB : ∀ i j α β, ContDiff ℝ ∞ (fun y => B y i j α β))
    {U : Set (Point d)} (hU : IsOpen U) {w : Field d m} (hw : ContDiffOn ℝ ∞ w U) {x : Point d}
    (hx : x ∈ U) : ContDiffAt ℝ ∞ (ellipticOp B w) x := by
  unfold ellipticOp
  refine (ContDiffAt.sum fun i _ => ?_).neg
  have h := CenterGradient.contDiffAt_flux (A := B) (u := w) (x := x)
    (fun i j α β => (hB i j α β).contDiffAt) (hw.contDiffAt (hU.mem_nhds hx)) i
  exact (h.fderiv_right (by simp)).clm_apply contDiffAt_const

public theorem ellipticOp_congr {B : Coeff d m} {v w : Field d m} {x : Point d} (h : v =ᶠ[𝓝 x] w) :
    ellipticOp B v x = ellipticOp B w x := by
  have h1 : ∀ i, flux B v i =ᶠ[𝓝 x] flux B w i := by
    intro i
    filter_upwards [h.eventually_nhds] with y hy
    have hd : ∀ j, derivCoord j v y = derivCoord j w y := fun j => by
      unfold derivCoord
      rw [Filter.EventuallyEq.fderiv_eq hy]
    unfold flux
    simp only [hd]
  unfold ellipticOp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold derivCoord
  rw [(h1 i).fderiv_eq]

/-! ### Bounds in the norm `[.]_a` -/

/-- The value and the weighted derivatives of orders `1, ..., a` at `x` are at most `B`. -/
public structure Br (s δ : ℝ) (a : ℕ) (x : Point d) (B : ℝ) (h : Field d m) : Prop where
  smooth : ContDiffAt ℝ ∞ h x
  value : ‖h x‖ ≤ B
  deriv : ∀ i, 1 ≤ i → i ≤ a → (s + δ) * s ^ (i - 1) * ‖iteratedFDeriv ℝ i h x‖ ≤ B

variable {s δ B B' : ℝ} {a : ℕ} {x : Point d} {h h' : Field d m}

public theorem Br.mono (hh : Br s δ a x B h) (hB : B ≤ B') : Br s δ a x B' h :=
  ⟨hh.smooth, hh.value.trans hB, fun i h1 h2 => (hh.deriv i h1 h2).trans hB⟩

public theorem Br.congr (hh : Br s δ a x B h) (he : h' =ᶠ[𝓝 x] h) : Br s δ a x B h' := by
  refine ⟨hh.smooth.congr_of_eventuallyEq he, he.eq_of_nhds ▸ hh.value, fun i h1 h2 => ?_⟩
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hh.deriv i h1 h2

public theorem Br.add (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hh : Br s δ a x B h) (hh' : Br s δ a x B' h') :
    Br s δ a x (B + B') (fun y => h y + h' y) := by
  refine ⟨hh.smooth.add hh'.smooth, (norm_add_le _ _).trans (add_le_add hh.value hh'.value),
    fun i h1 h2 => ?_⟩
  have hi : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [show (fun y => h y + h' y) = h + h' from rfl,
    iteratedFDeriv_add_apply (hh.smooth.of_le hi) (hh'.smooth.of_le hi)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg (add_nonneg hs hδ)
    (pow_nonneg hs _))).trans ?_
  rw [mul_add]
  exact add_le_add (hh.deriv i h1 h2) (hh'.deriv i h1 h2)

public theorem Br.neg (hh : Br s δ a x B h) : Br s δ a x B (fun y => -h y) := by
  refine ⟨hh.smooth.neg, by rw [norm_neg]; exact hh.value, fun i h1 h2 => ?_⟩
  rw [show (fun y => -h y) = -h from rfl, iteratedFDeriv_neg_apply, norm_neg]
  exact hh.deriv i h1 h2

public theorem Br.sub (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hh : Br s δ a x B h) (hh' : Br s δ a x B' h') :
    Br s δ a x (B + B') (fun y => h y - h' y) := by
  simpa only [sub_eq_add_neg] using hh.add hs hδ hh'.neg

public theorem Br.sum (hs : 0 ≤ s) (hδ : 0 ≤ δ) {ι : Type*} (t : Finset ι) {f : ι → Field d m}
    (hf : ∀ j ∈ t, Br s δ a x B (f j)) : Br s δ a x (t.card * B) (fun y => ∑ j ∈ t, f j y) := by
  have hsm : ContDiffAt ℝ ∞ (fun y => ∑ j ∈ t, f j y) x := ContDiffAt.sum fun j hj => (hf j hj).smooth
  refine ⟨hsm, ?_, fun i h1 h2 => ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => (hf j hj).value).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · have hi : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    refine (mul_le_mul_of_nonneg_left (CenterGradient.norm_iteratedFDeriv_sum_le t f i x
      fun j hj => (hf j hj).smooth.of_le hi) (mul_nonneg (add_nonneg hs hδ) (pow_nonneg hs _))).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => (hf j hj).deriv i h1 h2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Powers of `q` -/

public theorem rpow_quarter {q : ℝ} (hq : 0 ≤ q) (n : ℕ) {t : ℝ} (ht : t = n) :
    (q ^ 4 : ℝ) ^ (t / 4) = q ^ n := by
  rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq, ← Real.rpow_natCast q n, ht]
  congr 1
  push_cast
  ring

public theorem rpow_dim {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (q ^ 4 : ℝ) ^ (-(n : ℝ) / 2) = (q ^ (2 * n))⁻¹ := by
  rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq, ← Real.rpow_natCast q (2 * n),
    ← Real.rpow_neg hq]
  congr 1
  push_cast
  ring

end BoundaryLayers.ExpMain
