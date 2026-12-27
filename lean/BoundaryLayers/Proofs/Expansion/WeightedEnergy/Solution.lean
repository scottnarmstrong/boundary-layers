/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Size
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.FreePart
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import all BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.BdryGraphFlux

/-! The solution multiplied by a weight in the depth solves a half-space problem again, after a correction of its
free part. The new source contains the derivative of the weight only together with functions which the mode gap
controls. Expansion paper, Lemma 6.3, Step 3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ} {ν : Point d}

/-! ## Integration of the free part along `ν` -/

private def ray (ν : Point d) : (Point d × ℝ) × ℝ →L[ℝ] Point d × ℝ :=
  ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.fst ℝ (Point d × ℝ) ℝ) -
      (ContinuousLinearMap.snd ℝ (Point d × ℝ) ℝ).smulRight ν).prod (ContinuousLinearMap.snd ℝ (Point d × ℝ) ℝ)

private theorem ray_apply (ν : Point d) (x : Point d × ℝ) (s : ℝ) : ray ν (x, s) = (x.1 - s • ν, s) := rfl

private def tilt (ν : Point d) : Point d × ℝ →L[ℝ] Point d × ℝ :=
  (ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).prod
    (ContinuousLinearMap.snd ℝ (Point d) ℝ)

private theorem tilt_apply (ν : Point d) (z : Point d × ℝ) : tilt ν z = (z.1 + z.2 • ν, z.2) := rfl

/-- For a function which is constant orthogonal to `ν` there is `Q` with `D Q = -ν φ W₀` and `Q = 0` at `t = 0`. -/
private theorem exists_transport {W₀ : LiftFunction d m} (h₀ : Near W₀)
    (hfree : ∀ v, inner ℝ ν v = 0 → ∀ z ∈ cylinder d, fderiv ℝ W₀ z (v, 0) = 0) (hν : ‖ν‖ = 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ Q : LiftFunction d m, Near Q ∧ (∀ y, Q (y, 0) = 0) ∧
      ∀ j, ∀ z ∈ cylinder d, phaseD ν j Q z = -(ν j * φ z.2) • W₀ z := by
  obtain ⟨U₀, hU₀, hsub₀, hs₀⟩ := h₀.1
  let g : (Point d × ℝ) × ℝ → Value m := fun p => φ p.2 • W₀ (ray ν p)
  let U : Set ((Point d × ℝ) × ℝ) := ray ν ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage (ray ν).continuous
  have hg : ContDiffOn ℝ ∞ g U :=
    (hφ.comp contDiff_snd).contDiffOn.smul (hs₀.comp (ray ν).contDiff.contDiffOn fun _ h => h)
  let S : Set (Point d × ℝ) :=
    {x | ∀ τ ∈ Icc (0 : ℝ) 1, (x, τ) ∈ (fun p : (Point d × ℝ) × ℝ => (p.1, p.2 * p.1.2)) ⁻¹' U}
  have hS : IsOpen S := isOpen_segmentDomain isCompact_Icc (hU.preimage (by fun_prop))
  have hcS : cylinder d ⊆ S := fun x hx τ hτ => hsub₀ (mul_nonneg hτ.1 hx)
  have hSU : ∀ x ∈ S, ∀ s ∈ uIcc 0 x.2, (x, s) ∈ U := by
    intro x hx s hs
    by_cases h0 : x.2 = 0
    · rw [h0, uIcc_self, mem_singleton_iff] at hs
      have h1 := hx 0 ⟨le_rfl, zero_le_one⟩
      simpa [hs] using h1
    · have h1 : s / x.2 ∈ Icc (0 : ℝ) 1 := by
        rcases le_total 0 x.2 with h | h
        · rw [uIcc_of_le h] at hs
          have hp : 0 < x.2 := lt_of_le_of_ne h (Ne.symm h0)
          exact ⟨div_nonneg hs.1 h, (div_le_one hp).mpr hs.2⟩
        · rw [uIcc_of_ge h] at hs
          have hp : x.2 < 0 := lt_of_le_of_ne h h0
          exact ⟨div_nonneg_of_nonpos hs.2 h, (div_le_one_of_neg hp).mpr hs.1⟩
      have h2 := hx _ h1
      change (x, s / x.2 * x.2) ∈ U at h2
      rwa [div_mul_cancel₀ _ h0] at h2
  obtain ⟨hq, hdq⟩ := graphIntegralCalculus (h := fun x : Point d × ℝ => x.2) hU hS hg contDiff_snd hSU
  let q : LiftFunction d m := fun x => ∫ s in (0 : ℝ)..x.2, g (x, s)
  let Q : LiftFunction d m := fun z => q (tilt ν z)
  have hq' : ContDiffOn ℝ ∞ q S := hq
  have hQ : SmoothNear (cylinder d) Q := ⟨tilt ν ⁻¹' S, hS.preimage (tilt ν).continuous, fun z hz => hcS hz,
    hq'.comp (tilt ν).contDiff.contDiffOn fun _ h => h⟩
  refine ⟨Q, ⟨hQ, fun t ht y k => ?_⟩, fun y => by simp [Q, q, tilt_apply], fun j z hz => ?_⟩
  · change (∫ s in (0 : ℝ)..t, φ s • W₀ (y + lattice k + t • ν - s • ν, s)) =
      ∫ s in (0 : ℝ)..t, φ s • W₀ (y + t • ν - s • ν, s)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    rw [show y + lattice k + t • ν - s • ν = y + t • ν - s • ν + lattice k by abel]
    exact congrArg _ (h₀.2 s hs.1 _ k)
  · have hz' : tilt ν z ∈ cylinder d := hz
    have hd : HasFDerivAt Q ((fderiv ℝ q (tilt ν z)).comp (tilt ν)) z :=
      ((hq'.contDiffAt (hS.mem_nhds (hcS hz'))).differentiableAt (by simp)).hasFDerivAt.comp z (tilt ν).hasFDerivAt
    have hinner : inner ℝ ν (basis j + (-ν j) • ν) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
      simp [basis, EuclideanSpace.inner_single_right]
    have hint : ∀ s ∈ uIcc 0 (tilt ν z).2, fderiv ℝ g (tilt ν z, s) (tilt ν (basis j, -ν j), 0) = 0 := by
      intro s hs
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hz'] at hs; exact hs.1
      have h1 : HasFDerivAt (fun p => W₀ (ray ν p)) ((fderiv ℝ W₀ (ray ν (tilt ν z, s))).comp (ray ν)) (tilt ν z, s) :=
        ((h₀.at (show ray ν (tilt ν z, s) ∈ cylinder d from hs0)).differentiableAt
          (by simp)).hasFDerivAt.comp _ (ray ν).hasFDerivAt
      have h2 : HasFDerivAt (fun p : (Point d × ℝ) × ℝ => φ p.2)
          ((fderiv ℝ φ s).comp (ContinuousLinearMap.snd ℝ (Point d × ℝ) ℝ)) (tilt ν z, s) :=
        HasFDerivAt.comp (g := φ) (tilt ν z, s) (hφ.differentiable (by simp) s).hasFDerivAt hasFDerivAt_snd
      have h3 : HasFDerivAt g _ (tilt ν z, s) := h2.smul h1
      rw [h3.fderiv]
      have h4 := hfree _ hinner (ray ν (tilt ν z, s)) hs0
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', map_zero, zero_smul, add_zero, ray_apply, tilt_apply, sub_zero] at h4 ⊢
      rw [h4, smul_zero]
    change fderiv ℝ Q z (basis j, -ν j) = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hdq _ (hcS hz') _,
      intervalIntegral.integral_congr hint, intervalIntegral.integral_zero, add_zero]
    have h5 : fderiv ℝ (fun x : Point d × ℝ => x.2) (tilt ν z) (tilt ν (basis j, -ν j)) = -ν j := by
      rw [fderiv_snd]
      rfl
    have h6 : g (tilt ν z, (tilt ν z).2) = φ z.2 • W₀ z := by
      simp only [g, ray_apply, tilt_apply, add_sub_cancel_right]
    rw [h5, h6, smul_smul, neg_mul]

/-! ## The action of the coefficients -/

/-- The entries of the tensor act on the components. -/
private def entry (α β : Fin m) : Value m →L[ℝ] Value m :=
  (PiLp.proj 2 (fun _ : Fin m => ℝ) β).smulRight (EuclideanSpace.single α (1 : ℝ))

private theorem act_eq_sum (A : Tensor d m) (X : Fin d → Value m) (i : Fin d) :
    act A X i = ∑ j, ∑ α, ∑ β, A i j α β • entry α β (X j) := by
  ext γ
  simp only [act, vec, entry, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.single_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single γ (fun α _ hα => Finset.sum_eq_zero fun β _ => by simp [Ne.symm hα]) (by simp)]
  simp

public theorem Near.act {A : Coeff d m} (hA : SmoothCoefficients A) {X : Fin d → LiftFunction d m}
    (hX : ∀ j, Near (X j)) (i : Fin d) : Near fun z => BoundaryLayers.act (A z.1) (fun j => X j z) i := by
  simp only [act_eq_sum]
  exact Near.sum _ fun j _ => Near.sum _ fun α _ => Near.sum _ fun β _ =>
    (Near.phase (a := fun y => A y i j α β) ⟨hA.2 i j α β, fun y k =>
      congrArg (fun B : Tensor d m => B i j α β) (hA.1 y k)⟩).smul ((hX j).clm _)

private theorem act_combination (A : Tensor d m) (X Y : Fin d → Value m) (a b : ℝ) (i : Fin d) :
    act A (fun j => a • X j - b • Y j) i = a • act A X i - b • act A Y i := by
  simp only [act_eq_sum, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => smul_comm _ _ _

/-! ## Multiplication by a weight -/

private theorem phaseD_depth_smul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : LiftFunction d m} (hf : Near f) (i : Fin d)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    phaseD ν i (fun z => φ z.2 • f z) z = φ z.2 • phaseD ν i f z - (ν i * deriv φ z.2) • f z := by
  have h1 : HasFDerivAt (fun z : Point d × ℝ => φ z.2) (deriv φ z.2 • ContinuousLinearMap.snd ℝ (Point d) ℝ) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := φ) z (hφ.differentiable (by simp) z.2).hasDerivAt hasFDerivAt_snd
  have h2 := h1.fun_smul ((hf.at hz).differentiableAt (by simp)).hasFDerivAt
  unfold phaseD
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

private theorem phaseD_congr {f g : LiftFunction d m} (hf : Near f) (hg : Near g) (h : EqOn f g (cylinder d))
    (i : Fin d) : EqOn (phaseD ν i f) (phaseD ν i g) (cylinder d) := fun _ hz =>
  congrArg (fun L : Point d × ℝ →L[ℝ] Value m => L (basis i, -ν i)) (fderiv_eqOn hf.1 hg.1 h hz)

private theorem phaseD_add {f g : LiftFunction d m} (hf : Near f) (hg : Near g) (i : Fin d)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    phaseD ν i (fun z => f z + g z) z = phaseD ν i f z + phaseD ν i g z := by
  unfold phaseD
  rw [fderiv_fun_add ((hf.at hz).differentiableAt (by simp)) ((hg.at hz).differentiableAt (by simp)), add_apply]

private theorem phaseD_sub {f g : LiftFunction d m} (hf : Near f) (hg : Near g) (i : Fin d)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    phaseD ν i (fun z => f z - g z) z = phaseD ν i f z - phaseD ν i g z := by
  unfold phaseD
  rw [fderiv_fun_sub ((hf.at hz).differentiableAt (by simp)) ((hg.at hz).differentiableAt (by simp)), sub_apply]

/-- The normal component of the flux. -/
@[expose] public def normalFlux (A : Coeff d m) (ν : Point d) (G : Fin d → LiftFunction d m) (W : LiftFunction d m)
    (z : Point d × ℝ) : Value m :=
  ∑ i, ν i • (act (A z.1) (fun j => phaseD ν j W z) i + G i z)

/-- The source of the equation for the solution with the weight `φ`. -/
@[expose] public def weightedSource (A : Coeff d m) (ν : Point d) (φ : ℝ → ℝ) (G : Fin d → LiftFunction d m)
    (W₁ : LiftFunction d m) (Ψ : Fin d → LiftFunction d m) (i : Fin d) (z : Point d × ℝ) : Value m :=
  φ z.2 • G i z + deriv φ z.2 • (act (A z.1) (fun j => ν j • W₁ z) i + Ψ i z)

variable {H T : ℝ} {σ : ℕ}

public theorem Near.normalFlux {A : Coeff d m} (hA : SmoothCoefficients A) {G : Fin d → LiftFunction d m}
    {W : LiftFunction d m} (hG : ∀ i, Near (G i)) (hW : Near W) :
    Near (WeightedEnergy.normalFlux A ν G W) :=
  Near.sum _ fun i _ => ((Near.act hA (fun j => hW.phaseD ν j) i).add (hG i)).const_smul _

public theorem Near.weightedSource {A : Coeff d m} (hA : SmoothCoefficients A) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {G : Fin d → LiftFunction d m} {W₁ : LiftFunction d m} {Ψ : Fin d → LiftFunction d m} (hG : ∀ i, Near (G i))
    (h₁ : Near W₁) (hΨ : ∀ i, Near (Ψ i)) (i : Fin d) :
    Near (WeightedEnergy.weightedSource A ν φ G W₁ Ψ i) :=
  ((Near.depth hφ).smul (hG i)).add ((Near.depth (contDiff_infty_iff_deriv.mp hφ).2).smul
    ((Near.act hA (fun j => h₁.const_smul (ν j)) i).add (hΨ i)))

/-- The solution with a bounded weight solves a half-space problem with the source `weightedSource`. -/
public theorem weighted_solution (hν : ‖ν‖ = 1) (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) {A : Coeff d m}
    (hA : SmoothCoefficients A) {G : Fin d → LiftFunction d m} (hG : ∀ i, Near (G i)) {W : LiftFunction d m}
    (hW : HalfSolution A ν 0 G W) {u Ψ : Fin d → LiftFunction d m}
    (hu : ∀ i, IsInverse ν i (phaseD ν i W) (u i)) (hΨ : ∀ i, IsInverse ν i (normalFlux A ν G W) (Ψ i))
    (hflux : MemLp (normalFlux A ν G W) 2 (cylinderMeasure d))
    (hu₂ : MemLp (fun z => ∑ i, u i z) 2 (cylinderMeasure d))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : ∀ t, 0 ≤ t → |φ t| ≤ c ∧ |deriv φ t| ≤ c) :
    ∃ V, HalfSolution A ν 0 (weightedSource A ν φ G (fun z => ∑ i, u i z) Ψ) V ∧
      ∀ i, EqOn (phaseD ν i V)
        (fun z => φ z.2 • phaseD ν i W z - (deriv φ z.2 * ν i) • ∑ i, u i z) (cylinder d) := by
  have hWn : Near W := ⟨hW.smooth, hW.periodic⟩
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  let W₁ : LiftFunction d m := fun z => ∑ i, u i z
  have hW₁ : Near W₁ := Near.sum _ fun i _ => (hu i).1
  let W₀ : LiftFunction d m := fun z => W z - W₁ z
  have hW₀ : Near W₀ := hWn.sub hW₁
  obtain ⟨Q, hQ, hQ0, hDQ⟩ := exists_transport hW₀ (fun v hv z hz => free_remainder hν hWn hu hv hz) hν hφ'
  let V : LiftFunction d m := fun z => φ z.2 • W z - Q z
  have hφW : Near fun z : Point d × ℝ => φ z.2 • W z := (Near.depth hφ).smul hWn
  have hV : Near V := hφW.sub hQ
  have hDV (i : Fin d) : EqOn (phaseD ν i V)
      (fun z => φ z.2 • phaseD ν i W z - (deriv φ z.2 * ν i) • W₁ z) (cylinder d) := by
    intro z hz
    rw [phaseD_sub hφW hQ i hz, phaseD_depth_smul hφ hWn i hz, hDQ i z hz]
    simp only [W₀, smul_sub, neg_smul, mul_comm (deriv φ z.2)]
    abel
  let F : Fin d → LiftFunction d m := fun i z => act (A z.1) (fun j => phaseD ν j W z) i + G i z
  have hF (i : Fin d) : Near (F i) := (Near.act hA (fun j => hWn.phaseD ν j) i).add (hG i)
  have hFeq : EqOn (fun z => ∑ i, phaseD ν i (F i) z) (fun _ => 0) (cylinder d) :=
    zero_of_pos (Near.sum _ fun i _ => (hF i).phaseD ν i) hW.equation
  obtain ⟨hΨ1, hΨ2⟩ := potential_div hν hH hT gap (Near.normalFlux hA hG hWn) hΨ
    fun k hk α t ht => free_flux hν hF hW.equation hflux hk α ht
  refine ⟨V, ⟨hV.1, hV.2, fun i => ?_, fun y t ht => ?_, fun y => ?_⟩, hDV⟩
  · -- the gradient is square integrable since the weight is bounded
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 le_rfl).1
    have h1 : AEStronglyMeasurable (phaseD ν i V) (cylinderMeasure d) := by
      have h2 := (hV.phaseD ν i).measurable_weighted 0 0
      have h3 := (hV.phaseD ν i).measurable_moment (fun _ => 1) continuous_const 0
      have h4 : phaseD ν i V = fun z => (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m))
          ((1 : ℝ) • iteratedFDeriv ℝ 0 (phaseD ν i V) z) := by
        funext z
        simp
      rw [h4]
      exact (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).continuous.comp_aestronglyMeasurable h3
    have hν1 : |ν i| ≤ 1 := by simpa [hν] using PiLp.norm_apply_le ν i
    refine (majorant (Finset.univ : Finset Bool)
      (h := fun b z => bif b then ‖phaseD ν i W z‖ else ‖W₁ z‖) (fun _ => c) h1 (fun b _ => ?_) (fun _ _ => hc0)
      fun z hz => ?_).1
    · cases b
      · exact hu₂.norm
      · exact (hW.energy i).norm
    · rw [hDV i hz.le, Fintype.sum_bool]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hc _ hz.le).1 (norm_nonneg _)
      · rw [norm_smul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖deriv φ z.2‖ * ‖ν i‖ ≤ c * 1 :=
              mul_le_mul (hc _ hz.le).2 hν1 (norm_nonneg _) hc0
          _ = c := mul_one c
  · -- the equation
    have hz : (y, t) ∈ cylinder d := ht.le
    have hflow (i : Fin d) : EqOn
        (fun z => act (A z.1) (fun j => phaseD ν j V z) i + weightedSource A ν φ G W₁ Ψ i z)
        (fun z => φ z.2 • F i z + deriv φ z.2 • Ψ i z) (cylinder d) := by
      intro z hz
      have h1 : (fun j => phaseD ν j V z) =
          fun j => φ z.2 • phaseD ν j W z - deriv φ z.2 • ν j • W₁ z := by
        funext j
        rw [hDV j hz, smul_smul]
      simp only [h1, act_combination, weightedSource, F, smul_add]
      abel
    have hleft (i : Fin d) : Near fun z => act (A z.1) (fun j => phaseD ν j V z) i + weightedSource A ν φ G W₁ Ψ i z :=
      (Near.act hA (fun j => hV.phaseD ν j) i).add (Near.weightedSource hA hφ hG hW₁ (fun i => (hΨ i).1) i)
    have h2 (i : Fin d) : Near fun z : Point d × ℝ => φ z.2 • F i z := (Near.depth hφ).smul (hF i)
    have h3 (i : Fin d) : Near fun z : Point d × ℝ => deriv φ z.2 • Ψ i z := (Near.depth hφ').smul (hΨ i).1
    have h4 (i : Fin d) := phaseD_congr (ν := ν) (hleft i) ((h2 i).add (h3 i)) (hflow i) i hz
    have h5 := hFeq hz
    have h6 := hΨ1 hz
    have h7 := hΨ2 hz
    dsimp only at h5 h6 h7
    refine (Finset.sum_congr rfl fun i _ => h4 i).trans ?_
    simp only [phaseD_add (h2 _) (h3 _) _ hz, phaseD_depth_smul hφ (hF _) _ hz,
      phaseD_depth_smul hφ' (hΨ _).1 _ hz, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, h5, h6]
    have h8 : ∑ i, (ν i * deriv φ t) • F i (y, t) = deriv φ t • normalFlux A ν G W (y, t) := by
      rw [normalFlux, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    have h9 : ∑ i, (ν i * deriv (deriv φ) t) • Ψ i (y, t) = 0 := by
      have : ∑ i, (ν i * deriv (deriv φ) t) • Ψ i (y, t) = deriv (deriv φ) t • ∑ i, ν i • Ψ i (y, t) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
      rw [this, h7, smul_zero]
    rw [h8, h9]
    simp
  · change φ 0 • W (y, 0) - Q (y, 0) = 0
    rw [hW.trace, hQ0]
    simp

end BoundaryLayers.WeightedEnergy
