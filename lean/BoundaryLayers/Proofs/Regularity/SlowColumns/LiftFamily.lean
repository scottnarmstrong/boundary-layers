/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Parameter
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Coefficients
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Linearization
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Uniform existence of the normalized lift in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

variable {σ V F : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {j : σ}

local notation "LJ" => (V × V →L[ℂ] Complement V F j)
local instance : SeminormedAddCommGroup LJ := ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ LJ := ContinuousLinearMap.toNormedSpace
local instance : SeminormedAddCommGroup (LJ →L[ℂ] LJ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ (LJ →L[ℂ] LJ) := ContinuousLinearMap.toNormedSpace

public theorem slow_lift_family (e : ℕ → ℕ) :
    ∃ b ey, e 0 ≤ b ∧ ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (K : ℝ) (Θ Θ' : Set E) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U)
      (o : ℝ × E → LayerOps U W G) (a : σ → ℝ × E → ℝ) (τ : σ → ℝ × E → V →L[ℂ] G),
      2 ≤ K → PoleFamily K e Θ slow fast o a τ → IsOpen Θ' → Θ' ⊆ Θ →
      (∀ θ ∈ Θ', Metric.ball θ (K ^ (e 0 + 1))⁻¹ ⊆ Θ) →
      ∀ j, ∃ Y : ℝ × E → (V × V →L[ℂ] Complement V F j),
        (@PowerBound (ℝ × E) (V × V →L[ℂ] Complement V F j) _ _
          (ContinuousLinearMap.toNormedAddCommGroup (E := V × V) (F := Complement V F j)
            (σ₁₂ := RingHom.id ℂ))
          (ContinuousLinearMap.toNormedSpace (E := V × V) (F := Complement V F j)
            (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ))) (strip K b Θ') K ey Y ∧ ∀ x ∈ strip K b Θ',
          liftEquation slow fast j (o x) (τ j x) (Complex.I * (a j x : ℂ)) (x.1 : ℂ) (Y x) = 0 := by
  obtain ⟨ec₀, hec₀, hcoeff⟩ := lift_coefficient_bounds e
  let ec n := max (ec₀ n) (e 0 + 1)
  have hec (n : ℕ) : e n ≤ ec n := (hec₀ n).trans (le_max_left _ _)
  obtain ⟨m, hinv⟩ := liftLinear_inverse (e 0)
  obtain ⟨b, ey, hb, hcontinue⟩ := continue_affine_pole ec m
  refine ⟨b, ey, (hec _).trans hb, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    K Θ Θ' slow fast o a τ hK h hΘ' hsub hmargin j
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  let S := strip K (e 0) Θ
  let μ (x : ℝ × E) := Complex.I * (a j x : ℂ)
  let p := fun x => liftConstant slow fast j (o x) (τ j x) (μ x)
  let q := fun x => liftLinear slow fast j (o x) (τ j x) (μ x) (x.1 : ℂ)
  let r := fun x => liftQuadratic slow fast j (o x) (τ j x) (x.1 : ℂ)
  have hS := strip_open (K := K) (b := e 0) h.isOpen
  obtain ⟨hp, hq, hr⟩ := hcoeff σ (ℝ × E) V F U W G S K slow fast j o (τ j) μ
    (fun x => (x.1 : ℂ)) hK hS h.split h.card_le h.layer h.normal_bound h.tangent_bound
    h.phase_bound h.embed_bound h.coeff_bound (h.τ_bound j) (pb_phase hS (h.a_bound j))
    (pb_mono (pb_radial hK1 (e 0) Θ) hK1 fun _ => Nat.zero_le _)
  have hs : strip K (ec 0) Θ ⊆ S := strip_mono hK1 (hec _) Subset.rfl
  have hm : ∀ θ ∈ Θ', Metric.ball θ (K ^ ec 0)⁻¹ ⊆ Θ := fun θ hθ =>
    (Metric.ball_subset_ball (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1
        (show e 0 + 1 ≤ ec 0 from le_max_right _ _)))).trans
      (hmargin θ hθ)
  have hbase (θ : E) (hθ : θ ∈ Θ) :
      IsUnit (q (0, θ)) ∧ ‖Ring.inverse (q (0, θ))‖ ≤ K ^ m ∧ r (0, θ) = 0 := by
    have hmem : (0, θ) ∈ S := pole_mem_strip hK0 hθ
    have ha : |a j (0, θ)| ≤ K ^ e 0 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (h.a_bound j).2 0 (0, θ) hmem
    obtain ⟨J, hJ, hR, hL⟩ := hinv slow fast j (o (0, θ)) (τ j (0, θ)) K
      (fun k => a k (0, θ)) hK h.card_le ha (h.layer _ hmem) h.split
      (fun k v => by simpa using h.tangent_slow _ hmem k v) (h.phase_slow _ hmem)
      (h.fast_lower _ hmem) (fun k hk => h.separated θ hθ k j hk)
    let u : ((V × V →L[ℂ] Complement V F j) →L[ℂ] (V × V →L[ℂ] Complement V F j))ˣ :=
      ⟨q (0, θ), J, ContinuousLinearMap.ext hR, ContinuousLinearMap.ext hL⟩
    have hU : (u : (V × V →L[ℂ] Complement V F j) →L[ℂ] (V × V →L[ℂ] Complement V F j)) = q (0, θ) := rfl
    have hI : Ring.inverse (q (0, θ)) = J := by
      rw [← hU, Ring.inverse_unit]
      rfl
    refine ⟨⟨u, hU⟩, ?_, ?_⟩
    · rw [hI]
      exact opNorm_le_bound _ (by positivity) hJ
    · simp only [r, liftQuadratic, Complex.ofReal_zero, neg_zero]
      apply ContinuousLinearMap.ext
      intro f
      apply ContinuousLinearMap.ext
      intro g
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, zero_apply, zero_smul]
  unfold operatorBound at hq
  unfold bilinearBound at hr
  obtain ⟨Y, hY, hEq⟩ := hcontinue E (V × V →L[ℂ] Complement V F j) K Θ Θ' p q r hK h.isOpen hΘ' hsub hm
    (pb_subset (pb_mono hp hK1 (fun _ => le_max_left _ _)) hs)
    (pb_subset (pb_mono hq hK1 (fun _ => le_max_left _ _)) hs)
    (pb_subset (pb_mono hr hK1 (fun _ => le_max_left _ _)) hs) hbase
  refine ⟨Y, hY, fun x hx => ?_⟩
  rw [liftEquation_expand]
  exact hEq x hx

end BoundaryLayers.SlowColumns
