/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Composition
public import BoundaryLayers.Proofs.Regularity.Series.Cutoff
public import BoundaryLayers.Proofs.Regularity.Series.OrdinaryInterpolation
public import BoundaryLayers.Proofs.Regularity.Series.Slope

import all BoundaryLayers.Proofs.Regularity.Series.Slope

/-! Polynomial bounds for a finite-level difference for the series of cones. -/

open Set Metric Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Series

variable {D b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
variable {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ}

private noncomputable def epsilon (b : ℕ) (K : ℝ) := (K ^ (2 * b + 10))⁻¹

private theorem epsilon_pos {K : ℝ} (hK : 2 ≤ K) : 0 < epsilon b K := by
  have hk : 0 < K := by linarith
  unfold epsilon
  positivity

private theorem epsilon_small {K : ℝ} (hK : 2 ≤ K) :
    64 * epsilon b K ≤ (K ^ b)⁻¹ ∧ 64 * epsilon b K ≤ (K ^ 2)⁻¹ ∧ 64 * epsilon b K ≤ 1 := by
  have hp : 0 < K := by linarith
  have h64 : (64 : ℝ) ≤ K ^ 6 := by
    simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 6
  have leK (i : ℕ) (hi : i + 6 ≤ 2 * b + 10) : 64 * epsilon b K ≤ (K ^ i)⁻¹ := by
    rw [epsilon, ← div_eq_mul_inv, ← one_div]
    refine (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr ?_
    rw [one_mul]
    calc
      _ ≤ K ^ 6 * K ^ i := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = K ^ (i + 6) := by rw [pow_add, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hi
  exact ⟨leK b (by omega), leK 2 (by omega), by simpa only [pow_zero, inv_one] using leK 0 (by omega)⟩

private theorem powerBound_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) {K : ℝ} (hK : 0 ≤ K) (a : ℕ → ℕ) :
    PowerBound U K a (fun _ : E => (0 : V)) := by
  refine ⟨contDiffOn_const, fun j x hx => ?_⟩
  cases j <;> simpa using (pow_nonneg hK (a _))

private theorem powerBound_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {K : ℝ} (hK : 2 ≤ K) (hU : IsOpen U) {a₁ a₂ : ℕ → ℕ} {f₁ f₂ : E → V}
    (h₁ : PowerBound U K a₁ f₁) (h₂ : PowerBound U K a₂ f₂) :
    PowerBound U K (fun j => a₁ j + a₂ j + 1) (f₁ - f₂) := by
  refine ⟨h₁.1.sub h₂.1, fun j x hx => ?_⟩
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  rw [iteratedFDeriv_sub_apply ((h₁.1.contDiffAt (hU.mem_nhds hx)).of_le hj)
    ((h₂.1.contDiffAt (hU.mem_nhds hx)).of_le hj)]
  have hK1 : 1 ≤ K := by linarith
  refine (norm_sub_le _ _).trans ((add_le_add (h₁.2 _ _ hx) (h₂.2 _ _ hx)).trans ?_)
  calc
    _ ≤ K ^ (a₁ j + a₂ j) + K ^ (a₁ j + a₂ j) :=
      add_le_add (pow_le_pow_right₀ hK1 (by omega)) (pow_le_pow_right₀ hK1 (by omega))
    _ ≤ _ := by rw [pow_succ, ← two_mul, mul_comm 2]; gcongr

private theorem cap_polar_geometry {K : ℝ} (hK : 2 ≤ K) (he : IsFrame e)
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k) {z : ℝ × Point D}
    (hz : z ∈ Ioo 0 (5 * epsilon b K) ×ˢ angleSet D) :
    let n := capPoint (direction k) (e k) (z.1 • z.2)
    ‖n‖ = 1 ∧ ‖n - direction k‖ ≤ 20 * epsilon b K := by
  have hr : 0 < z.1 ∧ z.1 < 5 * epsilon b K := hz.1
  have hθ : ‖z.2‖ < 2 := hz.2.2
  have hrad : ‖z.1 • z.2‖ ≤ 10 * epsilon b K := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    have h := mul_le_mul hr.2.le hθ.le (norm_nonneg _) (by linarith [epsilon_pos (b := b) hK])
    linarith
  have hr1 : ‖z.1 • z.2‖ ≤ 1 := hrad.trans (by linarith [(epsilon_small (b := b) hK).2.2])
  exact ⟨norm_capPoint (norm_direction hk) (he k) hr1,
    (dist_capPoint_le (norm_direction hk) hr1).trans (by linarith)⟩

private theorem cap_at_new_pole {K : ℝ} (hK : 4 ≤ K) (he : IsFrame e)
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k) (hkh : ‖lattice k‖ ≤ K)
    (hnew : K / 2 < ‖lattice k‖) :
    MapsTo (fun z : ℝ × Point D => capPoint (direction k) (e k) (z.1 • z.2))
      (Ioo 0 (5 * epsilon b K) ×ˢ angleSet D) (away D (K / 2) ((K / 2) ^ 6)⁻¹) := by
  intro z hz
  let n := capPoint (direction k) (e k) (z.1 • z.2)
  obtain ⟨hn, hd⟩ := cap_polar_geometry (b := b) (by linarith : 2 ≤ K) he hk hz
  have hKp : 0 < K := by linarith
  have hpow : K ^ 3 ≤ (K / 2) ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
    exact pow_le_pow_left₀ hKp.le (by nlinarith [mul_nonneg hKp.le (sub_nonneg.mpr hK)]) 3
  have hρ : ((K / 2) ^ 6)⁻¹ ≤ (K ^ 2)⁻¹ / 4 := by
    have hh := (inv_le_inv₀ (by positivity : 0 < (K / 2) ^ 6) (pow_pos hKp _)).2 hpow
    refine hh.trans ?_
    rw [show K ^ 3 = K ^ 2 * K from pow_succ K 2, mul_inv, div_eq_mul_inv]
    gcongr
  have hnorm : ‖n‖⁻¹ • n = n := by rw [hn, inv_one, one_smul]
  refine ⟨by change 1 / 2 < ‖n‖ ∧ ‖n‖ < 2; rw [hn]; norm_num, ?_⟩
  intro l hl hlh
  have hne : k ≠ l := fun h => (not_le_of_gt hnew) (h ▸ hlh)
  have hsep := primitive_separation hk hl hne hkh (hlh.trans (by linarith))
  have ht := norm_sub_le_norm_sub_add_norm_sub (direction k) n (direction l)
  rw [norm_sub_rev (direction k) n] at ht
  change ((K / 2) ^ 6)⁻¹ < ‖‖n‖⁻¹ • n - direction l‖
  rw [hnorm]
  nlinarith [(epsilon_small (b := b) (by linarith : 2 ≤ K)).2.1, epsilon_pos (b := b) (by linarith : 2 ≤ K)]

private theorem isOpen_away (D : ℕ) (K ρ : ℝ) : IsOpen (away D K ρ) := by
  let S := shell (D + 1)
  let P := {k : Fin (D + 1) → ℤ | PrimitiveVector k ∧ ‖lattice k‖ ≤ K}
  let A (k : Fin (D + 1) → ℤ) := S ∩
    (fun x : Point (D + 1) => ‖x‖⁻¹ • x) ⁻¹' {y | ρ < ‖y - direction k‖}
  have hA (k : Fin (D + 1) → ℤ) : IsOpen (A k) :=
    (normalize_contDiffOn_shell (D + 1)).continuousOn.isOpen_inter_preimage
      (isOpen_shell _) (isOpen_lt continuous_const (by fun_prop))
  have h : away D K ρ = S ∩ ⋂ k ∈ P, A k := by
    ext x
    simp only [away, mem_ofPred_eq, mem_inter_iff, mem_iInter, A, P, mem_preimage]
    exact ⟨fun hx => ⟨hx.1, fun k hk => ⟨hx.1, hx.2 k hk.1 hk.2⟩⟩,
      fun hx => ⟨hx.1, fun k hk hK => (hx.2 k ⟨hk, hK⟩).2⟩⟩
  rw [h]
  exact (isOpen_shell _).inter ((finite_poles _ _).isOpen_biInter fun k _ => hA k)

private theorem level_ordinary (a : ℕ) {K : ℝ} (hK : 2 ≤ K) {F G : Point (D + 1) → V}
    (hF : PoleBound K b p q e F) (hG : PoleBound (K / 2) b p q e G)
    (hbase : G = 0 ∨ 4 ≤ K) :
    PowerBound (away D K (K ^ a)⁻¹) K (fun j => q a j + q (2 * a) j + 1) (F - G) := by
  let U := away D K (K ^ a)⁻¹
  have hU : IsOpen U := isOpen_away _ _ _
  have hp : 0 < K := by linarith
  have hG' : PowerBound U K (q (2 * a)) G := by
    rcases hbase with rfl | h4
    · exact powerBound_zero _ hp.le _
    have hsq : K ≤ (K / 2) ^ 2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h4)]
    have hrad : ((K / 2) ^ (2 * a))⁻¹ ≤ (K ^ a)⁻¹ := by
      rw [pow_mul, inv_le_inv₀ (by positivity) (pow_pos hp _)]
      exact pow_le_pow_left₀ hp.le hsq a
    have hsub : U ⊆ away D (K / 2) ((K / 2) ^ (2 * a))⁻¹ := by
      intro x hx
      exact ⟨hx.1, fun k hk hl => hrad.trans_lt (hx.2 k hk (hl.trans (by linarith)))⟩
    exact ⟨(hG.ordinary (2 * a)).1.mono hsub, fun j x hx =>
      ((hG.ordinary (2 * a)).2 j x (hsub hx)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)⟩
  exact powerBound_sub hK hU (hF.ordinary a) hG'

private theorem level_polar (D b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) :
    ∃ p' : ℕ → ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      {K : ℝ} {F G : Point (D + 1) → V},
      2 ≤ K → IsFrame e → PoleBound K b p q e F → PoleBound (K / 2) b p q e G →
      (G = 0 ∨ 4 ≤ K) → ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
      PowerBound (Ioo 0 (5 * epsilon b K) ×ˢ angleSet D) K p' (chart e k (F - G)) := by
  obtain ⟨A, _, hA⟩ := polar_chart_bound D
  let c (j : ℕ) := ∑ i ∈ Finset.range (j + 1), q 6 i
  let B (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 1), max 0 (A i)
  choose a ha using fun j : ℕ => exists_uniform_power ((j.factorial : ℝ) * B j ^ j)
  let p' (j : ℕ) := p j + (p j + (a j + c j)) + 1
  refine ⟨p', ?_⟩
  intro V _ _ e K F G hK he hF hG hbase k hk hkK
  have hp : 0 < K := by linarith
  let U := Ioo 0 (5 * epsilon b K) ×ˢ angleSet D
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_angleSet
  have hε := epsilon_small (b := b) hK
  have hsub : U ⊆ Ioo 0 (K ^ b)⁻¹ ×ˢ angleSet D := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_le (by linarith [epsilon_pos (b := b) hK, hε.1])⟩, hz.2⟩
  have hF' : PowerBound U K p (chart e k F) :=
    ⟨(hF.polar k hk hkK).1.mono hsub, fun j z hz => (hF.polar k hk hkK).2 j z (hsub hz)⟩
  have hG' : PowerBound U K (fun j => p j + (a j + c j)) (chart e k G) := by
    rcases hbase with rfl | h4
    · exact powerBound_zero _ hp.le _
    by_cases hold : ‖lattice k‖ ≤ K / 2
    · have hsub' : U ⊆ Ioo 0 ((K / 2) ^ b)⁻¹ ×ˢ angleSet D := by
        intro z hz
        have h := (inv_le_inv₀ (pow_pos hp b) (by positivity : 0 < (K / 2) ^ b)).2
          (pow_le_pow_left₀ (by positivity : 0 ≤ K / 2) (by linarith : K / 2 ≤ K) b)
        exact ⟨⟨hz.1.1, (hsub hz).1.2.trans_le h⟩, hz.2⟩
      refine ⟨(hG.polar k hk hold).1.mono hsub', fun j z hz => ?_⟩
      exact ((hG.polar k hk hold).2 j z (hsub' hz)).trans
        ((pow_le_pow_left₀ (by positivity : 0 ≤ K / 2) (by linarith : K / 2 ≤ K) _).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ K) (show p j ≤ p j + (a j + c j) by omega)))
    · let T := away D (K / 2) ((K / 2) ^ 6)⁻¹
      let φ := fun z : ℝ × Point D => capPoint (direction k) (e k) (z.1 • z.2)
      have hT := isOpen_away D (K / 2) (((K / 2) ^ 6)⁻¹)
      have hmap := cap_at_new_pole (b := b) h4 he hk hkK (lt_of_not_ge hold)
      obtain ⟨hφ, hφb⟩ := hA (direction k) (e k) (norm_direction hk)
      have hsubφ : U ⊆ Ioo 0 (1 / 4) ×ˢ {θ : Point D | ‖θ‖ < 2} := by
        intro z hz
        exact ⟨⟨hz.1.1, hz.1.2.trans_le (by linarith [hε.2.2, epsilon_pos (b := b) hK])⟩, hz.2.2⟩
      refine ⟨(hG.ordinary 6).1.comp (hφ.mono hsubφ) hmap, fun j z hz => ?_⟩
      have h1 : 1 ≤ K := by linarith
      have hB : 1 ≤ B j := by
        dsimp only [B]
        linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) (fun i _ => le_max_left 0 (A i))]
      have hn := norm_iteratedFDeriv_comp_on hU hT (hG.ordinary 6).1 (hφ.mono hsubφ) hmap hz
        (j := j) (A := K ^ c j) (B := B j)
        (fun i hi => ((hG.ordinary 6).2 i _ (hmap hz)).trans
          ((pow_le_pow_left₀ (by positivity : 0 ≤ K / 2) (by linarith : K / 2 ≤ K) _).trans
            (pow_le_pow_right₀ h1 (Finset.single_le_sum (f := q 6) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))))))
        (fun i hi hj => by
          have hh : max 0 (A i) ≤ ∑ l ∈ Finset.range (j + 1), max 0 (A l) :=
            Finset.single_le_sum (f := fun l => max 0 (A l)) (fun l _ => le_max_left 0 (A l))
              (Finset.mem_range.mpr (by omega : i < j + 1))
          have hAi : A i ≤ B j := (le_max_right _ _).trans (hh.trans (by dsimp only [B]; linarith))
          exact (hφb i _ (hsubφ hz)).trans (hAi.trans (le_self_pow₀ hB (by omega))))
      refine hn.trans ?_
      calc
        _ = ((j.factorial : ℝ) * B j ^ j) * K ^ c j := by ring
        _ ≤ K ^ a j * K ^ c j := mul_le_mul_of_nonneg_right (ha j K hK) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (show a j + c j ≤ p j + (a j + c j) by omega)
  exact powerBound_sub hK hU hF' hG'

private noncomputable def levelProfile (b : ℕ) (K : ℝ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (G : Point (D + 1) → V) (k : Fin (D + 1) → ℤ) (z : ℝ × Point D) : V := by
  classical
  exact if PrimitiveVector k ∧ ‖lattice k‖ ≤ K then
    cutoffProfile (epsilon b K) (chart e k G) (G (direction k)) z else 0

private theorem eps_inv_pow (K : ℝ) (i : ℕ) :
    (epsilon b K)⁻¹ ^ i = K ^ ((2 * b + 10) * i) := by
  rw [epsilon, inv_inv, pow_mul]

private theorem tiny_le_epsilon {K : ℝ} (hK : 2 ≤ K) :
    16 * (K ^ (2 * b + 14))⁻¹ ≤ epsilon b K := by
  have hp : 0 < K := by linarith
  have h16 : (16 : ℝ) ≤ K ^ 4 := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 4
  rw [epsilon, show 2 * b + 14 = (2 * b + 10) + 4 by omega, pow_add, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (mul_pos (pow_pos hp _) (pow_pos hp _)) (pow_pos hp _)).mpr <| by
    rw [one_mul, mul_comm (16 : ℝ)]
    exact mul_le_mul_of_nonneg_left h16 (pow_nonneg hp.le _)

private theorem level_rapid (D b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (A : ℕ → ℝ) :
    ∃ E F : ℕ → ℕ → ℝ, (∀ j N, 0 ≤ E j N ∧ 0 ≤ F j N) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      {K : ℝ} {f g : Point (D + 1) → V}, 2 ≤ K → IsFrame e →
      PoleBound K b p q e f → PoleBound (K / 2) b p q e g → (g = 0 ∨ 4 ≤ K) →
      (∀ N x, ‖x‖ = 1 → ‖f x - g x‖ ≤ A N * (K ^ N)⁻¹) →
      let G := f - g
      let U := away D K (2 * (K ^ (2 * b + 14))⁻¹)
      (ContDiffOn ℝ ∞ G U ∧
        ∀ j N x, x ∈ U → ‖iteratedFDeriv ℝ j G x‖ ≤ E j N * (K ^ N)⁻¹) ∧
      ∀ k, PrimitiveVector k → ∀ N, ConeProfile
        (fun j => F j N * (K ^ N)⁻¹) (levelProfile b K e G k) := by
  obtain ⟨p', hp'⟩ := level_polar D b p q
  let a := 2 * b + 14
  choose mp hmp using fun j N => interpolate_polar D p' a j N
  choose mo hmo using fun j N => interpolate_ordinary_unit D (fun i => q a i + q (2 * a) i + 1) a j N
  obtain ⟨C, hC, hcutt⟩ := cutoff_profile D
  let E (j N : ℕ) := 2 ^ j * max 1 (A (mo j N))
  let F (j N : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
    C i * max 1 (A (mp (j - i + 1) (N + (2 * b + 10) * j)))
  have hmax (m : ℕ) : 0 ≤ max 1 (A m) := zero_le_one.trans (le_max_left _ _)
  refine ⟨E, F, fun j N => ⟨mul_nonneg (by positivity) (hmax _), Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hmax _)⟩, ?_⟩
  intro V _ _ _ e K f g hK he hf hg hbase hs G U
  have hp : 0 < K := by linarith
  have hε := epsilon_pos (b := b) hK
  have hsmall := epsilon_small (b := b) hK
  have htiny := tiny_le_epsilon (b := b) hK
  have hη : 0 < (K ^ a)⁻¹ := by positivity
  have hhom : ∀ x, x ≠ 0 → G x = G (‖x‖⁻¹ • x) := by
    intro x hx
    simp only [G, Pi.sub_apply]
    rw [← hf.homogeneous x hx, ← hg.homogeneous x hx]
  have hsU (N : ℕ) (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :
      ‖G x‖ ≤ A N * (K ^ N)⁻¹ := by
    have hpx : 0 < ‖x‖ := by have := hx.1; linarith
    rw [hhom x (norm_pos_iff.mp hpx)]
    apply hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpx.ne']
  have hord := level_ordinary a hK hf hg hbase
  have hsub : U ⊆ away D K (K ^ a)⁻¹ := by
    intro x hx
    exact ⟨hx.1, fun k hk hl => (by linarith : (K ^ a)⁻¹ ≤ 2 * (K ^ a)⁻¹).trans_lt (hx.2 k hk hl)⟩
  refine ⟨⟨hord.1.mono hsub, ?_⟩, ?_⟩
  · intro j N x hx
    let n := ‖x‖⁻¹ • x
    have hpx : 0 < ‖x‖ := by have : 1 / 2 < ‖x‖ := hx.1.1; linarith
    have hn : ‖n‖ = 1 := by
      rw [show n = ‖x‖⁻¹ • x from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpx.ne']
    have hnx : n ∈ away D K (K ^ a)⁻¹ := by
      have hn' : ‖n‖⁻¹ • n = n := by rw [hn, inv_one, one_smul]
      refine ⟨by change 1 / 2 < ‖n‖ ∧ ‖n‖ < 2; rw [hn]; norm_num, ?_⟩
      rw [hn']
      exact (hsub hx).2
    have hdf : ContDiffAt ℝ ∞ G n := hord.1.contDiffAt ((isOpen_away _ _ _).mem_nhds hnx)
    refine (shell_derivative_le hhom hx.1 hdf j).trans ?_
    have hnsmall := hmo j N V K (A (mo j N)) G hK hord (hsU _) n hn
      (fun k hk hl => (hx.2 k hk hl).le)
    exact (mul_le_mul_of_nonneg_left hnsmall (by positivity)).trans_eq (by simp [E, mul_assoc])
  · intro k hk N
    by_cases hkK : ‖lattice k‖ ≤ K
    · have hpol := hp' V e hK he hf hg hbase k hk hkK
      let T := Ioo 0 (5 * epsilon b K) ×ˢ angleSet D
      have hsup (m : ℕ) (z : ℝ × Point D) (hz : z ∈ T) :
          ‖chart e k G z‖ ≤ A m * (K ^ m)⁻¹ :=
        hs m _ (cap_polar_geometry hK he hk hz).1
      have hD (j L : ℕ) (z : ℝ × Point D) (hz : z ∈ T) :
          ‖iteratedFDeriv ℝ j (chart e k G) z‖ ≤ max 1 (A (mp j L)) * (K ^ L)⁻¹ :=
        hmp j L V K (5 * epsilon b K) (A (mp j L)) (chart e k G) hK
          (by change 4 * (K ^ (2 * b + 14))⁻¹ ≤ 5 * epsilon b K; linarith)
          (by linarith [hsmall.2.2]) (le_trans htiny (by linarith [hsmall.2.2]))
          hpol (hsup _) z hz
      have ht (θ : Point D) (hθ₁ : 1 / 2 < ‖θ‖) (hθ₂ : ‖θ‖ < 2) :
          Tendsto (fun r : ℝ => chart e k G (r, θ)) (𝓝[>] 0) (𝓝 (G (direction k))) := by
        have htF := chart_tendsto hp hf hk hkK θ
        have htG : Tendsto (fun r : ℝ => chart e k g (r, θ)) (𝓝[>] 0) (𝓝 (g (direction k))) := by
          rcases hbase with h | h4
          · simp [h, chart]
          by_cases h₀ : ‖lattice k‖ ≤ K / 2
          · exact chart_tendsto (by positivity) hg hk h₀ θ
          · have hcen : direction k ∈ away D (K / 2) ((K / 2) ^ 6)⁻¹ := by
              refine ⟨by change 1 / 2 < ‖direction k‖ ∧ ‖direction k‖ < 2; rw [norm_direction hk]; norm_num, ?_⟩
              rw [norm_direction hk, inv_one, one_smul]
              intro l hl hlK
              have hsep := primitive_separation hk hl (fun h => h₀ (h ▸ hlK)) hkK
                (hlK.trans (by linarith))
              refine lt_of_lt_of_le ?_ hsep
              have hpow : K ^ 2 < (K / 2) ^ 6 := by
                have h1 : K ≤ (K / 2) ^ 2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h4)]
                calc
                  _ < K ^ 3 := by rw [pow_succ]; nlinarith [pow_pos hp 2]
                  _ ≤ _ := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; gcongr
              exact (inv_lt_inv₀ (by positivity) (pow_pos hp _)).mpr hpow
            have hgC := (hg.ordinary 6).1.continuousOn.continuousAt
              ((isOpen_away _ _ _).mem_nhds hcen)
            have hcap0 : capPoint (direction k) (e k) ((0 : ℝ) • θ) = direction k := by
              simp [capPoint]
            have hcapC : ContinuousAt (fun r : ℝ => capPoint (direction k) (e k) (r • θ)) 0 := by
              have hc := (contDiffOn_capPoint (direction k) (e k)).continuousOn.continuousAt
                (isOpen_ball.mem_nhds (show (0 : Point D) ∈ ball 0 1 from mem_ball_self zero_lt_one))
              have hline : ContinuousAt (fun r : ℝ => r • θ) 0 :=
                (continuous_id.smul continuous_const).continuousAt
              have hc' : ContinuousAt (capPoint (direction k) (e k)) ((fun r : ℝ => r • θ) 0) := by
                simpa only [zero_smul] using hc
              exact ContinuousAt.comp' (f := fun r : ℝ => r • θ) (g := capPoint (direction k) (e k)) hc' hline
            have hgC' : ContinuousAt g (capPoint (direction k) (e k) ((0 : ℝ) • θ)) := by
              rwa [hcap0]
            have hc := ContinuousAt.comp (x := (0 : ℝ)) hgC' hcapC
            have h := hc.continuousWithinAt (s := Ioi (0 : ℝ)).tendsto
            change Tendsto _ _ (𝓝 (g (capPoint (direction k) (e k) ((0 : ℝ) • θ)))) at h
            rwa [hcap0] at h
        exact htF.sub htG
      have hprofile (L : ℕ) := hcutt V (epsilon b K)
        (fun j => max 1 (A (mp j L)) * (K ^ L)⁻¹) (chart e k G) (G (direction k))
        hε (by linarith [hsmall.2.2]) (fun j => mul_nonneg (hmax _) (by positivity))
        hpol.1 (fun j z hz => hD j L z hz) ht
      have hpEq : levelProfile b K e G k =
          cutoffProfile (epsilon b K) (chart e k G) (G (direction k)) :=
        funext fun _ => ite_eq_left (show PrimitiveVector k ∧ ‖lattice k‖ ≤ K from ⟨hk, hkK⟩)
      rw [hpEq]
      refine ⟨(hprofile 0).1, fun j z hz => ?_, (hprofile 0).2.2⟩
      refine ((hprofile (N + (2 * b + 10) * j)).2.1 j z hz).trans ?_
      dsimp only [F]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [eps_inv_pow]
      have hi' : (2 * b + 10) * i ≤ (2 * b + 10) * j := by
        exact Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hi; omega)
      have hiK := pow_le_pow_right₀ (by linarith : 1 ≤ K) hi'
      calc
        _ ≤ (j.choose i : ℝ) * (C i * K ^ ((2 * b + 10) * j)) *
            (max 1 (A (mp (j - i + 1) (N + (2 * b + 10) * j))) * (K ^ (N + (2 * b + 10) * j))⁻¹) := by
          gcongr
          exact hC i
        _ = _ := by rw [pow_add, mul_inv]; field_simp
    · have hpEq : levelProfile b K e G k = 0 :=
        funext fun _ => ite_eq_right (fun h : PrimitiveVector k ∧ _ => hkK h.2)
      rw [hpEq]
      refine ⟨contDiffOn_const, fun j z _ => ?_, fun z _ _ => rfl⟩
      have hn : 0 ≤ F j N * (K ^ N)⁻¹ :=
        mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hmax _))
          (by positivity)
      cases j <;> simpa using hn

end BoundaryLayers.Series
