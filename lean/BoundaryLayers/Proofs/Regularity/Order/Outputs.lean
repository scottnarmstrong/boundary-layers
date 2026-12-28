/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import all BoundaryLayers.Proofs.Regularity.Order.Normalize
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy
import all BoundaryLayers.Proofs.Regularity.Series.Main

/-! The limits in the cutoff. -/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Order

open RegOutputsAux BoundaryLayers.Series

private theorem of_family (D b a : ℕ)
    (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (cB : ℕ → ℝ) (cC : ℕ → ℕ → ℝ) (sC : ℕ → ℕ → ℕ)
    (hcB : ∀ s, 0 ≤ cB s) (hcC : ∀ s N, 0 ≤ cC s N) :
    ∀ (r : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
      (c : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℝ),
      SeriesEstimate D b r c →
      let p' := fun s j => p j + (2 * s)
      let q' := fun s i j => q i j + (2 * s)
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (T : ℕ → Point (D + 1) → PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F)
        (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)), IsFrame e →
        (∀ R n y k, k ∉ modeBall (D + 1) R → T R n y k = 0) →
        (∀ R : ℕ, 2 ≤ R → PoleBound (2 ^ a * R) b p q e (fun x => T R (‖x‖⁻¹ • x))) →
        (∀ (s R : ℕ) (n : Point (D + 1)), ‖n‖ = 1 → ∀ f : PhaseSeq (D + 1) F, ModeSobolev ((s : ℤ) + 1) f →
          phaseNorm s (⇑(T R n f)) ≤ cB s * phaseNorm ((s : ℤ) + 1) (⇑f)) →
        (∀ (s N : ℕ) (n : Point (D + 1)) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
          ∀ f : PhaseSeq (D + 1) F, ModeSobolev (sC s N) f →
          phaseNorm s (⇑(T R' n f - T R n f)) ≤ cC s N * ((R : ℝ) ^ N)⁻¹ * phaseNorm (sC s N) (⇑f)) →
        ∀ x : PhaseSeq (D + 1) F, ‖x‖ ≤ 1 → (∀ s : ℕ, ModeSobolev s x) →
          let δ := fun s N => (2 : ℝ) ^ (a * N) *
            (cB s * phaseNorm (s + 1 : ℕ) x + cC s N * phaseNorm (sC s N) x)
          ∃ K₀ B U, SphereSeries (fun s j N =>
            c (p' s) (q' s) j N * (1 + ∑ i ∈ Finset.range (r (p' s) (q' s) j N + 1), |δ s i|)) e K₀ B U ∧
            ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => T R n x) atTop (𝓝 (U n)) := by
  intro r c hCS p' q' F _ _ _ T e he hsupp hpole hbound hcauchy x hx0 hx δ
  let δ₀ : ℕ → ℕ → ℝ := fun s N =>
    cB s * phaseNorm (s + 1 : ℕ) x + cC s N * phaseNorm (sC s N) x
  have hδ₀ (s N : ℕ) : 0 ≤ δ₀ s N := by
    exact add_nonneg (mul_nonneg (hcB s) (Real.sqrt_nonneg _)) (mul_nonneg (hcC s N) (Real.sqrt_nonneg _))
  have hδ (s N : ℕ) : 0 ≤ δ s N := mul_nonneg (by positivity) (hδ₀ s N)
  let G : ℕ → Point (D + 1) → PhaseSeq (D + 1) F := fun i n => T (2 ^ (i + 1)) (‖n‖⁻¹ • n) x
  let Fi : ℕ → ℕ → Point (D + 1) → PhaseSeq (D + 1) F := fun i s n =>
    weighted (D + 1) F (2 ^ (i + 1)) s (G i n)
  have hGsupp : ∀ i n k, k ∉ modeBall (D + 1) (2 ^ (i + 1)) → G i n k = 0 := fun i n k hk =>
    hsupp _ _ _ _ hk
  have hunit : ∀ i (n : Point (D + 1)), ‖n‖ = 1 → G i n = T (2 ^ (i + 1)) n x := by
    intro i n hn
    simp only [G, hn, inv_one, one_smul]
  have hcast : ∀ i : ℕ, ((2 ^ (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 1) := fun i => by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ∀ i : ℕ, 2 ≤ 2 ^ (i + 1) := fun i => Nat.le_self_pow (Nat.succ_ne_zero i) 2
  have hFpole : ∀ i s, PoleBound ((2 : ℝ) ^ (i + a + 1)) b (p' s) (q' s) e (Fi i s) := by
    intro i s
    set R := 2 ^ (i + 1) with hR
    set Q : ℕ := 2 ^ a * R
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2 i
    have hQ : (Q : ℝ) = (2 : ℝ) ^ a * R := by simp [Q]
    have hQR : (R : ℝ) ≤ Q := by
      rw [hQ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hQ2 : (2 : ℝ) ≤ Q := hR2.trans hQR
    have hΦ : ∀ A : PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F,
        ‖weighted (D + 1) F R s (A x)‖ ≤ (Q : ℝ) ^ (2 * s) * ‖A‖ := by
      intro A
      have h1 : ‖weighted (D + 1) F R s (A x)‖ ≤ (1 + (R : ℝ)) ^ s * (‖A‖ * ‖x‖) :=
        (weighted_norm_le _ _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) (by positivity))
      have hK : 1 + (R : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      refine h1.trans ?_
      calc
        _ ≤ ((Q : ℝ) ^ 2) ^ s * (‖A‖ * 1) := by gcongr
        _ = _ := by rw [← pow_mul, mul_one]
    have hp' := hpole R (h2 i)
    rw [← hQ] at hp'
    have h := poleBound_eval hp' (weighted (D + 1) F R s) x hΦ
    have hpow : (Q : ℝ) = (2 : ℝ) ^ (i + a + 1) := by
      rw [hQ, hR, hcast, show i + a + 1 = a + (i + 1) by omega, pow_add (2 : ℝ) a (i + 1)]
    rwa [hpow] at h
  have h0 : ∀ s (n : Point (D + 1)), ‖n‖ = 1 → ∀ N, ‖Fi 0 s n‖ ≤ δ₀ s N := by
    intro s n hn N
    have hmode : ModeSobolev ((s : ℤ) + 1) x := by exact_mod_cast hx (s + 1)
    change ‖weighted (D + 1) F (2 ^ (0 + 1)) s (G 0 n)‖ ≤ _
    rw [norm_weighted (hGsupp 0 n), hunit 0 n hn]
    exact (hbound s _ n hn x hmode).trans (by
      simp only [δ₀, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_right (mul_nonneg (hcC s N) (Real.sqrt_nonneg _)))
  have hdiff : ∀ s N i (n : Point (D + 1)), ‖n‖ = 1 →
      ‖Fi (i + 1) s n - Fi i s n‖ ≤ δ₀ s N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹ := by
    intro s N i n hn
    have hle : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
    have hsmall : ∀ k, k ∉ modeBall (D + 1) (2 ^ (i + 1 + 1)) → G i n k = 0 := by
      intro k hk
      refine hGsupp i n k fun h => hk ?_
      rw [mem_modeBall] at h ⊢
      exact h.trans (by exact_mod_cast hle)
    have heq : Fi i s n = weighted (D + 1) F (2 ^ (i + 1 + 1)) s (G i n) := by
      refine lp.ext (funext fun k => ?_)
      change weighted (D + 1) F (2 ^ (i + 1)) s (G i n) k = weighted (D + 1) F (2 ^ (i + 1 + 1)) s (G i n) k
      rw [weighted_apply (hGsupp i n), weighted_apply hsmall]
    have hsub : ∀ k, k ∉ modeBall (D + 1) (2 ^ (i + 1 + 1)) → (G (i + 1) n - G i n) k = 0 := by
      intro k hk
      rw [lp.coeFn_sub, Pi.sub_apply, hGsupp (i + 1) n k hk, hsmall k hk, sub_zero]
    rw [heq]
    change ‖weighted (D + 1) F (2 ^ (i + 1 + 1)) s (G (i + 1) n) -
      weighted (D + 1) F (2 ^ (i + 1 + 1)) s (G i n)‖ ≤ _
    rw [← map_sub, norm_weighted hsub, hunit (i + 1) n hn, hunit i n hn]
    refine (hcauchy s N n _ _ hn Nat.one_le_two_pow hle x (hx _)).trans ?_
    rw [hcast, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (hcB s) (Real.sqrt_nonneg _))) (by positivity)
  let Fs (i s : ℕ) : Point (D + 1) → PhaseSeq (D + 1) F := if a ≤ i then Fi (i - a) s else 0
  let Gs (i : ℕ) : Point (D + 1) → PhaseSeq (D + 1) F := if a ≤ i then G (i - a) else 0
  have hFs (i s : ℕ) (n : Point (D + 1)) : unweight (D + 1) F s (Fs i s n) = Gs i n := by
    dsimp only [Fs, Gs]
    split_ifs
    · exact unweight_weighted (hGsupp _ n)
    · exact map_zero _
  have hPs (i s : ℕ) : PoleBound ((2 : ℝ) ^ (i + 1)) b (p' s) (q' s) e (Fs i s) := by
    dsimp only [Fs]
    split_ifs with h
    · have H := hFpole (i - a) s
      rwa [Nat.sub_add_cancel h] at H
    · exact poleBound_zero (by positivity) b (p' s) (q' s)
  have h0s (s : ℕ) (n : Point (D + 1)) (hn : ‖n‖ = 1) : ‖Fs 0 s n‖ ≤ δ s 0 := by
    dsimp only [Fs]
    split_ifs
    · simpa [δ, δ₀] using h0 s n hn 0
    · simpa only [Pi.zero_apply, norm_zero] using hδ s 0
  have hds (s N i : ℕ) (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      ‖Fs (i + 1) s n - Fs i s n‖ ≤ δ s N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹ := by
    by_cases hi : a ≤ i
    · have hi' : a ≤ i + 1 := by omega
      have hd := hdiff s N (i - a) n hn
      have heq : i + 1 - a = i - a + 1 := by omega
      simp only [Fs, ite_eq_left hi, ite_eq_left hi', heq]
      refine hd.trans_eq ?_
      have hi₂ : i + 1 = a + (i - a + 1) := by omega
      have hp : (2 : ℝ) ^ (i + 1) = 2 ^ a * 2 ^ (i - a + 1) := by rw [hi₂, pow_add]
      change _ = (2 : ℝ) ^ (a * N) * δ₀ s N * _
      rw [hp, mul_pow, mul_inv, pow_mul]
      field_simp
    · by_cases hi' : a ≤ i + 1
      · have heq : i + 1 = a := by omega
        simp only [Fs, ite_eq_right hi, heq, le_refl, ite_true, Nat.sub_self, Pi.zero_apply, sub_zero]
        refine (h0 s n hn N).trans_eq ?_
        change _ = (2 : ℝ) ^ (a * N) * δ₀ s N * _
        rw [pow_mul]
        field_simp
      · simp only [Fs, ite_eq_right hi, ite_eq_right hi', Pi.zero_apply, sub_zero, norm_zero]
        exact mul_nonneg (hδ s N) (by positivity)
  obtain ⟨K₀, B, K₀', B', hK, hB, hmain⟩ := hCS ℕ (PhaseSeq (D + 1) F) (fun _ => PhaseSeq (D + 1) F)
    (unweight (D + 1) F) e p' q' δ Fs Gs he (unweight_injective) hFs hPs h0s hds
  let U : Point (D + 1) → PhaseSeq (D + 1) F := fun n => limUnder atTop (fun i => G i n)
  have hU : ∀ n : Point (D + 1), ‖n‖ = 1 → ∃ L : PhaseSeq (D + 1) F,
      HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
        capCone (direction k.1) (e k.1) (B' 0 k.1) n) (L - K₀' 0 n) ∧
      Tendsto (fun i => G i n) atTop (𝓝 (unweight (D + 1) F 0 L)) ∧ U n = unweight (D + 1) F 0 L := by
    intro n hn
    obtain ⟨L, hL, hsum⟩ := (hmain 0).2.2.2.2 n hn
    have hG : Tendsto (fun i => G i n) atTop (𝓝 (unweight (D + 1) F 0 L)) := by
      have hshift := hL.comp (tendsto_add_atTop_nat a)
      have h := ((unweight (D + 1) F 0).continuous.tendsto L).comp hshift
      refine h.congr fun i => ?_
      have hi : a ≤ i + a := Nat.le_add_left _ _
      simpa only [Function.comp_apply, Fs, ite_eq_left hi, Nat.add_sub_cancel] using
        unweight_weighted (hGsupp i n)
    exact ⟨L, hsum, hG, hG.limUnder_eq⟩
  have hrep : ∀ (s : ℕ) (u v : PhaseSeq (D + 1) F), unweight (D + 1) F s v = u → PhaseRep 1 s u v := by
    intro s u v h k
    have hk : u k = (phaseWeight 1 s k)⁻¹ • v k := by
      rw [← h]
      rfl
    rw [hk, smul_inv_smul₀ (weight_pos _ _).ne']
  refine ⟨K₀, B, U, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    exact ⟨K₀' s, fun n => hrep s _ _ (hK s n), (hmain s).1, (hmain s).2.1⟩
  · intro s k hk
    exact ⟨B' s k, fun z => hrep s _ _ (hB s k z), (hmain s).2.2.1 k hk⟩
  · intro k hk z hz h
    rw [← hB 0 k z, (hmain 0).2.2.2.1 k hk z hz h, map_zero]
  · intro n hn
    obtain ⟨L, hsum, _, hUn⟩ := hU n hn
    have h := hsum.map (unweight (D + 1) F 0) (unweight (D + 1) F 0).continuous
    rw [map_sub, hK, ← hUn] at h
    refine h.congr_fun fun k => ?_
    change capCone (direction k.1) (e k.1) (B k.1) n =
      unweight (D + 1) F 0 (capCone (direction k.1) (e k.1) (B' 0 k.1) n)
    unfold capCone cone
    split
    · rw [map_smul, hB]
    · rw [map_zero]
  · intro n hn
    obtain ⟨L, _, hG, hUn⟩ := hU n hn
    have hc : CauchySeq (fun R : ℕ => T (R + 1) n x) := by
      refine cauchySeq_of_le_tendsto_0'
        (fun R : ℕ => cC 0 1 * phaseNorm (sC 0 1) (⇑x) * (1 / ((R : ℝ) + 1))) (fun R R' h => ?_) ?_
      · rw [dist_comm, dist_eq_norm, norm_eq_phaseNorm]
        have := hcauchy 0 1 n (R + 1) (R' + 1) hn (Nat.le_add_left _ _) (Nat.add_le_add_right h 1) x (hx _)
        rw [Nat.cast_zero] at this
        refine this.trans (le_of_eq ?_)
        rw [pow_one, Nat.cast_add_one, one_div]
        ring
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (cC 0 1 * phaseNorm (sC 0 1) (⇑x))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    have hy' : Tendsto (fun R : ℕ => T R n x) atTop (𝓝 y) :=
      (tendsto_add_atTop_iff_nat (f := fun R : ℕ => T R n x) 1).1 hy
    have hsub : Tendsto (fun i => G i n) atTop (𝓝 y) := by
      have h := hy'.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp
        (tendsto_add_atTop_nat 1))
      exact h.congr fun i => (hunit i n hn).symm
    rw [hUn, tendsto_nhds_unique hG hsub]
    exact hy'

private theorem sphereSeries_mono {D : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {C C' : ℕ → ℕ → ℕ → ℝ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K : Point (D + 1) → PhaseSeq (D + 1) F}
    {B : (Fin (D + 1) → ℤ) → ℝ × Point D → PhaseSeq (D + 1) F}
    {T : Point (D + 1) → PhaseSeq (D + 1) F}
    (h : SphereSeries C e K B T) (hC : ∀ s j N, C s j N ≤ C' s j N) :
    SphereSeries C' e K B T := by
  refine ⟨?_, ?_, h.support, h.hasSum⟩
  · intro s
    obtain ⟨K', hrep, hs, hb⟩ := h.smooth s
    exact ⟨K', hrep, hs, fun j x hx => (hb j x hx).trans (hC s j 0)⟩
  · intro s k hk
    obtain ⟨B', hrep, hb⟩ := h.profile s k hk
    exact ⟨B', hrep, fun N => ⟨(hb N).1, fun j z hz => ((hb N).2.1 j z hz).trans
      (mul_le_mul_of_nonneg_right (hC s j N) (by positivity)), (hb N).2.2⟩⟩

private theorem exists_shift (t : ℝ) : ∃ a : ℕ, t ≤ (2 : ℝ) ^ a := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  exact ⟨a, ha.le⟩

private noncomputable def shift (t : ℝ) : ℕ := Nat.find (exists_shift t)

private theorem le_shift (t : ℝ) : t ≤ (2 : ℝ) ^ shift t := Nat.find_spec (exists_shift t)

private theorem shift_mono {s t : ℝ} (h : s ≤ t) : shift s ≤ shift t :=
  Nat.find_min' (exists_shift s) (h.trans (le_shift t))

public theorem Outputs.of_inputs (hPole : BallPole) (hSeries : Order.Series) : Outputs := by
  classical
  intro D m hD
  let d := D + 1
  obtain ⟨b, p, q, hb, hpole⟩ := hPole D m hD
  obtain ⟨rS, cS, hcS, hSeries⟩ := hSeries D b hD hb
  obtain ⟨rO, hO⟩ := BallLimit.operator_zero d
  choose rB hB using fun s => RegBallBound.proof d s
  choose rC sC hC using fun s N => RegBallCauchy.proof d s N
  let p' := fun s j => p j + (2 * s)
  let q' := fun s i j => q i j + (2 * s)
  let I := fun s j N => Finset.range (rS (p' s) (q' s) j N + 1)
  let r := fun s j N => max (max rO (rB s)) (max (s + 1)
    ((I s j N).sup fun i => max (rC s i) (sC s i)))
  refine ⟨r, fun ell hell => ?_⟩
  choose cO hcO hOb using fun t : ℕ => hO m ell t hell (Nat.cast_nonneg t)
  choose cB hcB hBb using fun (s t : ℕ) => hB s m ell t hell (Nat.cast_nonneg t)
  choose cC hcC hCb using fun (s N t : ℕ) => hC s N m ell t hell (Nat.cast_nonneg t)
  let aB := fun t => shift (max (ell / 2)⁻¹ (budgetSum cO t))
  let C := fun s j N t u => max 1 u * (cS (p' s) (q' s) j N * (1 + ∑ i ∈ I s j N,
    (2 : ℝ) ^ (aB t * i) * (budgetSum (cB s) t * max u 0 + budgetSum (cC s i) t * max u 0)))
  refine ⟨C, ?_⟩
  intro M X A L e hA he hM hrep hf
  let U := coeffBudget A
  have hbudget (i : ℕ) : CoefficientBound i (U i) A := budget_bound (hM i)
  obtain ⟨hL, hacc⟩ := hOb (U rO) A L hA he (hbudget rO) hrep
  let B := fun s => cB s (U (rB s))
  let E := fun s N => cC s N (U (rC s N))
  have hB0 (s : ℕ) : 0 ≤ B s := (hcB s _).le
  have hE0 (s N : ℕ) : 0 ≤ E s N := (hcC s N _).le
  have main (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (T : ℕ → Point d → PhaseSeq d F →L[ℂ] PhaseSeq d F)
      (hsupp : ∀ R n y k, k ∉ modeBall d R → T R n y k = 0)
      (hpol : ∀ a, max (ell / 2)⁻¹ ‖L‖ ≤ (2 : ℝ) ^ a →
        ∀ R : ℕ, 2 ≤ R → PoleBound (2 ^ a * R) b p q e (fun n => T R (‖n‖⁻¹ • n)))
      (hB : ∀ (s R : ℕ) (n : Point d), ‖n‖ = 1 → ∀ f : PhaseSeq d F, ModeSobolev ((s : ℤ) + 1) f →
        phaseNorm s (T R n f) ≤ B s * phaseNorm ((s : ℤ) + 1) f)
      (hE : ∀ (s N : ℕ) (n : Point d) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
        ∀ f : PhaseSeq d F, ModeSobolev (sC s N) f →
          phaseNorm s (T R' n f - T R n f : PhaseSeq d F) ≤ E s N * ((R : ℝ) ^ N)⁻¹ * phaseNorm (sC s N) f)
      (x : PhaseSeq d F) (hx : ∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ X s) :
      ∃ K₀ P T', SphereSeries (fun s j N => C s j N (M (r s j N)) (X (r s j N))) e K₀ P T' ∧
        ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => T R n x) atTop (𝓝 (T' n)) := by
    let w := max 1 ‖x‖
    have hw : 1 ≤ w := le_max_left _ _
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    let y : PhaseSeq d F := w⁻¹ • x
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le), ← div_eq_inv_mul, div_le_one hw0]
      exact le_max_right _ _
    have hyS (i : ℕ) : ModeSobolev i y := modeSobolev_smul _ x _ (hx i).1
    have hyx (i : ℕ) : phaseNorm i y ≤ phaseNorm i x := by
      rw [phaseNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le)]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hw)
    let t := max (ell / 2)⁻¹ ‖L‖
    let a := shift t
    have ha := le_shift t
    obtain ⟨K, P, T', hT, hTlim⟩ := of_family D b a p q B E sC hB0 hE0 rS cS hSeries F T e hf
      hsupp (hpol a ha) hB hE y hy hyS
    refine ⟨fun x => w • K x, fun k z => w • P k z, fun n => w • T' n,
      sphereSeries_mono (sphereSeries_smul hT w) ?_, ?_⟩
    swap
    · intro n hn
      refine ((hTlim n hn).const_smul w).congr fun R => ?_
      rw [← (T R n).map_smul_of_tower, show w • y = x by rw [smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]]
    intro s j N
    let k := r s j N
    have hkO : rO ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hkB : rB s ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hks : s + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hki (i : ℕ) (hi : i ∈ I s j N) : max (rC s i) (sC s i) ≤ k :=
      (Finset.le_sup (f := fun i => max (rC s i) (sC s i)) hi).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hxk (i : ℕ) (hi : i ≤ k) : phaseNorm i y ≤ max (X k) 0 :=
      (hyx i).trans ((norm_le_of_order hi (hx k).1).trans ((hx k).2.trans (le_max_left _ _)))
    have hxa : ‖x‖ ≤ X k := by
      rw [norm_eq_phaseNorm]
      exact (norm_le_of_order (Nat.zero_le k) (hx k).1).trans (hx k).2
    have hau : a ≤ aB (M k) := shift_mono
      (max_le_max le_rfl (hL.trans (le_budgetSum (budget_le (hM k) hkO))))
    have hwX : ‖w‖ ≤ max 1 (X k) := by
      rw [Real.norm_of_nonneg hw0.le]
      exact max_le_max le_rfl hxa
    have hCS : 0 ≤ cS (p' s) (q' s) j N * (1 + ∑ i ∈ I s j N,
        |(2 : ℝ) ^ (a * i) * (B s * phaseNorm (s + 1 : ℕ) y + E s i * phaseNorm (sC s i) y)|) :=
      mul_nonneg (hcS _ _ _ _) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    refine mul_le_mul hwX (mul_le_mul_of_nonneg_left
      (add_le_add_right (Finset.sum_le_sum ?_) 1) (hcS _ _ _ _)) hCS
      (zero_le_one.trans (le_max_left _ _))
    intro i hi
    have hbi : B s ≤ budgetSum (cB s) (M k) := le_budgetSum (budget_le (hM k) hkB)
    have hei : E s i ≤ budgetSum (cC s i) (M k) :=
      le_budgetSum (budget_le (hM k) ((le_max_left _ _).trans (hki i hi)))
    have hn : 0 ≤ B s * phaseNorm (s + 1 : ℕ) y + E s i * phaseNorm (sC s i) y :=
      add_nonneg (mul_nonneg (hB0 _) (Real.sqrt_nonneg _)) (mul_nonneg (hE0 _ _) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hau))
      (add_le_add
        (mul_le_mul hbi (hxk (s + 1) hks) (Real.sqrt_nonneg _) (budgetSum_nonneg _ _))
        (mul_le_mul hei (hxk _ ((le_max_right _ _).trans (hki i hi))) (Real.sqrt_nonneg _) (budgetSum_nonneg _ _)))
      hn (by positivity)
  have hp (a : ℕ) (ha : max (ell / 2)⁻¹ ‖L‖ ≤ (2 : ℝ) ^ a) (R : ℕ) (hR : 2 ≤ R) :=
    hpole (ell / 2) ‖L‖ a (by positivity) ha L e R ⟨le_rfl, hacc⟩ hf hR
  constructor
  · exact main (PhaseVec (Fin m)) (fun R n => ballFlux L R n)
      (fun R n y k hk => ballFlux_support L R n y k hk)
      (fun a ha R hR => (hp a ha R hR).1)
      (fun s R n hn => (hBb s _ A L hA he (hbudget (rB s)) hrep n R hn).1)
      (fun s N n R R' hn hR hh => (hCb s N _ A L hA he (hbudget (rC s N)) hrep n R R' hn hR hh).1)
  · exact main (PhaseGrad d m) (fun R n => ballGradient L R n)
      (fun R n y k hk => ballGradient_support L R n y k hk)
      (fun a ha R hR => (hp a ha R hR).2)
      (fun s R n hn => (hBb s _ A L hA he (hbudget (rB s)) hrep n R hn).2)
      (fun s N n R R' hn hR hh => (hCb s N _ A L hA he (hbudget (rC s N)) hrep n R R' hn hR hh).2)

end BoundaryLayers.Order
