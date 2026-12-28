/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Outputs
public import BoundaryLayers.Statements.Regularity.Ball
public import BoundaryLayers.Statements.Regularity.Series
import BoundaryLayers.Proofs.Regularity.Outputs.Diag
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator

/-! The theorem "The sphere": the limits of the outputs with finitely many modes are a smooth function plus a rapidly
convergent sum of cones. It is proved here from the bounds on the outputs with finitely many modes and from the
summation on the sphere. -/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

open RegOutputsAux

/-- The common part for the two outputs: a family of operators with finitely many modes, with pole bounds, uniform
bounds and rapid convergence, has a limit with the structure of `SphereSeries`. -/
private theorem of_family (hS : RegSeries.Stmt) (D b : ℕ) (hD : 1 ≤ D) (hb : 1 ≤ b) (M : ℕ → ℝ)
    (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (cB : ℕ → ℝ) (cC : ℕ → ℕ → ℝ) (sC : ℕ → ℕ → ℕ)
    (hcB : ∀ s, 0 ≤ cB s) (hcC : ∀ s N, 0 ≤ cC s N) :
    ∃ C : ℕ → ℕ → ℕ → ℝ,
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (T : ℕ → Point (D + 1) → PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F)
        (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)), IsFrame e →
        (∀ R n y k, k ∉ modeBall (D + 1) R → T R n y k = 0) →
        (∀ R : ℕ, 2 ≤ R → PoleBound (R : ℝ) b p q e (fun x => T R (‖x‖⁻¹ • x))) →
        (∀ (s R : ℕ) (n : Point (D + 1)), ‖n‖ = 1 → ∀ f : PhaseSeq (D + 1) F, ModeSobolev ((s : ℤ) + 1) f →
          phaseNorm s (⇑(T R n f)) ≤ cB s * phaseNorm ((s : ℤ) + 1) (⇑f)) →
        (∀ (s N : ℕ) (n : Point (D + 1)) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
          ∀ f : PhaseSeq (D + 1) F, ModeSobolev (sC s N) f →
          phaseNorm s (⇑(T R' n f - T R n f)) ≤ cC s N * ((R : ℝ) ^ N)⁻¹ * phaseNorm (sC s N) (⇑f)) →
        ∀ x : PhaseSeq (D + 1) F, (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ M s) →
          ∃ K₀ B U, SphereSeries C e K₀ B U ∧
            ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => T R n x) atTop (𝓝 (U n)) := by
  obtain ⟨CS, hCS⟩ := hS D b hD hb
  have ha : ∀ s : ℕ, ∃ a : ℕ, (2 : ℝ) ^ s * max (M 0) 0 < 2 ^ a := fun s =>
    pow_unbounded_of_one_lt _ one_lt_two
  choose a ha using ha
  let δ : ℕ → ℕ → ℝ := fun s N => cB s * max (M (s + 1)) 0 + cC s N * max (M (sC s N)) 0
  let p' : ℕ → ℕ → ℕ := fun s j => p j + (s + a s)
  let q' : ℕ → ℕ → ℕ → ℕ := fun s i j => q i j + (s + a s)
  refine ⟨fun s j N => CS (p' s) (q' s) (δ s) j N, ?_⟩
  intro F _ _ _ T e he hsupp hpole hbound hcauchy x hx
  have hx0 : ‖x‖ ≤ max (M 0) 0 := by
    rw [norm_eq_phaseNorm]
    exact (hx 0).2.trans (le_max_left _ _)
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
  have hFpole : ∀ i s, PoleBound ((2 : ℝ) ^ (i + 1)) b (p' s) (q' s) e (Fi i s) := by
    intro i s
    set R := 2 ^ (i + 1) with hR
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2 i
    have hΦ : ∀ A : PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F,
        ‖weighted (D + 1) F R s (A x)‖ ≤ (R : ℝ) ^ (s + a s) * ‖A‖ := by
      intro A
      have h1 : ‖weighted (D + 1) F R s (A x)‖ ≤ (1 + (R : ℝ)) ^ s * (‖A‖ * ‖x‖) :=
        (weighted_norm_le _ _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) (by positivity))
      have h3 : (1 + (R : ℝ)) ^ s ≤ 2 ^ s * (R : ℝ) ^ s := by
        rw [← mul_pow]
        gcongr
        linarith
      have h4 : 2 ^ s * max (M 0) 0 ≤ (R : ℝ) ^ a s :=
        (ha s).le.trans (pow_le_pow_left₀ zero_le_two hR2 _)
      refine h1.trans ?_
      calc (1 + (R : ℝ)) ^ s * (‖A‖ * ‖x‖)
          ≤ (2 ^ s * (R : ℝ) ^ s) * (‖A‖ * max (M 0) 0) := by gcongr
        _ = (R : ℝ) ^ s * (2 ^ s * max (M 0) 0) * ‖A‖ := by ring
        _ ≤ (R : ℝ) ^ s * (R : ℝ) ^ a s * ‖A‖ := by gcongr
        _ = (R : ℝ) ^ (s + a s) * ‖A‖ := by rw [pow_add]
    have h := poleBound_eval (hpole R (h2 i)) (weighted (D + 1) F R s) x hΦ
    rw [hR, hcast] at h
    exact h
  have h0 : ∀ s (n : Point (D + 1)), ‖n‖ = 1 → ‖Fi 0 s n‖ ≤ δ s 0 := by
    intro s n hn
    have hmode : ModeSobolev ((s : ℤ) + 1) x := by exact_mod_cast (hx (s + 1)).1
    have hM : phaseNorm ((s : ℤ) + 1) (⇑x) ≤ max (M (s + 1)) 0 := by
      have := (hx (s + 1)).2.trans (le_max_left _ 0)
      exact_mod_cast this
    change ‖weighted (D + 1) F (2 ^ (0 + 1)) s (G 0 n)‖ ≤ _
    rw [norm_weighted (hGsupp 0 n), hunit 0 n hn]
    refine (hbound s _ n hn x hmode).trans ?_
    refine (mul_le_mul_of_nonneg_left hM (hcB s)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (hcC s 0) (le_max_right _ _))
  have hdiff : ∀ s N i (n : Point (D + 1)), ‖n‖ = 1 →
      ‖Fi (i + 1) s n - Fi i s n‖ ≤ δ s N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹ := by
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
    refine (hcauchy s N n _ _ hn Nat.one_le_two_pow hle x (hx _).1).trans ?_
    rw [hcast, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left ((hx _).2.trans (le_max_left _ 0)) (hcC s N)).trans ?_
    exact le_add_of_nonneg_left (mul_nonneg (hcB s) (le_max_right _ _))
  obtain ⟨K₀, B, K₀', B', hK, hB, hmain⟩ := hCS ℕ (PhaseSeq (D + 1) F) (fun _ => PhaseSeq (D + 1) F)
    (unweight (D + 1) F) e p' q' δ Fi G he (unweight_injective)
    (fun i s n => unweight_weighted (hGsupp i n)) hFpole h0 hdiff
  let U : Point (D + 1) → PhaseSeq (D + 1) F := fun n => limUnder atTop (fun i => G i n)
  have hU : ∀ n : Point (D + 1), ‖n‖ = 1 → ∃ L : PhaseSeq (D + 1) F,
      HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
        capCone (direction k.1) (e k.1) (B' 0 k.1) n) (L - K₀' 0 n) ∧
      Tendsto (fun i => G i n) atTop (𝓝 (unweight (D + 1) F 0 L)) ∧ U n = unweight (D + 1) F 0 L := by
    intro n hn
    obtain ⟨L, hL, hsum⟩ := (hmain 0).2.2.2.2 n hn
    have hG : Tendsto (fun i => G i n) atTop (𝓝 (unweight (D + 1) F 0 L)) := by
      have h := ((unweight (D + 1) F 0).continuous.tendsto L).comp hL
      refine h.congr fun i => ?_
      exact unweight_weighted (hGsupp i n)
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
        have := hcauchy 0 1 n (R + 1) (R' + 1) hn (Nat.le_add_left _ _) (Nat.add_le_add_right h 1) x (hx _).1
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

/-- The theorem "The sphere", from the four statements on the outputs with finitely many modes and on the summation. -/
public theorem RegOutputs.of_inputs (h1 : RegBallPole.Stmt) (h2 : RegBallCauchy.Stmt) (h3 : RegBallBound.Stmt)
    (h4 : RegSeries.Stmt) : RegOutputs.Stmt := by
  intro D m ell M hD hell
  let M' : ℕ → ℝ := fun r => max (M r) 0
  have hM' : ∀ r, 0 ≤ M' r := fun r => le_max_right _ _
  -- an accretive operator with the kernel of the coefficient
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof (D + 1) 0
  obtain ⟨K, hK, eps, heps, heps1, hop⟩ := hr m ell (M' r) hell (hM' r)
  obtain ⟨b, p, q, hb, hpole⟩ := h1 D m (ell / 2) K hD (by positivity) hK.le
  -- the uniform bounds
  have hB : ∀ s : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∃ r : ℕ,
      ∀ (A : Coeff (D + 1) m) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)),
        SmoothCoefficients A → Elliptic ell A → CoefficientBound r (M' r) A → PhaseKernelRep A 1 0 L →
        ∀ (n : Point (D + 1)) (R : ℕ), ‖n‖ = 1 →
          (∀ f : PhaseSeq (D + 1) (PhaseVec (Fin m)), ModeSobolev (s + 1) f →
            phaseNorm s (ballFlux L R n f) ≤ c * phaseNorm (s + 1) f) ∧
          ∀ g : PhaseSeq (D + 1) (PhaseGrad (D + 1) m), ModeSobolev (s + 1) g →
            phaseNorm s (ballGradient L R n g) ≤ c * phaseNorm (s + 1) g := by
    intro s
    obtain ⟨r, hr⟩ := h3 (D + 1) s
    obtain ⟨c, hc, h⟩ := hr m ell (M' r) hell (hM' r)
    exact ⟨c, hc.le, r, h⟩
  choose cB hcB rB hB using hB
  -- the rapid convergence
  have hC : ∀ s N : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∃ r s' : ℕ,
      ∀ (A : Coeff (D + 1) m) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)),
        SmoothCoefficients A → Elliptic ell A → CoefficientBound r (M' r) A → PhaseKernelRep A 1 0 L →
        ∀ (n : Point (D + 1)) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
          (∀ f : PhaseSeq (D + 1) (PhaseVec (Fin m)), ModeSobolev s' f →
            phaseNorm s (ballFlux L R' n f - ballFlux L R n f : PhaseSeq (D + 1) (PhaseVec (Fin m))) ≤
              c * ((R : ℝ) ^ N)⁻¹ * phaseNorm s' f) ∧
          ∀ g : PhaseSeq (D + 1) (PhaseGrad (D + 1) m), ModeSobolev s' g →
            phaseNorm s (ballGradient L R' n g - ballGradient L R n g : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)) ≤
              c * ((R : ℝ) ^ N)⁻¹ * phaseNorm s' g := by
    intro s N
    obtain ⟨r, s', hr⟩ := h2 (D + 1) s N
    obtain ⟨c, hc, h⟩ := hr m ell (M' r) hell (hM' r)
    exact ⟨c, hc.le, r, s', h⟩
  choose cC hcC rC sC hC using hC
  obtain ⟨C, hmain⟩ := of_family h4 D b hD hb M p q cB cC sC hcB hcC
  refine ⟨C, fun A L e hA hell' hbound hrep he => ?_⟩
  have hbound' : ∀ r, CoefficientBound r (M' r) A := fun r r' hr' y hy i j α β =>
    (hbound r r' hr' y hy i j α β).trans (le_max_left _ _)
  have hacc : PhaseAccretive (ell / 2) K L := by
    obtain ⟨L₀, hL₀, hrep₀⟩ := hop A hell' hA (hbound' _) eps heps le_rfl
    have : L = L₀ := by
      refine lp.ext_continuousLinearMap (by norm_num) fun j => ?_
      refine ContinuousLinearMap.ext fun v => ?_
      refine lp.ext (funext fun k => ?_)
      change L (lp.single 2 j v) k = L₀ (lp.single 2 j v) k
      rw [hrep j k v, hrep₀ j k v]
      simp [phaseWeight]
    rwa [this]
  constructor
  · exact hmain (PhaseVec (Fin m)) (fun R n => ballFlux L R n) e he
      (fun R n y k hk => ballFlux_support L R n y k hk)
      (fun R hR => (hpole L e R hacc he hR).1)
      (fun s R n hn => (hB s A L hA hell' (hbound' _) hrep n R hn).1)
      (fun s N n R R' hn h1 h2 => (hC s N A L hA hell' (hbound' _) hrep n R R' hn h1 h2).1)
  · exact hmain (PhaseGrad (D + 1) m) (fun R n => ballGradient L R n) e he
      (fun R n y k hk => ballGradient_support L R n y k hk)
      (fun R hR => (hpole L e R hacc he hR).2)
      (fun s R n hn => (hB s A L hA hell' (hbound' _) hrep n R hn).2)
      (fun s N n R R' hn h1 h2 => (hC s N A L hA hell' (hbound' _) hrep n R R' hn h1 h2).2)

end BoundaryLayers
