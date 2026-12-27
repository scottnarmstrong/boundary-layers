/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.Algebra

/-! The layers of one piece, summed over the orders, solve the equation up to the last flux and the derivatives of
the cut-off. Expansion paper, proof of Lemma 8.2, Step 2. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

private theorem sum_previous {M : Type*} [AddCommMonoid M] (X : ℕ → M) {l L : ℕ} (h : l ≤ L) :
    (∑ j ∈ Finset.Icc l L, previous l X j) + X L = ∑ j ∈ Finset.Icc l L, X j := by
  induction L, h using Nat.le_induction with
  | base => simp [previous]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← ih]
    have : previous l X (n + 1) = X n := by
      rw [previous, ite_eq_right (by omega), Nat.add_sub_cancel]
    rw [this]

private theorem frozenD_sum {ι : Type*} (s : Finset ι) (ν : Point d) (k : Fin d) {F : ι → LayerField d m}
    {z : Point d × Point d × ℝ} (h : ∀ j ∈ s, DifferentiableAt ℝ (F j) z) :
    frozenD ν k (fun w => ∑ j ∈ s, F j w) z = ∑ j ∈ s, frozenD ν k (F j) z := by
  unfold frozenD
  rw [fderiv_fun_sum h]
  simp

private theorem defect_sum {ι : Type*} (s : Finset ι) (ε : ℝ) (ν : Point d) (k : Fin d) {F : ι → LayerField d m}
    {z : Point d × Point d × ℝ} (h : ∀ j ∈ s, DifferentiableAt ℝ (F j) (col.foot z.1, z.2)) :
    defect col ε ν k (fun w => ∑ j ∈ s, F j w) z = ∑ j ∈ s, defect col ε ν k (F j) z := by
  unfold defect
  simp only [fderiv_fun_sum h, _root_.sum_apply, Finset.smul_sum, Finset.sum_add_distrib]

private theorem defect_zero (ε : ℝ) (ν : Point d) (k : Fin d) (z : Point d × Point d × ℝ) :
    defect col ε ν k (0 : LayerField d m) z = 0 := by
  unfold defect
  simp

/-- The residual of the layers of one piece. -/
public theorem piece_bound (col : Collar Ω) (hC : Expansion.LayerChain.Stmt) (hd : 2 ≤ d) (L r : ℕ)
    (CD CD' M₀ : ℝ) (hCD : 0 ≤ CD) (hCD' : 0 ≤ CD') (hM₀ : 0 ≤ M₀) : ∃ K ≥ (0 : ℝ),
    ∀ (A : Coeff d m) (χ : Corrector d m) (f g : TwoScale d m) (q Θ H : ℝ) (σ : ℕ) (P : Patches d)
      (E : Fields d m P) (α : Fin P.card),
    0 < q → q ≤ 1 → q ^ 4 ≤ col.radius / 4 → 0 ≤ Θ → SmoothCoefficients A → CoefficientBound (r + 4) M₀ A →
    IsExpansion col A χ f g (q ^ 4) L P E → P.birth α ≤ L →
    (∀ j ≤ L, P.birth α ≤ j → PieceBounds col q j (r + 3) (L + 1) (Θ * q ^ j) E α) →
    FrozenPiece Ω q H σ (P.support Ω α) (P.ref α) (P.scale α) →
    (∀ F : LayerField d m, IsLayerField col (P.support Ω α) F → ∀ i,
      IsLayerField col (P.support Ω α) (defect col (q ^ 4) (P.ref α) i F) ∧
      ∀ B : ℝ → ℝ, LayerBound col (q ^ 3 * P.scale α) (r + 1) B F →
        LayerBound col (q ^ 3 * P.scale α) r (fun t => CD * (q / P.scale α) * B t)
          (defect col (q ^ 4) (P.ref α) i F)) →
    (∀ F : LayerField d m, IsLayerField col (P.support Ω α) F → ∀ i,
      IsLayerField col (P.support Ω α) (defect col (q ^ 4) (P.ref α) i F) ∧
      ∀ B : ℝ → ℝ, LayerBound col (q ^ 3 * P.scale α) (r + 3) B F →
        LayerBound col (q ^ 3 * P.scale α) (r + 2) (fun t => CD' * (q / P.scale α) * B t)
          (defect col (q ^ 4) (P.ref α) i F)) →
    ∀ x ∈ Ω.interior, Ω.dist x ≤ col.radius / 2 →
      JetBound ((q ^ 4) • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => K * Θ * q ^ (L + 1))
        (dv (q ^ 4) (flx A (q ^ 4) fun y => col.ζ (Ω.dist y) •
          ∑ j ∈ Finset.Icc (P.birth α) L, E.Z α j (col.foot y, (q ^ 4)⁻¹ • y, Ω.dist y / q ^ 4))) := by
  obtain ⟨Cz, hCz0, hCz⟩ := cutoff_comp col col.ζ col.smooth_cutoffs.1 col.radius (r + 2)
  obtain ⟨Kr, hKr0, hKr⟩ := layer_comp (m := m) col r
  obtain ⟨Ks, hKs0, hKs⟩ := layer_comp (m := m) col (r + 1)
  have hr0 := col.radius_pos
  set CB : ℝ := 2 ^ (r + 2) * d * m ^ 2 * M₀ * CD' with hCB
  have hCB0 : 0 ≤ CB := by positivity
  set τ0 : ℝ := (4 / col.radius) ^ (L + 1) with hτ0
  have hτ00 : 0 ≤ τ0 := by positivity
  set K1 : ℝ := 2 ^ r * Cz * (Kr * (d * (CD + CB + CD * CB))) with hK1
  set K2 : ℝ := d * (2 ^ r * Cz * (Kr * (((L : ℝ) + 1 + CB) * τ0))) with hK2
  set K3 : ℝ := d * (2 ^ (r + 1) * d * m ^ 2 * M₀ * (2 ^ (r + 1) * Cz * (Ks * (((L : ℝ) + 1) * τ0))))
    with hK3
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  refine ⟨K1 + K2 + K3, by positivity, ?_⟩
  intro A χ f g q Θ H σ P E α hq hq1 hqr hΘ hA hAk hE hl hpb hfz hdef hdef' x hx hdx
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ hq.le hq1
  set T : ℝ := P.scale α with hTd
  have hT : 1 ≤ T := hfz.scale.1
  have hT0 : 0 < T := by linarith
  set ν : Point d := P.ref α with hνd
  set S0 : Set (Point d) := P.support Ω α with hS0
  set l : ℕ := P.birth α with hld
  set lam : ℝ := q ^ 3 * T with hlam
  have hlam0 : 0 < lam := by positivity
  have hεlam : ε ≤ lam := by
    have h1 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hT)
  have hqT : q / T ≤ q := div_le_self hq.le hT
  have hqT0 : 0 ≤ q / T := by positivity
  have hqT1 : q / T ≤ 1 := hqT.trans hq1
  set J : Finset ℕ := Finset.Icc l L with hJ
  have hJm : ∀ j ∈ J, l ≤ j ∧ j ≤ L := fun j hj => Finset.mem_Icc.1 hj
  have hLJ : L ∈ J := Finset.mem_Icc.2 ⟨hl, le_rfl⟩
  have hJcard : (J.card : ℝ) ≤ L + 1 := by
    have h1 : J.card ≤ L + 1 := by
      rw [hJ, Nat.card_Icc]
      omega
    exact_mod_cast h1
  have PB := fun j (hj : j ∈ J) => hpb j (hJm j hj).2 (hJm j hj).1
  have PL := PB L hLJ
  have lZ : ∀ j ∈ J, IsLayerField col S0 (E.Z α j) := fun j hj => (PB j hj).layer_field.1.1
  have lQ : ∀ j ∈ J, ∀ i, IsLayerField col S0 (E.Q α j i) := fun j hj i => ((PB j hj).layer_field.2 i).1
  set S : LayerField d m := fun z => ∑ j ∈ J, E.Z α j z with hS
  set B : Fin d → LayerField d m := fun i z => act (A z.2.1) (fun k => defect col ε ν k (E.Z α L) z) i with hB
  set Pp : Fin d → LayerField d m := fun i z => (∑ j ∈ J, E.Q α j i z) + B i z with hPp
  set ρ : LayerField d m := fun z => ∑ i, (defect col ε ν i (E.Q α L i) z +
    (frozenD ν i (B i) z + defect col ε ν i (B i) z)) with hρ
  have lS : IsLayerField col S0 S := layer_sum J lZ
  have lRZ : ∀ k, IsLayerField col S0 (defect col ε ν k (E.Z α L)) := fun k => (hdef _ (lZ L hLJ) k).1
  have lB : ∀ i, IsLayerField col S0 (B i) := fun i => layer_act hA lRZ i
  have lP : ∀ i, IsLayerField col S0 (Pp i) := fun i => layer_add (layer_sum J fun j hj => lQ j hj i) (lB i)
  have dL : ∀ {F : LayerField d m}, IsLayerField col S0 F → ∀ z ∈ layerSet col, DifferentiableAt ℝ F z :=
    fun hF z hz => (Stages.smoothNear_contDiffAt hF.smooth hz).differentiableAt (by simp)
  have hfootz : ∀ z ∈ layerSet col, (col.foot z.1, z.2) ∈ layerSet col := fun z hz =>
    ⟨boundary_subset_region (col.foot_mem_boundary (region_subset hz.1)), hz.2⟩
  -- the flux of the sum of the layers
  have hflux : ∀ z ∈ layerSet col, ∀ i,
      act (A z.2.1) (fun k => frozenD ν k S z + defect col ε ν k S z) i = Pp i z := by
    intro z hz i
    have hstep : ∀ j ∈ J, E.Q α j i z = act (A z.2.1) (fun k => frozenD ν k (E.Z α j) z +
        previous l (fun j => defect col ε ν k (E.Z α j) z) j) i := by
      intro j hj
      have hs := hE.layer α j (hJm j hj).2 (hJm j hj).1
      rw [hs.flux z i]
      congr 1
      funext k
      rw [frozenD_eq_of_step hs (lZ j hj).smooth (PB j hj).tail_field (PB j hj).free hfz.unit hz k]
      congr 1
      unfold previous
      split_ifs
      · exact defect_zero _ _ _ _
      · rfl
    have hsum : ∀ k, frozenD ν k S z + defect col ε ν k S z =
        (∑ j ∈ J, (frozenD ν k (E.Z α j) z + previous l (fun j => defect col ε ν k (E.Z α j) z) j)) +
          defect col ε ν k (E.Z α L) z := by
      intro k
      rw [hS, frozenD_sum J ν k fun j hj => dL (lZ j hj) z hz,
        defect_sum J ε ν k fun j hj => dL (lZ j hj) _ (hfootz z hz), Finset.sum_add_distrib, add_assoc,
        sum_previous (fun j => defect col ε ν k (E.Z α j) z) hl]
    simp only [hsum]
    rw [act_add, act_sum]
    simp only [hPp, hB]
    rw [Finset.sum_congr rfl hstep]
  -- its divergence
  have hdiv : ∀ z ∈ layerSet col, 0 < z.2.2 →
      ∑ i, (frozenD ν i (Pp i) z + defect col ε ν i (Pp i) z) = ρ z := by
    intro z hz ht
    have h1 : ∀ i, frozenD ν i (Pp i) z = (∑ j ∈ J, frozenD ν i (E.Q α j i) z) + frozenD ν i (B i) z := by
      intro i
      have h2 : DifferentiableAt ℝ (fun z => ∑ j ∈ J, E.Q α j i z) z :=
        DifferentiableAt.fun_sum fun j hj => dL (lQ j hj i) z hz
      rw [← frozenD_sum J ν i fun j hj => dL (lQ j hj i) z hz]
      unfold frozenD
      rw [hPp, fderiv_fun_add h2 (dL (lB i) z hz)]
      rfl
    have h3 : ∀ i, defect col ε ν i (Pp i) z =
        (∑ j ∈ J, defect col ε ν i (E.Q α j i) z) + defect col ε ν i (B i) z := by
      intro i
      have h2 : DifferentiableAt ℝ (fun z => ∑ j ∈ J, E.Q α j i z) (col.foot z.1, z.2) :=
        DifferentiableAt.fun_sum fun j hj => dL (lQ j hj i) _ (hfootz z hz)
      rw [← defect_sum J ε ν i fun j hj => dL (lQ j hj i) _ (hfootz z hz)]
      unfold defect
      simp only [hPp, fderiv_fun_add h2 (dL (lB i) _ (hfootz z hz)), add_apply, smul_add]
      abel
    have heq : ∑ i, ∑ j ∈ J, frozenD ν i (E.Q α j i) z =
        -∑ i, ∑ j ∈ J, previous l (fun j => defect col ε ν i (E.Q α j i) z) j := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => previous l (fun j => defect col ε ν i (E.Q α j i) z) j),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(hE.layer α j (hJm j hj).2 (hJm j hj).1).equation z hz ht]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change defect col ε ν i (previous l (E.Q α) j i) z = _
      unfold previous
      split_ifs
      · exact defect_zero _ _ _ _
      · rfl
    have htel : ∀ i, ∑ j ∈ J, defect col ε ν i (E.Q α j i) z =
        (∑ j ∈ J, previous l (fun j => defect col ε ν i (E.Q α j i) z) j) + defect col ε ν i (E.Q α L i) z :=
      fun i => (sum_previous (fun j => defect col ε ν i (E.Q α j i) z) hl).symm
    simp only [h1, h3, htel, hρ, Finset.sum_add_distrib]
    rw [heq]
    abel
  -- bounds for the layer fields
  set wt : ℝ → ℝ := fun t => layerWeight T (L + 1) t with hwt
  have hwt0 : ∀ z ∈ layerSet col, 0 ≤ wt z.2.2 := fun z hz => weight_nonneg hT0.le _ hz.2
  have hwt1 : ∀ z ∈ layerSet col, wt z.2.2 ≤ 1 := fun z hz => weight_le_one hT0.le _ hz.2
  have hΘq : ∀ j, 0 ≤ Θ * q ^ j := fun j => mul_nonneg hΘ (pow_nonneg hq.le _)
  have hΘqle : ∀ j, Θ * q ^ j ≤ Θ := fun j => mul_le_of_le_one_right hΘ (pow_le_one₀ hq.le hq1)
  have hsumΘ : ∀ z ∈ layerSet col, ∑ j ∈ J, Θ * q ^ j * wt z.2.2 ≤ ((L : ℝ) + 1) * Θ * wt z.2.2 := by
    intro z hz
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hΘqle j) (hwt0 z hz)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hJcard (mul_nonneg hΘ (hwt0 z hz))
  have bS : LayerBound col lam (r + 1) (fun t => ((L : ℝ) + 1) * Θ * wt t) S := by
    have h := JetBound.finset_sum J (fun j hj => (PB j hj).step.value.of_le (r' := r + 1) (by omega))
      (fun j hj => (lZ j hj).smooth)
    exact h.mono fun z hz => hsumΘ z hz
  have bRZ : ∀ k, LayerBound col lam (r + 2) (fun t => CD' * (q / T) * (Θ * q ^ L * wt t))
      (defect col ε ν k (E.Z α L)) := fun k => (hdef' _ (lZ L hLJ) k).2 _ PL.step.value
  have bB : ∀ i, LayerBound col lam (r + 2) (fun t => CB * (q / T) * (Θ * q ^ L) * wt t) (B i) := by
    intro i
    have h := JetBound.act (A := fun z : Point d × Point d × ℝ => A z.2.1)
      (Gr := fun k => defect col ε ν k (E.Z α L)) (L := slowScale d (Point d × ℝ) lam) (r := r + 2)
      (S := layerSet col) (Ba := fun _ => M₀) (Bg := fun z => CD' * (q / T) * (Θ * q ^ L * wt z.2.2))
      (fun i j a b => by
        refine coeff_jet hA hAk (by omega)
          ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))
          _ ?_ _ i j a b
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        exact (norm_fst_le v.2).trans (norm_snd_le v))
      bRZ (fun i j a b => Stages.smoothNear_of_contDiff ((hA.2 i j a b).comp (contDiff_fst.comp contDiff_snd)))
      (fun k => (lRZ k).smooth) i
    refine h.mono fun z _ => le_of_eq ?_
    rw [hCB]
    ring
  have bB' : ∀ i, LayerBound col lam (r + 2) (fun _ => CB * q * (Θ * q ^ L)) (B i) := by
    intro i
    refine (bB i).mono fun z hz => ?_
    refine (mul_le_of_le_one_right (by have := hΘq L; positivity) (hwt1 z hz)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqT hCB0) (hΘq L)
  have bQ : ∀ j ∈ J, ∀ i, LayerBound col lam (r + 3) (fun t => Θ * q ^ j * wt t) (E.Q α j i) := by
    intro j hj i
    refine ((PB j hj).step.flux i).mono fun z hz => ?_
    exact div_le_self (mul_nonneg (hΘq j) (hwt0 z hz)) (le_add_of_nonneg_right hz.2)
  have bP : ∀ i, LayerBound col lam r (fun t => ((L : ℝ) + 1 + CB) * Θ * wt t) (Pp i) := by
    intro i
    have h1 := JetBound.finset_sum J (fun j hj => (bQ j hj i).of_le (r' := r) (by omega))
      (fun j hj => (lQ j hj i).smooth)
    have h2 := h1.add ((bB i).of_le (r' := r) (by omega)) (SmoothNear.finset_sum J fun j hj => (lQ j hj i).smooth)
      (lB i).smooth
    refine h2.mono fun z hz => ?_
    have h3 : CB * (q / T) * (Θ * q ^ L) * wt z.2.2 ≤ CB * Θ * wt z.2.2 := by
      refine mul_le_mul_of_nonneg_right ?_ (hwt0 z hz)
      exact mul_le_mul (mul_le_of_le_one_right hCB0 hqT1) (hΘqle L) (hΘq L) hCB0
    refine (add_le_add (hsumΘ z hz) h3).trans (le_of_eq ?_)
    ring
  have sfr : ∀ i, SmoothNear (layerSet col) (frozenD ν i (B i)) := fun i =>
    (lB i).smooth.fderiv_apply (0, basis i, -ν i)
  have bρ : LayerBound col lam r (fun _ => d * (CD + CB + CD * CB) * (Θ * q ^ (L + 1))) ρ := by
    have hterm : ∀ i, LayerBound col lam r (fun _ => (CD + CB + CD * CB) * (Θ * q ^ (L + 1)))
        (fun z => defect col ε ν i (E.Q α L i) z + (frozenD ν i (B i) z + defect col ε ν i (B i) z)) := by
      intro i
      have h1 := (hdef _ (lQ L hLJ i) i).2 (fun t => Θ * q ^ L * wt t) ((bQ L hLJ i).of_le (r' := r + 1) (by omega))
      have h2 : LayerBound col lam r (fun _ => CB * q * (Θ * q ^ L)) (frozenD ν i (B i)) := by
        have h3 := ((bB' i).of_le (r' := r + 1) (by omega)).fderiv_apply (lB i).smooth (0, basis i, -ν i)
        have e : slowScale d (Point d × ℝ) lam (0, basis i, -ν i) = (0, basis i, -ν i) := by
          change (lam • (0 : Point d), _) = _
          rw [smul_zero]
          rfl
        rw [e] at h3
        refine h3.mono fun z _ => ?_
        have hnorm : ‖((0 : Point d), (basis i : Point d), -ν i)‖ ≤ 1 := by
          have hb : ‖(basis i : Point d)‖ ≤ 1 := by simp [BoundaryLayers.basis]
          have hn : ‖-ν i‖ ≤ 1 := by
            rw [norm_neg]
            exact (PiLp.norm_apply_le ν i).trans hfz.unit.le
          simp only [Prod.norm_def, norm_zero]
          exact max_le zero_le_one (max_le hb hn)
        refine mul_le_of_le_one_left ?_ hnorm
        exact mul_nonneg (mul_nonneg hCB0 hq.le) (hΘq L)
      have h4 := (hdef _ (lB i) i).2 (fun _ => CB * q * (Θ * q ^ L)) ((bB' i).of_le (r' := r + 1) (by omega))
      have sd1 := (hdef _ (lQ L hLJ i) i).1.smooth
      have sd2 := (hdef _ (lB i) i).1.smooth
      refine (h1.add (h2.add h4 (sfr i) sd2) sd1 (Stages.smoothNear_add (sfr i) sd2)).mono fun z hz => ?_
      have e1 : CD * (q / T) * (Θ * q ^ L * wt z.2.2) ≤ CD * (Θ * q ^ (L + 1)) := by
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hqT hCD)
          (mul_le_of_le_one_right (hΘq L) (hwt1 z hz)) (mul_nonneg (hΘq L) (hwt0 z hz))
          (mul_nonneg hCD hq.le)).trans (le_of_eq ?_)
        ring
      have e2 : CB * q * (Θ * q ^ L) = CB * (Θ * q ^ (L + 1)) := by ring
      have e3 : CD * (q / T) * (CB * q * (Θ * q ^ L)) ≤ CD * CB * (Θ * q ^ (L + 1)) := by
        rw [e2]
        refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCD hqT1)
          (mul_nonneg hCB0 (hΘq _))).trans (le_of_eq ?_)
        ring
      refine (add_le_add e1 (add_le_add e2.le e3)).trans (le_of_eq ?_)
      ring
    have h := JetBound.finset_sum Finset.univ (fun i _ => hterm i) (fun i _ =>
      Stages.smoothNear_add (hdef _ (lQ L hLJ i) i).1.smooth
        (Stages.smoothNear_add (sfr i) (hdef _ (lB i) i).1.smooth))
    refine h.mono fun _ _ => le_of_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have sρ : SmoothNear (layerSet col) ρ := SmoothNear.finset_sum _ fun i _ =>
    Stages.smoothNear_add (hdef _ (lQ L hLJ i) i).1.smooth
      (Stages.smoothNear_add (sfr i) (hdef _ (lB i) i).1.smooth)
  -- the point
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have hxr : x ∈ col.region := (mem_region_iff hd x).2 (by rw [← hδ]; linarith)
  have hdep : col.depth x = δ := (dist_eq_depth hxr (subset_closure hx)).symm
  have hdep0 : 0 ≤ col.depth x := hdep ▸ hδ0
  set N : Set (Point d) := Ω.interior ∩ {y | Ω.dist y < 5 * col.radius / 8} with hN
  have hNo : IsOpen N := (Collar.isOpen_domain Ω).inter (isOpen_lt (continuous_dist Ω) continuous_const)
  have hxN : x ∈ N := ⟨hx, show Ω.dist x < 5 * col.radius / 8 by rw [← hδ]; linarith⟩
  have hNr : ∀ y ∈ N, y ∈ col.region := fun y hy => by
    refine (mem_region_iff hd y).2 (lt_trans hy.2 ?_)
    linarith
  have hNd : ∀ y ∈ N, Ω.dist y = col.depth y := fun y hy => dist_eq_depth (hNr y hy) (subset_closure hy.1)
  have hNm : ∀ y ∈ N, phi col ε y ∈ layerSet col := fun y hy =>
    phi_mem hε0 (hNr y hy) (hNd y hy ▸ infDist_nonneg)
  have sΦ : ∀ {F : LayerField d m}, SmoothNear (layerSet col) F → ∀ y ∈ N,
      ContDiffAt ℝ ∞ (fun y => F (phi col ε y)) y := fun hF y hy =>
    (Stages.smoothNear_contDiffAt hF (hNm y hy)).comp y
      ((contDiffOn_phi ε).contDiffAt (isOpen_region.mem_nhds (hNr y hy)))
  set zd : Point d → ℝ := fun y => col.ζ (col.depth y / 1) with hzd
  have szd : ContDiffOn ℝ ∞ zd N := (col.smooth_cutoffs.1.comp_contDiffOn (contDiffOn_depth.div_const 1)).mono hNr
  have szd' : ∀ y ∈ N, ContDiffAt ℝ ∞ zd y := fun y hy => szd.contDiffAt (hNo.mem_nhds hy)
  have sdzd : ∀ i, ContDiffOn ℝ ∞ (fun y => ε • derivCoord i zd y) N := fun i =>
    (((szd.fderiv_of_isOpen (m := ∞) hNo (by simp)).clm_apply contDiffOn_const).const_smul ε)
  set w : Field d m := fun y => col.ζ (Ω.dist y) • ∑ j ∈ J, E.Z α j (col.foot y, ε⁻¹ • y, Ω.dist y / ε) with hw
  have hwN : ∀ y ∈ N, w =ᶠ[𝓝 y] fun y => zd y • S (phi col ε y) := by
    intro y hy
    filter_upwards [hNo.mem_nhds hy] with v hv
    simp only [hw, hzd, hS, hNd v hv, div_one, phi]
  have chain : ∀ {F : LayerField d m}, IsLayerField col S0 F → ∀ y ∈ N, ∀ i,
      ε • derivCoord i (fun y => F (phi col ε y)) y =
        frozenD ν i F (phi col ε y) + defect col ε ν i F (phi col ε y) := by
    intro F hF y hy i
    have h1 := hC Ω col hd ε ν S0 F hε0 hF y hy.1 hy.2 i
    have e : (fun x => F (col.foot x, ε⁻¹ • x, Ω.dist x / ε)) =ᶠ[𝓝 y] fun y => F (phi col ε y) := by
      filter_upwards [hNo.mem_nhds hy] with v hv
      rw [hNd v hv, phi]
    unfold derivCoord at h1 ⊢
    rw [e.fderiv_eq] at h1
    rw [h1, hNd y hy]
    rfl
  set Ξ : Fin d → Field d m := fun i y =>
    act (A (ε⁻¹ • y)) (fun k => (ε • derivCoord k zd y) • S (phi col ε y)) i with hΞ
  have sG : ∀ k, ∀ y ∈ N, ContDiffAt ℝ ∞ (fun y => (ε • derivCoord k zd y) • S (phi col ε y)) y := fun k y hy =>
    ((sdzd k).contDiffAt (hNo.mem_nhds hy)).smul (sΦ lS.smooth y hy)
  have sA : ∀ i j a b (y : Point d), ContDiffAt ℝ ∞ (fun y => A (ε⁻¹ • y) i j a b) y := fun i j a b y =>
    ((hA.2 i j a b).comp (contDiff_const_smul _)).contDiffAt
  have ssing : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Point d → F),
      (∀ y ∈ N, ContDiffAt ℝ ∞ v y) → SmoothNear {x} v := fun v hv =>
    smoothNear_singleton hNo (fun y hy => (hv y hy).contDiffWithinAt) hxN
  have sΞ : ∀ i, ∀ y ∈ N, ContDiffAt ℝ ∞ (Ξ i) y := by
    intro i y hy
    exact Stages.smoothNear_contDiffAt (S := {y}) (Stages.smoothNear_act (A := fun y => A (ε⁻¹ • y))
      (G := fun k y => (ε • derivCoord k zd y) • S (phi col ε y))
      (fun i j a b => Stages.smoothNear_of_contDiff ((hA.2 i j a b).comp (contDiff_const_smul _)))
      (fun k => smoothNear_singleton hNo (fun v hv => (sG k v hv).contDiffWithinAt) hy) i) rfl
  have hflx : ∀ y ∈ N, ∀ i, flx A ε w i y = zd y • Pp i (phi col ε y) + Ξ i y := by
    intro y hy i
    have h1 : ∀ k, ε • derivCoord k w y = zd y • (frozenD ν k S (phi col ε y) + defect col ε ν k S (phi col ε y)) +
        (ε • derivCoord k zd y) • S (phi col ε y) := by
      intro k
      have h2 : derivCoord k w y = zd y • derivCoord k (fun y => S (phi col ε y)) y +
          derivCoord k zd y • S (phi col ε y) := by
        unfold derivCoord
        rw [(hwN y hy).fderiv_eq, fderiv_fun_smul ((szd' y hy).differentiableAt (by simp))
          ((sΦ lS.smooth y hy).differentiableAt (by simp))]
        rfl
      rw [h2, smul_add, smul_comm, chain lS y hy, smul_assoc ε]
    simp only [flx, h1]
    rw [act_add, act_smul]
    exact congrArg (fun v => zd y • v + Ξ i y) (hflux _ (hNm y hy) i)
  have hdv : ∀ y ∈ N, dv ε (flx A ε w) y = zd y • ρ (phi col ε y) +
      (∑ i, (ε • derivCoord i zd y) • Pp i (phi col ε y)) + ∑ i, ε • derivCoord i (Ξ i) y := by
    intro y hy
    have h1 : ∀ i, ε • derivCoord i (flx A ε w i) y =
        zd y • (frozenD ν i (Pp i) (phi col ε y) + defect col ε ν i (Pp i) (phi col ε y)) +
        (ε • derivCoord i zd y) • Pp i (phi col ε y) + ε • derivCoord i (Ξ i) y := by
      intro i
      have e : flx A ε w i =ᶠ[𝓝 y] fun y => zd y • Pp i (phi col ε y) + Ξ i y := by
        filter_upwards [hNo.mem_nhds hy] with v hv
        exact hflx v hv i
      have d1 := (szd' y hy).differentiableAt (n := ∞) (by simp)
      have d2 := (sΦ (lP i).smooth y hy).differentiableAt (by simp)
      have h2 : derivCoord i (flx A ε w i) y = zd y • derivCoord i (fun y => Pp i (phi col ε y)) y +
          derivCoord i zd y • Pp i (phi col ε y) + derivCoord i (Ξ i) y := by
        unfold derivCoord
        rw [e.fderiv_eq, fderiv_fun_add (d1.fun_smul d2) ((sΞ i y hy).differentiableAt (by simp)),
          fderiv_fun_smul d1 d2]
        rfl
      rw [h2, smul_add, smul_add, smul_comm ε (zd y), chain (lP i) y hy, smul_assoc ε]
    have ht : 0 < (phi col ε y).2.2 := by
      refine div_pos ?_ hε0
      have h2 := (col.coordinates y (region_subset (hNr y hy))).2.2.2.1 hy.1
      exact h2
    simp only [dv, h1, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← hdiv _ (hNm y hy) ht, Finset.sum_add_distrib]
  -- the bounds at the point
  have hRz : |col.depth x / 1| ≤ col.radius := by
    rw [div_one, abs_of_nonneg hdep0, hdep]
    linarith
  have jzd : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => Cz) zd :=
    (hCz ε 1 hε0 hε1 hε1 x hxr hRz).of_le (by omega)
  have jρ : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => Kr * (d * (CD + CB + CD * CB) * (Θ * q ^ (L + 1)))) (fun y => ρ (phi col ε y)) :=
    hKr ρ _ lam ε hε0 hε1 hεlam bρ sρ x hxr hdep0
  have j1 : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => K1 * Θ * q ^ (L + 1))
      (fun y => zd y • ρ (phi col ε y)) := by
    refine (jzd.smul jρ (ssing zd szd') (ssing _ (sΦ sρ))).mono fun _ _ => le_of_eq ?_
    rw [hK1]
    ring
  have hΘL : 0 ≤ Θ * q ^ (L + 1) := hΘq _
  rcases lt_or_ge δ (col.radius / 4) with hnear | hfar
  · refine (j1.mono fun _ _ => ?_).congr_near fun z hz => ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΘ) (pow_nonneg hq.le _)
    rw [mem_singleton_iff.1 hz]
    set N' : Set (Point d) := N ∩ {y | Ω.dist y < col.radius / 4} with hN'
    have hN'o : IsOpen N' := hNo.inter (isOpen_lt (continuous_dist Ω) continuous_const)
    have hxN' : x ∈ N' := ⟨hxN, hnear⟩
    have h1 : ∀ y ∈ N', ∀ i, derivCoord i zd y = 0 := by
      intro y hy i
      have e : zd =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [hN'o.mem_nhds hy] with v hv
        refine col.ζ_spec.1 _ ?_
        rw [div_one, ← hNd v hv.1, abs_of_nonneg (show 0 ≤ Ω.dist v from infDist_nonneg)]
        exact le_of_lt hv.2
      unfold derivCoord
      rw [e.fderiv_eq]
      simp
    filter_upwards [hN'o.mem_nhds hxN'] with y hy
    have h2 : ∀ i, derivCoord i (Ξ i) y = 0 := by
      intro i
      have e : Ξ i =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hN'o.mem_nhds hy] with v hv
        simp only [hΞ, h1 v hv, smul_zero, zero_smul, act_zero]
      unfold derivCoord
      rw [e.fderiv_eq]
      simp
    rw [hdv y hy.1]
    simp only [h1 y hy, h2, smul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  -- far from the boundary the layers are small
  have hτ : wt (col.depth x / ε) ≤ τ0 * q ^ (L + 1) := by
    have h1 : col.radius / (4 * q ^ 3) ≤ 1 + col.depth x / ε / T := by
      have h2 : col.radius / (4 * q ^ 3) ≤ col.depth x / ε / T := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : ε * T ≤ q ^ 3 := by
          have h4 := mul_le_mul_of_nonneg_left hfz.scale.2 hε0.le
          refine h4.trans (le_of_eq ?_)
          rw [hε]
          field_simp
        have h5 : col.radius ≤ 4 * col.depth x := by
          rw [hdep]
          linarith
        refine (mul_le_mul_of_nonneg_left h3 hr0.le).trans ?_
        refine (mul_le_mul_of_nonneg_right h5 (pow_nonneg hq.le 3)).trans (le_of_eq ?_)
        ring
      linarith
    have h6 : 0 < col.radius / (4 * q ^ 3) := by positivity
    have h7 : wt (col.depth x / ε) ≤ ((col.radius / (4 * q ^ 3)) ^ (L + 1))⁻¹ :=
      inv_anti₀ (pow_pos h6 _) (pow_le_pow_left₀ h6.le h1 _)
    refine h7.trans ?_
    have e : ((col.radius / (4 * q ^ 3)) ^ (L + 1))⁻¹ = τ0 * q ^ (3 * (L + 1)) := by
      rw [← inv_pow, hτ0, pow_mul, ← mul_pow]
      congr 1
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1 (by omega)) hτ00
  have hwt0x : 0 ≤ wt (col.depth x / ε) := weight_nonneg hT0.le _ (div_nonneg hdep0 hε0.le)
  have jdz : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) (r + 1) {x} (fun _ => Cz)
      (fun y => ε • derivCoord i zd y) := by
    intro i
    have h1 := eps_deriv_jet (hCz 1 1 one_pos le_rfl le_rfl x hxr hRz) (ssing zd szd') i
    have h2 : JetBound ((1 : ℝ) • ContinuousLinearMap.id ℝ (Point d)) (r + 1) {x} (fun _ => Cz)
        (fun y => derivCoord i zd y) := by
      simpa only [one_smul] using h1
    refine ((h2.smul_id_mono hε0.le hε1).const_smul
      (SmoothNear.fderiv_apply (ssing zd szd') (basis i)) ε).mono fun _ _ => ?_
    rw [abs_of_pos hε0]
    exact mul_le_of_le_one_left hCz0 hε1
  have sdz : ∀ i, SmoothNear {x} fun y => ε • derivCoord i zd y := fun i =>
    ssing _ fun y hy => (sdzd i).contDiffAt (hNo.mem_nhds hy)
  have jP : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => Kr * (((L : ℝ) + 1 + CB) * Θ * (τ0 * q ^ (L + 1)))) (fun y => Pp i (phi col ε y)) := by
    intro i
    refine (hKr (Pp i) _ lam ε hε0 hε1 hεlam (bP i) (lP i).smooth x hxr hdep0).mono fun _ _ => ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ ?_) hKr0
    exact mul_nonneg (by positivity) hΘ
  have j2 : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => 2 ^ r * Cz * (Kr * (((L : ℝ) + 1 + CB) * Θ * (τ0 * q ^ (L + 1)))))
      (fun y => (ε • derivCoord i zd y) • Pp i (phi col ε y)) := fun i =>
    ((jdz i).of_le (by omega)).smul (jP i) (sdz i) (ssing _ (sΦ (lP i).smooth))
  have jS : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) (r + 1) {x}
      (fun _ => Ks * (((L : ℝ) + 1) * Θ * (τ0 * q ^ (L + 1)))) (fun y => S (phi col ε y)) := by
    refine (hKs S _ lam ε hε0 hε1 hεlam bS lS.smooth x hxr hdep0).mono fun _ _ => ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ ?_) hKs0
    exact mul_nonneg (by positivity) hΘ
  have jG : ∀ k, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) (r + 1) {x}
      (fun _ => 2 ^ (r + 1) * Cz * (Ks * (((L : ℝ) + 1) * Θ * (τ0 * q ^ (L + 1)))))
      (fun y => (ε • derivCoord k zd y) • S (phi col ε y)) := fun k =>
    (jdz k).smul jS (sdz k) (ssing _ (sΦ lS.smooth))
  have jΞ : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) (r + 1) {x}
      (fun _ => 2 ^ (r + 1) * d * m ^ 2 * M₀ *
        (2 ^ (r + 1) * Cz * (Ks * (((L : ℝ) + 1) * Θ * (τ0 * q ^ (L + 1)))))) (Ξ i) := by
    intro i
    refine JetBound.act (A := fun y => A (ε⁻¹ • y))
      (Gr := fun k y => (ε • derivCoord k zd y) • S (phi col ε y)) (Ba := fun _ => M₀)
      (fun i j a b => ?_) jG (fun i j a b => ssing _ fun y _ => sA i j a b y) (fun k => ssing _ (sG k)) i
    refine coeff_jet hA hAk (by omega) (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)) _ ?_ _ i j a b
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖ε⁻¹ • (ε • v)‖ ≤ 1 * ‖v‖
    rw [smul_smul, inv_mul_cancel₀ hε0.ne', one_smul, one_mul]
  have j3 : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => 2 ^ (r + 1) * d * m ^ 2 * M₀ *
        (2 ^ (r + 1) * Cz * (Ks * (((L : ℝ) + 1) * Θ * (τ0 * q ^ (L + 1))))))
      (fun y => ε • derivCoord i (Ξ i) y) := fun i => eps_deriv_jet (jΞ i) (ssing _ (sΞ i)) i
  have s2 : ∀ i, SmoothNear {x} fun y => (ε • derivCoord i zd y) • Pp i (phi col ε y) := fun i =>
    (sdz i).bilinear (ssing _ (sΦ (lP i).smooth)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have s3 : ∀ i, SmoothNear {x} fun y => ε • derivCoord i (Ξ i) y := fun i =>
    (SmoothNear.fderiv_apply (ssing _ (sΞ i)) (basis i)).clm_comp (ε • ContinuousLinearMap.id ℝ (Value m))
  have s1 : SmoothNear {x} fun y => zd y • ρ (phi col ε y) :=
    (ssing zd szd').bilinear (ssing _ (sΦ sρ)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have J2 := JetBound.finset_sum Finset.univ (fun i _ => j2 i) (fun i _ => s2 i)
  have J3 := JetBound.finset_sum Finset.univ (fun i _ => j3 i) (fun i _ => s3 i)
  have Jall := (j1.add J2 s1 (SmoothNear.finset_sum _ fun i _ => s2 i)).add J3
    (Stages.smoothNear_add s1 (SmoothNear.finset_sum _ fun i _ => s2 i))
    (SmoothNear.finset_sum _ fun i _ => s3 i)
  refine (Jall.mono fun _ _ => le_of_eq ?_).congr_near fun z hz => ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hK2, hK3]
    ring
  rw [mem_singleton_iff.1 hz]
  filter_upwards [hNo.mem_nhds hxN] with y hy
  exact hdv y hy

end BoundaryLayers.Residual
