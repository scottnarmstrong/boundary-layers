/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.Algebra

/-! The equation for the interior part of the expansion: the fluxes telescope. Expansion paper, proof of Lemma 8.2,
Step 1. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-- The functions `v_j + K_j`, summed up to the order `L`. -/
@[expose] public def inPart {P : Patches d} (ε : ℝ) (L : ℕ) (E : Fields d m P) : Field d m :=
  fun y => ∑ j ∈ Finset.range (L + 1), (E.v j y + E.K j (y, ε⁻¹ • y))

/-- The part of the last flux which does not involve the last cell function. -/
@[expose] public def lastFlux {P : Patches d} (A : Coeff d m) (L : ℕ) (E : Fields d m P) (i : Fin d) :
    TwoScale d m :=
  fun z => act (A z.2) (fun k => derivCoord k (E.v L) z.1 + slowD k (E.K L) z) i

/-- What remains of the equation in the interior. -/
@[expose] public def innerRes {P : Patches d} (A : Coeff d m) (ε : ℝ) (n : ℕ) (E : Fields d m P) : TwoScale d m :=
  fun z => ε ^ 2 • (∑ i, slowD i (E.F (n + 1) i) z) +
    ε • ∑ i, (fastD i (lastFlux A (n + 2) E i) z + ε • slowD i (lastFlux A (n + 2) E i) z)

section

variable {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {L : ℕ} {P : Patches d}
  {E : Fields d m P}

public theorem contDiffOn_inner (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε L P E) :
    ContDiffOn ℝ ∞ (inPart ε L E) Ω.interior := by
  refine ContDiffOn.sum fun j hj => ?_
  have hj' : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  intro y hy
  refine ((Stages.smoothNear_contDiffAt (hE.bulk_smooth j hj') (subset_closure hy)).add ?_).contDiffWithinAt
  exact contDiffAt_twoScale (Stages.smoothNear_K hχ hE (by omega)) ε hy

private theorem smoothNear_dv (hE : IsExpansion col A χ f g ε L P E) (k : Fin d) :
    SmoothNear (Stages.closedSet Ω) fun z => derivCoord k (E.v L) z.1 :=
  ((hE.bulk_smooth L le_rfl).fderiv_apply (basis k)).comp_mapsTo
    (Stages.smoothNear_of_contDiff contDiff_fst) fun _ hz => hz.1

public theorem smoothNear_lastFlux (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hE : IsExpansion col A χ f g ε L P E) (i : Fin d) : SmoothNear (Stages.closedSet Ω) (lastFlux A L E i) :=
  Stages.smoothNear_act (A := fun z : Point d × Point d => A z.2) (Stages.smoothNear_coeff hA _)
    (fun k => Stages.smoothNear_add (smoothNear_dv hE k)
      ((Stages.smoothNear_K hχ hE (by omega)).fderiv_apply (basis k, 0))) i

private theorem differentiableAt_closed {F : TwoScale d m} (hF : SmoothNear (Stages.closedSet Ω) F) {y : Point d}
    (hy : y ∈ Ω.interior) (w : Point d) : DifferentiableAt ℝ F (y, w) :=
  (Stages.smoothNear_contDiffAt hF (z := (y, w)) ⟨subset_closure hy, mem_univ _⟩).differentiableAt (by simp)

/-- The flux of the interior part is the sum of the fluxes of the recursion. -/
public theorem flx_inner (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε L P E) (hε : ε ≠ 0) {y : Point d}
    (hy : y ∈ Ω.interior) (i : Fin d) :
    flx A ε (inPart ε L E) i y =
      ε • ((∑ j ∈ Finset.range L, E.F j i (y, ε⁻¹ • y)) + lastFlux A L E i (y, ε⁻¹ • y)) := by
  set z : Point d × Point d := (y, ε⁻¹ • y) with hz
  have dK : ∀ n ≤ L + 1, DifferentiableAt ℝ (E.K n) z := fun n hn =>
    differentiableAt_closed (Stages.smoothNear_K hχ hE hn) hy _
  have dv' : ∀ j ≤ L, DifferentiableAt ℝ (E.v j) y := fun j hj =>
    (Stages.smoothNear_contDiffAt (hE.bulk_smooth j hj) (subset_closure hy)).differentiableAt (by simp)
  have hr : ∀ j ∈ Finset.range (L + 1), j ≤ L := fun j hj => Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hgrad : ∀ k, ε • derivCoord k (inPart ε L E) y =
      (∑ j ∈ Finset.range L, (ε • derivCoord k (E.v j) y + ε • slowD k (E.K j) z + fastD k (E.K (j + 1)) z)) +
        ε • (derivCoord k (E.v L) y + slowD k (E.K L) z) := by
    intro k
    have h1 : ∀ j ∈ Finset.range (L + 1),
        DifferentiableAt ℝ (fun y => E.K j (y, ε⁻¹ • y)) y := fun j hj =>
      (contDiffAt_twoScale (Stages.smoothNear_K hχ hE (by have := hr j hj; omega)) ε hy).differentiableAt
        (by simp)
    have h2 : derivCoord k (inPart ε L E) y = ∑ j ∈ Finset.range (L + 1),
        (derivCoord k (E.v j) y + derivCoord k (fun y => E.K j (y, ε⁻¹ • y)) y) := by
      unfold derivCoord inPart
      rw [fderiv_fun_sum fun j hj => (dv' j (hr j hj)).fun_add (h1 j hj), _root_.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [fderiv_fun_add (dv' j (hr j hj)) (h1 j hj)]
      rfl
    have h3 : ∀ j ∈ Finset.range (L + 1), ε • (derivCoord k (E.v j) y +
        derivCoord k (fun y => E.K j (y, ε⁻¹ • y)) y) =
        (ε • derivCoord k (E.v j) y + ε • slowD k (E.K j) z) + fastD k (E.K j) z := by
      intro j hj
      rw [smul_add, eps_derivCoord hε (dK j (by have := hr j hj; omega)) k, add_assoc,
        add_comm (ε • slowD k (E.K j) z)]
      rfl
    have h4 : ∑ j ∈ Finset.range (L + 1), fastD k (E.K j) z =
        ∑ j ∈ Finset.range L, fastD k (E.K (j + 1)) z := by
      have h0 : fastD k (E.K 0) z = 0 := by
        rw [hE.cell_start]
        simp [fastD]
      rw [Finset.sum_range_succ', h0, add_zero]
    rw [h2, Finset.smul_sum, Finset.sum_congr rfl h3, Finset.sum_add_distrib, h4, Finset.sum_range_succ,
      Finset.sum_add_distrib (s := Finset.range L), smul_add]
    simp only [Finset.sum_add_distrib]
    abel
  have hF : ∀ j ∈ Finset.range L, ε • E.F j i z = act (A z.2)
      (fun k => ε • derivCoord k (E.v j) y + ε • slowD k (E.K j) z + fastD k (E.K (j + 1)) z) i := by
    intro j hj
    have hjL : j ≤ L := (Finset.mem_range.1 hj).le
    rw [hE.next_flux j hjL, hE.cell_flux j hjL, ← act_add, ← act_smul]
    congr 1
    funext k
    have hc : DifferentiableAt ℝ (E.c j) z := differentiableAt_closed (hE.cell_smooth j hjL).1 hy _
    have hfc : DifferentiableAt ℝ (firstCell χ (E.v j)) z :=
      differentiableAt_closed (Stages.smoothNear_firstCell hχ (hE.bulk_smooth j hjL)) hy _
    have hnext : fastD k (E.K (j + 1)) z = ε • (fastD k (E.c j) z + fastD k (firstCell χ (E.v j)) z) := by
      have e : E.K (j + 1) = fun w => ε • (E.c j w + firstCell χ (E.v j) w) := funext (hE.next_cell j hjL)
      unfold fastD
      rw [e, fderiv_fun_const_smul (hc.fun_add hfc), fderiv_fun_add hc hfc]
      rfl
    rw [hnext]
    change ε • (slowD k (E.K j) z + fastD k (E.c j) z + (derivCoord k (E.v j) y + fastD k (firstCell χ (E.v j)) z))
      = _
    simp only [smul_add]
    abel
  unfold flx
  simp only [hgrad]
  rw [act_add, act_sum, act_smul, smul_add, Finset.smul_sum, Finset.sum_congr rfl hF]
  rfl

end

/-- The interior part of the equation. -/
public theorem inner_identity {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {n : ℕ}
    {P : Patches d} {E : Fields d m P} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hE : IsExpansion col A χ f g ε (n + 2) P E) (hε : ε ≠ 0)
    (hflux : ∀ j ≤ n + 2, FluxIdentities Ω f ε j E) {y : Point d} (hy : y ∈ Ω.interior) :
    ε ^ 2 • f (y, ε⁻¹ • y) + dv ε (flx A ε (inPart ε (n + 2) E)) y = innerRes A ε n E (y, ε⁻¹ • y) := by
  set z : Point d × Point d := (y, ε⁻¹ • y) with hz
  set G : Fin d → TwoScale d m := fun i w => (∑ j ∈ Finset.range (n + 2), E.F j i w) + lastFlux A (n + 2) E i w
    with hG
  set S : ℕ → Value m := fun j => ∑ i, slowD i (E.F j i) z with hS
  have dF : ∀ j ∈ Finset.range (n + 2), ∀ i, DifferentiableAt ℝ (E.F j i) z := fun j hj i =>
    differentiableAt_closed (Stages.smoothNear_F hA hχ hE (Finset.mem_range.1 hj).le i) hy _
  have dH : ∀ i, DifferentiableAt ℝ (lastFlux A (n + 2) E i) z := fun i =>
    differentiableAt_closed (smoothNear_lastFlux hA hχ hE i) hy _
  have dG : ∀ i, DifferentiableAt ℝ (G i) z := fun i =>
    (DifferentiableAt.fun_sum fun j hj => dF j hj i).fun_add (dH i)
  have hfd : ∀ i v, fderiv ℝ (G i) z v =
      (∑ j ∈ Finset.range (n + 2), fderiv ℝ (E.F j i) z v) + fderiv ℝ (lastFlux A (n + 2) E i) z v := by
    intro i v
    rw [hG, fderiv_fun_add (DifferentiableAt.fun_sum fun j hj => dF j hj i) (dH i),
      fderiv_fun_sum fun j hj => dF j hj i]
    simp
  have h1 : ∀ i, ε • derivCoord i (flx A ε (inPart ε (n + 2) E) i) y =
      ε • (fastD i (G i) z + ε • slowD i (G i) z) := by
    intro i
    have e : flx A ε (inPart ε (n + 2) E) i =ᶠ[𝓝 y] fun y => (fun w => ε • G i w) (y, ε⁻¹ • y) := by
      filter_upwards [(Collar.isOpen_domain Ω).mem_nhds hy] with v hv
      exact flx_inner hχ hE hε hv i
    have h2 : derivCoord i (flx A ε (inPart ε (n + 2) E) i) y =
        derivCoord i (fun y => (fun w => ε • G i w) (y, ε⁻¹ • y)) y := by
      unfold derivCoord
      rw [e.fderiv_eq]
    rw [h2, eps_derivCoord (h := fun w => ε • G i w) hε ((dG i).fun_const_smul ε) i,
      fderiv_fun_const_smul (dG i)]
    simp only [_root_.smul_apply, fastD, slowD]
    rw [smul_comm ε ε, ← smul_add]
  have hfast : ∑ i, ∑ j ∈ Finset.range (n + 2), fastD i (E.F j i) z =
      -ε • ((∑ j ∈ Finset.range (n + 1), S j) + f z) := by
    have h2 : ∀ j ∈ Finset.range (n + 2), ∑ i, fastD i (E.F j i) z =
        -ε • (previous 0 S j + if j = 1 then f z else 0) := by
      intro j hj
      have h3 := (hflux j (Finset.mem_range.1 hj).le y (subset_closure hy)).2 (ε⁻¹ • y)
      rw [h3]
      have h4 : ∑ i, slowD i (previous 0 E.F j i) z = previous 0 S j := by
        unfold previous
        split_ifs
        · exact Finset.sum_eq_zero fun i _ => by
            change fderiv ℝ (0 : TwoScale d m) z (basis i, 0) = 0
            simp
        · rfl
      rw [h4]
    have h5 : ∑ j ∈ Finset.range (n + 2), previous 0 S j = ∑ j ∈ Finset.range (n + 1), S j := by
      rw [Finset.sum_range_succ']
      simp [previous]
    have h6 : ∑ j ∈ Finset.range (n + 2), (if j = 1 then f z else 0) = f z := by
      rw [Finset.sum_ite_eq' (Finset.range (n + 2)) 1 fun _ => f z, ite_eq_left]
      exact Finset.mem_range.2 (by omega)
    rw [Finset.sum_comm, Finset.sum_congr rfl h2, ← Finset.smul_sum, Finset.sum_add_distrib, h5, h6]
  have hslow : ∑ i, ∑ j ∈ Finset.range (n + 2), slowD i (E.F j i) z =
      (∑ j ∈ Finset.range (n + 1), S j) + S (n + 1) := by
    rw [Finset.sum_comm, Finset.sum_range_succ]
  have h7 : ∀ i, fastD i (G i) z =
      (∑ j ∈ Finset.range (n + 2), fastD i (E.F j i) z) + fastD i (lastFlux A (n + 2) E i) z :=
    fun i => hfd i _
  have h8 : ∀ i, slowD i (G i) z =
      (∑ j ∈ Finset.range (n + 2), slowD i (E.F j i) z) + slowD i (lastFlux A (n + 2) E i) z :=
    fun i => hfd i _
  unfold dv innerRes
  simp only [h1, h7, h8]
  rw [← Finset.smul_sum]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hfast, hslow]
  change _ = ε ^ 2 • S (n + 1) + _
  simp only [smul_add, neg_smul, smul_neg, smul_smul, sq]
  abel

/-- The bound for what remains in the interior. -/
public theorem inner_bound {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {q Θ M₀ : ℝ} {n r : ℕ}
    {P : Patches d} {E : Fields d m P} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hE : IsExpansion col A χ f g (q ^ 4) (n + 2) P E) (hq : 0 < q) (hq1 : q ≤ 1) (hΘ : 0 ≤ Θ)
    (hM₀ : 0 ≤ M₀) (hAk : CoefficientBound (r + 4) M₀ A)
    (hI : ∀ j ≤ n + 2, InteriorBounds Ω q j (r + 3) (Θ * q ^ j) E) {x : Point d} (hx : x ∈ Ω.interior) :
    JetBound ((q ^ 4) • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => (d + 2 * d * (2 ^ (r + 3) * d * m ^ 2 * M₀)) * Θ * q ^ (n + 3))
      (fun y => innerRes A (q ^ 4) n E (y, (q ^ 4)⁻¹ • y)) := by
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  set s : ℝ := q ^ 3 + δ with hs
  have hq3 : 0 < q ^ 3 := by positivity
  have hs0 : 0 < s := by linarith
  have hεs : ε ≤ s := by
    have : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
    linarith
  have hεq : ε / s ≤ q := by
    rw [div_le_iff₀ hs0]
    have : q ^ 4 = q * q ^ 3 := by ring
    rw [hε, this]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hxc : x ∈ closure Ω.interior := subset_closure hx
  have hlen : ∀ j, IsLength Ω q P j x s := fun _ => Or.inl rfl
  have hΘq : ∀ j, 0 ≤ Θ * q ^ j := fun j => mul_nonneg hΘ (pow_nonneg hq.le _)
  set Sx : Set (Point d × Point d) := {x} ×ˢ univ with hSx
  have hSc : Sx ⊆ Stages.closedSet Ω := prod_mono (singleton_subset_iff.2 hxc) subset_rfl
  have mono : ∀ {F : TwoScale d m}, SmoothNear (Stages.closedSet Ω) F → SmoothNear Sx F := fun h =>
    smoothNear_mono h hSc
  have eslow : ∀ i, slowScale d (Point d) s (basis i, 0) = s • ((basis i : Point d), (0 : Point d)) := by
    intro i
    change (s • (basis i : Point d), (0 : Point d)) = (s • basis i, s • 0)
    rw [smul_zero]
  have efast : ∀ i, slowScale d (Point d) s (0, basis i) = (1 : ℝ) • ((0 : Point d), (basis i : Point d)) := by
    intro i
    change (s • (0 : Point d), (basis i : Point d)) = (1 : ℝ) • ((0 : Point d), basis i)
    rw [smul_zero, one_smul]
  have nslow : ∀ i : Fin d, ‖((basis i : Point d), (0 : Point d))‖ = 1 := by
    intro i
    simp [Prod.norm_def, BoundaryLayers.basis]
  have nfast : ∀ i : Fin d, ‖((0 : Point d), (basis i : Point d))‖ = 1 := by
    intro i
    simp [Prod.norm_def, BoundaryLayers.basis]
  -- the last flux of the recursion
  have jF : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => Θ * q ^ (n + 1) / s / s) (fun y => slowD i (E.F (n + 1) i) (y, ε⁻¹ • y)) := by
    intro i
    have sF := Stages.smoothNear_F hA hχ hE (show n + 1 ≤ n + 2 by omega) i
    have h1 := ((hI (n + 1) (by omega)).flux x hxc s (hlen _) i).of_le (r' := r + 1) (by omega)
    have h2 := h1.fderiv_apply' (mono sF) (basis i, 0) (basis i, 0) hs0 (eslow i)
    refine comp_twoScale hε0 hεs (h2.mono fun _ _ => le_of_eq ?_) (mono (sF.fderiv_apply (basis i, 0)))
    rw [nslow]
    ring
  have J1 := (JetBound.finset_sum Finset.univ (fun i _ => jF i) fun i _ =>
    smoothNear_twoScale ((Stages.smoothNear_F hA hχ hE (show n + 1 ≤ n + 2 by omega) i).fderiv_apply (basis i, 0))
      ε (singleton_subset_iff.2 hxc))
  -- the part of the last flux
  set CH : ℝ := 2 ^ (r + 3) * d * m ^ 2 * M₀ with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set B : ℝ := CH * (Θ * q ^ (n + 2)) with hB
  have hB0 : 0 ≤ B := mul_nonneg hCH0 (hΘq _)
  have jH : ∀ i, JetBound (slowScale d (Point d) s) (r + 2) Sx (fun _ => B / s) (lastFlux A (n + 2) E i) := by
    intro i
    have sv : SmoothNear Sx fun z : Point d × Point d => E.v (n + 2) z.1 :=
      (hE.bulk_smooth (n + 2) le_rfl).comp_mapsTo (Stages.smoothNear_of_contDiff contDiff_fst)
        fun z hz => (mem_singleton_iff.1 hz.1) ▸ hxc
    have sK := Stages.smoothNear_K hχ hE (show n + 2 ≤ n + 2 + 1 by omega)
    have hv : ∀ k : Fin d, JetBound (slowScale d (Point d) s) (r + 2) Sx (fun _ => Θ * q ^ (n + 2) / s)
        (fun z => derivCoord k (E.v (n + 2)) z.1) := by
      intro k
      have h1 := (hI (n + 2) le_rfl).bulk x hxc s (hlen _)
      have h2 := h1.fderiv_apply' sv (basis k, 0) (basis k, 0) hs0 (eslow k)
      have e : EqOn (fun z => fderiv ℝ (fun z : Point d × Point d => E.v (n + 2) z.1) z (basis k, 0))
          (fun z => derivCoord k (E.v (n + 2)) z.1) ({x} ×ˢ univ) := by
        intro z hz
        have hz1 : z.1 ∈ closure Ω.interior := (mem_singleton_iff.1 hz.1) ▸ hxc
        have hd' := (Stages.smoothNear_contDiffAt (hE.bulk_smooth (n + 2) le_rfl) hz1).differentiableAt
          (n := ∞) (by simp)
        have h3 := (hd'.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (E := Point d) (F := Point d))).fderiv
        exact congrArg (fun T => T (basis k, (0 : Point d))) h3
      refine (h2.mono fun _ _ => le_of_eq (by rw [nslow]; ring)).congr_near fun z hz => ?_
      have hz1 : z.1 = x := hz.1
      have hz2 : z.1 ∈ Ω.interior := hz1 ▸ hx
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((Collar.isOpen_domain Ω).mem_nhds hz2)] with w hw
      have hd' := (Stages.smoothNear_contDiffAt (hE.bulk_smooth (n + 2) le_rfl)
        (subset_closure hw)).differentiableAt (n := ∞) (by simp)
      have h3 := (hd'.hasFDerivAt.comp w (hasFDerivAt_fst (𝕜 := ℝ) (E := Point d) (F := Point d))).fderiv
      exact (congrArg (fun T => T (basis k, (0 : Point d))) h3).symm
    have hK : ∀ k : Fin d, JetBound (slowScale d (Point d) s) (r + 2) Sx (fun _ => Θ * q ^ (n + 2) / s)
        (slowD k (E.K (n + 2))) := by
      intro k
      have h1 := (hI (n + 1) (by omega)).cell x hxc s (hlen _)
      have h2 := h1.fderiv_apply' (mono sK) (basis k, 0) (basis k, 0) hs0 (eslow k)
      refine h2.mono fun _ _ => ?_
      rw [nslow]
      have h3 : q ^ 4 / s ≤ q := hεq
      have h4 : Θ * q ^ (n + 1) * (q ^ 4 / s) ≤ Θ * q ^ (n + 2) := by
        refine (mul_le_mul_of_nonneg_left h3 (hΘq _)).trans (le_of_eq ?_)
        rw [pow_succ q (n + 1), mul_assoc]
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h4 hs0.le
    have sdv : ∀ k, SmoothNear Sx fun z : Point d × Point d => derivCoord k (E.v (n + 2)) z.1 := fun k =>
      ((hE.bulk_smooth (n + 2) le_rfl).fderiv_apply (basis k)).comp_mapsTo
        (Stages.smoothNear_of_contDiff contDiff_fst) fun z hz => (mem_singleton_iff.1 hz.1) ▸ hxc
    have sdK : ∀ k, SmoothNear Sx (slowD k (E.K (n + 2))) := fun k => mono (sK.fderiv_apply (basis k, 0))
    have h := JetBound.act (A := fun z : Point d × Point d => A z.2)
      (Gr := fun k z => derivCoord k (E.v (n + 2)) z.1 + slowD k (E.K (n + 2)) z)
      (L := slowScale d (Point d) s) (r := r + 2) (S := Sx) (Ba := fun _ => M₀)
      (Bg := fun _ => Θ * q ^ (n + 2) / s + Θ * q ^ (n + 2) / s)
      (fun i j a b => by
        refine coeff_jet hA hAk (by omega) (ContinuousLinearMap.snd ℝ (Point d) (Point d)) _ ?_ _ i j a b
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        exact norm_snd_le v)
      (fun k => (hv k).add (hK k) (sdv k) (sdK k))
      (fun i j a b => smoothNear_mono (Stages.smoothNear_coeff hA univ i j a b) (subset_univ _))
      (fun k => Stages.smoothNear_add (sdv k) (sdK k)) i
    refine h.mono fun _ _ => le_of_eq ?_
    rw [hB, hCH, pow_succ (2 : ℝ) (r + 2)]
    ring
  have jT : ∀ i, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => B / s + ε * (B / s / s))
      (fun y => fastD i (lastFlux A (n + 2) E i) (y, ε⁻¹ • y) +
        ε • slowD i (lastFlux A (n + 2) E i) (y, ε⁻¹ • y)) := by
    intro i
    have sH := smoothNear_lastFlux hA hχ hE i
    have h1 := (jH i).of_le (r' := r + 1) (by omega)
    have hf := h1.fderiv_apply' (mono sH) (0, basis i) (0, basis i) one_pos (efast i)
    have hs' := h1.fderiv_apply' (mono sH) (basis i, 0) (basis i, 0) hs0 (eslow i)
    have jf := comp_twoScale (h := fastD i (lastFlux A (n + 2) E i)) hε0 hεs
      (hf.mono (B' := fun _ => B / s) fun _ _ => le_of_eq (by rw [nfast]; ring)) (mono (sH.fderiv_apply (0, basis i)))
    have js := comp_twoScale (h := slowD i (lastFlux A (n + 2) E i)) hε0 hεs
      (hs'.mono (B' := fun _ => B / s / s) fun _ _ => le_of_eq (by rw [nslow]; ring))
      (mono (sH.fderiv_apply (basis i, 0)))
    have s1 := smoothNear_twoScale (sH.fderiv_apply (0, basis i)) ε (singleton_subset_iff.2 hxc)
    have s2 := smoothNear_twoScale (sH.fderiv_apply (basis i, 0)) ε (singleton_subset_iff.2 hxc)
    refine (jf.add (js.const_smul s2 ε) s1 (s2.clm_comp (ε • ContinuousLinearMap.id ℝ (Value m)))).mono
      fun _ _ => le_of_eq ?_
    rw [abs_of_pos hε0]
  have sT : ∀ i, SmoothNear {x} fun y => fastD i (lastFlux A (n + 2) E i) (y, ε⁻¹ • y) +
      ε • slowD i (lastFlux A (n + 2) E i) (y, ε⁻¹ • y) := by
    intro i
    have sH := smoothNear_lastFlux hA hχ hE i
    exact Stages.smoothNear_add
      (smoothNear_twoScale (sH.fderiv_apply (0, basis i)) ε (singleton_subset_iff.2 hxc))
      ((smoothNear_twoScale (sH.fderiv_apply (basis i, 0)) ε (singleton_subset_iff.2 hxc)).clm_comp
        (ε • ContinuousLinearMap.id ℝ (Value m)))
  have J2 := JetBound.finset_sum Finset.univ (fun i _ => jT i) fun i _ => sT i
  have s1 : SmoothNear {x} fun y => ∑ i, slowD i (E.F (n + 1) i) (y, ε⁻¹ • y) := SmoothNear.finset_sum _ fun i _ =>
    smoothNear_twoScale ((Stages.smoothNear_F hA hχ hE (show n + 1 ≤ n + 2 by omega) i).fderiv_apply (basis i, 0))
      ε (singleton_subset_iff.2 hxc)
  have s2 := SmoothNear.finset_sum Finset.univ fun i _ => sT i
  have J := (J1.const_smul s1 (ε ^ 2)).add (J2.const_smul s2 ε)
    (s1.clm_comp ((ε ^ 2) • ContinuousLinearMap.id ℝ (Value m)))
    (s2.clm_comp (ε • ContinuousLinearMap.id ℝ (Value m)))
  refine J.mono fun _ _ => ?_
  rw [abs_of_pos (pow_pos hε0 2), abs_of_pos hε0]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hes : 0 ≤ ε / s := div_nonneg hε0.le hs0.le
  have e1 : ε ^ 2 * (d * (Θ * q ^ (n + 1) / s / s)) ≤ d * Θ * q ^ (n + 3) := by
    have e : ε ^ 2 * (d * (Θ * q ^ (n + 1) / s / s)) = d * (Θ * q ^ (n + 1)) * (ε / s) ^ 2 := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hes hεq 2)
      (mul_nonneg (Nat.cast_nonneg d) (hΘq _))).trans (le_of_eq ?_)
    ring
  have e2 : ε * (d * (B / s + ε * (B / s / s))) ≤ 2 * d * CH * Θ * q ^ (n + 3) := by
    have e : ε * (d * (B / s + ε * (B / s / s))) = d * B * (ε / s + (ε / s) ^ 2) := by ring
    rw [e]
    have h1 : (ε / s) ^ 2 ≤ q := by
      refine (pow_le_pow_left₀ hes hεq 2).trans ?_
      rw [sq]
      exact mul_le_of_le_one_left hq.le hq1
    refine (mul_le_mul_of_nonneg_left (add_le_add hεq h1)
      (mul_nonneg (Nat.cast_nonneg d) hB0)).trans (le_of_eq ?_)
    rw [hB]
    ring
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  ring

end BoundaryLayers.Residual
