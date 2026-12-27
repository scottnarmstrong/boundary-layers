/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.Interior
public import BoundaryLayers.Proofs.Expansion.Residual.Pieces

/-! The equation for the expansion without its last interior cell function. Expansion paper, Lemma 8.2. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-- The layers of one piece. -/
@[expose] public def pieceSum (col : Collar Ω) (ε : ℝ) (L : ℕ) {P : Patches d} (E : Fields d m P)
    (α : Fin P.card) : Field d m :=
  fun y => col.ζ (Ω.dist y) • ∑ j ∈ Finset.Icc (P.birth α) L, E.Z α j (col.foot y, ε⁻¹ • y, Ω.dist y / ε)

/-- The terms of order `≤ L`, without the last cell function, are the interior part and the layers of all pieces. -/
private theorem decomposition {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {L : ℕ}
    {P : Patches d} {E : Fields d m P} (hE : IsExpansion col A χ f g ε L P E) (y : Point d) :
    approximation col ε L P E y - (1 - col.η (Ω.dist y / ε)) • E.K (L + 1) (y, ε⁻¹ • y) =
      inPart ε L E y + ∑ α, pieceSum col ε L E α y := by
  set t : ℝ := col.η (Ω.dist y / ε) with ht
  set a : ℕ → Value m := fun j => E.K j (y, ε⁻¹ • y) with ha
  have ha0 : a 0 = 0 := by
    change E.K 0 (y, ε⁻¹ • y) = 0
    rw [hE.cell_start]
    rfl
  have htel : ∀ n, ∑ j ∈ Finset.range (n + 1), (t • a j + (1 - t) • a (j + 1)) =
      (∑ j ∈ Finset.range (n + 1), a j) + (1 - t) • a (n + 1) := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ a (n + 1), sub_smul, sub_smul, one_smul, one_smul]
      abel
  have hswap : ∑ j ∈ Finset.range (L + 1), col.ζ (Ω.dist y) •
        ∑ α with P.birth α ≤ j, E.Z α j (col.foot y, ε⁻¹ • y, Ω.dist y / ε) =
      ∑ α, pieceSum col ε L E α y := by
    simp only [pieceSum, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_comm' fun j α => ?_
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_Icc]
    omega
  have hterm : ∀ j, term col ε P E j y = E.v j y + (t • a j + (1 - t) • a (j + 1)) +
      col.ζ (Ω.dist y) • ∑ α with P.birth α ≤ j, E.Z α j (col.foot y, ε⁻¹ • y, Ω.dist y / ε) := by
    intro j
    simp only [term, ← ht, ha, add_assoc]
  unfold approximation inPart
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib, htel, hswap,
    Finset.sum_add_distrib]
  change _ + _ + _ - (1 - t) • a (L + 1) = _ + ∑ j ∈ Finset.range (L + 1), a j + _
  abel

/-- **Expansion paper, Lemma 8.2.** -/
public theorem _root_.BoundaryLayers.Expansion.Residual.of_inputs (hR : Expansion.RecursionBounds.Stmt) :
    Expansion.Residual.Stmt := by
  have hC : Expansion.LayerChain.Stmt := Expansion.LayerChain.proof
  have hD : Expansion.DefectBound.Stmt := Expansion.DefectBound.proof
  intro d m Ω col ell hd hell L r σ hL
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  obtain ⟨k, hk⟩ := hR Ω col ell hd hell (n + 2) σ (r + 3) (n + 2 + 1)
  refine ⟨max k (r + 4), fun M₀ H Hs hM₀ => ?_⟩
  obtain ⟨C0, hC0, q0, hq0, hbounds⟩ := hk M₀ H Hs hM₀
  have hH1 : 1 ≤ max H 1 := le_max_right _ _
  obtain ⟨CD, hCD, hdef⟩ := hD (m := m) Ω col hd (max H 1) hH1 σ r
  obtain ⟨CD', hCD', hdef'⟩ := hD (m := m) Ω col hd (max H 1) hH1 σ (r + 2)
  obtain ⟨Kp, hKp0, hKp⟩ := piece_bound (m := m) col hC hd (n + 2) r CD CD' M₀ hCD.le hCD'.le hM₀
  have hr0 := col.radius_pos
  set Cin : ℝ := d + 2 * d * (2 ^ (r + 3) * d * m ^ 2 * M₀) with hCin
  have hCin0 : 0 ≤ Cin := by positivity
  set Cl : ℝ := ((n + 2 : ℕ) + 1) * max H 1 * Kp with hCl
  have hCl0 : 0 ≤ Cl := by
    have : (0 : ℝ) ≤ max H 1 := zero_le_one.trans hH1
    positivity
  have hCt : 0 < Cin + Cl + 1 := by positivity
  refine ⟨(Cin + Cl + 1) * C0, mul_pos hCt hC0, min q0 (min 1 (col.radius / 4)),
    lt_min hq0 (lt_min one_pos (by positivity)), ?_⟩
  intro A χ hAe hA hAk hχ q hq P hP f g N hf hg hfN hgN E hE w
  have hq0' : 0 < q := hq.1
  have hqq0 : q < q0 := hq.2.trans_le (min_le_left _ _)
  have hq1 : q ≤ 1 := (hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  set ε : ℝ := q ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hεr : ε ≤ col.radius / 4 := by
    have h1 : q ^ 4 ≤ q := by simpa using pow_le_pow_of_le_one hq0'.le hq1 (show 1 ≤ 4 by norm_num)
    exact h1.trans (hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  -- the recursion bounds, with the smaller number of derivatives
  have hPk : AdmissibleTo col q (n + 2) k H Hs σ P := by
    obtain ⟨Hs', h1, h2⟩ := hP
    exact ⟨Hs', fun i hi => h1 i (hi.trans (le_max_left _ _)), h2⟩
  have hB := hbounds A χ hAe hA (fun i hi => hAk i (hi.trans (le_max_left _ _))) hχ q ⟨hq0', hqq0⟩ P hPk f g N
    hf hg (fun i hi => hfN i (hi.trans (le_max_left _ _))) (fun i hi => hgN i (hi.trans (le_max_left _ _))) E hE
  have hAr : CoefficientBound (r + 4) M₀ A := fun i hi => hAk i (hi.trans (le_max_right _ _))
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hfN 0 (Nat.zero_le _) x (subset_closure hx) 0)
  set Θ : ℝ := C0 * N with hΘd
  have hΘ : 0 ≤ Θ := mul_nonneg hC0.le hN
  have hZs : ∀ j ≤ n + 2, ∀ α, P.birth α ≤ j → SmoothNear (layerSet col) (E.Z α j) := fun j hj α hα =>
    ((hB j hj).2.2 α hα).layer_field.1.1.smooth
  have hwdef : ∀ y, w y = inPart ε (n + 2) E y + ∑ α, pieceSum col ε (n + 2) E α y := decomposition hE
  refine ⟨?_, ?_, ?_⟩
  · -- smoothness up to the boundary
    have hV : ∀ j ∈ Finset.range (n + 2 + 1), ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧
        EqOn V (term col ε P E j) (closure Ω.interior) := fun j hj =>
      have hj' : j ≤ n + 2 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      smooth_term hd hχ hE hε0 hεr hj' (hZs j hj')
    choose! V hVs hVe using hV
    obtain ⟨Y, hYs, hYe⟩ := smooth_tail hd (Stages.smoothNear_K hχ hE (le_refl (n + 2 + 1))) hε0 hεr
    refine ⟨fun x => (∑ j ∈ Finset.range (n + 2 + 1), V j x) + (-1 : ℝ) • Y x, ?_, ?_⟩
    · exact Stages.smoothNear_add (SmoothNear.finset_sum _ hVs)
        (hYs.clm_comp ((-1 : ℝ) • ContinuousLinearMap.id ℝ (Value m)))
    · intro x hx
      have h1 : ∑ j ∈ Finset.range (n + 2 + 1), V j x = approximation col ε (n + 2) P E x :=
        Finset.sum_congr rfl fun j hj => hVe j hj hx
      change (∑ j ∈ Finset.range (n + 2 + 1), V j x) + (-1 : ℝ) • Y x =
        approximation col ε (n + 2) P E x - (1 - col.η (Ω.dist x / ε)) • E.K (n + 2 + 1) (x, ε⁻¹ • x)
      rw [h1, hYe hx, neg_one_smul, ← sub_eq_add_neg]
  · -- boundary values
    intro p hp
    have hd0 : Ω.dist p = 0 := infDist_zero_of_mem hp
    have h1 : col.η (0 / ε) = 1 := col.η_spec.1 _ (by simp)
    change approximation col ε (n + 2) P E p -
      (1 - col.η (Ω.dist p / ε)) • E.K (n + 2 + 1) (p, ε⁻¹ • p) = g (p, ε⁻¹ • p)
    rw [hd0, h1, sub_self, zero_smul, sub_zero]
    unfold approximation
    rw [Finset.sum_congr rfl fun j hj => term_boundary hE hPk (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hp]
    simp
  -- the equation
  intro i hi x hx
  set δ : ℝ := Ω.dist x with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have hxc : x ∈ closure Ω.interior := subset_closure hx
  have hkey : ∃ (O : Set (Point d)) (I : Finset (Fin P.card)), IsOpen O ∧ x ∈ O ∧ O ⊆ Ω.interior ∧
      (I.card : ℝ) ≤ ((n + 2 : ℕ) + 1) * max H 1 ∧
      EqOn w (fun y => inPart ε (n + 2) E y + ∑ α ∈ I, pieceSum col ε (n + 2) E α y) O ∧
      (∀ α ∈ I, ContDiffOn ℝ ∞ (pieceSum col ε (n + 2) E α) O) ∧
      ∀ α ∈ I, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => Kp * Θ * q ^ (n + 2 + 1))
        (dv ε (flx A ε (pieceSum col ε (n + 2) E α))) := by
    rcases lt_or_ge (col.radius / 2) δ with h | h
    · refine ⟨Ω.interior ∩ {y | col.radius / 2 < Ω.dist y}, ∅,
        (Collar.isOpen_domain Ω).inter (isOpen_lt continuous_const (continuous_dist Ω)), ⟨hx, h⟩,
        inter_subset_left, ?_, fun y hy => ?_, by simp, by simp⟩
      · simp only [Finset.card_empty, Nat.cast_zero]
        have : (0 : ℝ) ≤ max H 1 := zero_le_one.trans hH1
        positivity
      change w y = inPart ε (n + 2) E y + ∑ α ∈ (∅ : Finset (Fin P.card)), pieceSum col ε (n + 2) E α y
      rw [hwdef y, Finset.sum_empty]
      refine congrArg _ (Finset.sum_eq_zero fun α _ => ?_)
      have : col.ζ (Ω.dist y) = 0 := col.ζ_spec.2 _ (le_trans (le_of_lt hy.2) (le_abs_self _))
      simp only [pieceSum, this, zero_smul]
    have hxr : x ∈ col.region := (mem_region_iff hd x).2 (by rw [← hδ]; linarith)
    set I := near Ω P (n + 2) (col.foot x) with hI
    have hbirth : ∀ α, P.birth α ≤ n + 2 := by
      obtain ⟨Hs', -, h'⟩ := hPk
      exact h'.birth_le
    have hzero : ∀ᶠ y in 𝓝 x, ∀ α, α ∉ I → pieceSum col ε (n + 2) E α y = 0 := by
      rw [eventually_all]
      intro α
      by_cases hα : α ∈ I
      · exact Eventually.of_forall fun _ h => (h hα).elim
      have hns : col.foot x ∉ P.support Ω α := fun h' => hα (by
        simp only [hI, near, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hbirth α, h'⟩)
      have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.Icc (P.birth α) (n + 2), E.Z α j (phi col ε y) = 0 := by
        rw [eventually_all_finset]
        intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
        exact eventually_zero_of_not_mem (S := P.support Ω α) isClosed_closure hε0
          ((hB j hj2).2.2 α hj1).layer_field.1.1 hxr hx hns
      filter_upwards [h1, isOpen_region.mem_nhds hxr, (Collar.isOpen_domain Ω).mem_nhds hx]
        with y hy hyr hyi _
      have hdy := dist_eq_depth hyr (subset_closure hyi)
      unfold pieceSum
      rw [hdy]
      rw [Finset.sum_eq_zero (s := Finset.Icc (P.birth α) (n + 2))
        (f := fun j => E.Z α j (col.foot y, ε⁻¹ • y, col.depth y / ε)) hy, smul_zero]
    obtain ⟨O1, hO1, hO1o, hxO1⟩ := _root_.eventually_nhds_iff.1 hzero
    set Nx : Set (Point d) := Ω.interior ∩ {y | Ω.dist y < 5 * col.radius / 8} with hNx
    have hNo : IsOpen Nx := (Collar.isOpen_domain Ω).inter (isOpen_lt (continuous_dist Ω) continuous_const)
    have hxN : x ∈ Nx := ⟨hx, show Ω.dist x < 5 * col.radius / 8 by rw [← hδ]; linarith⟩
    have hNr : ∀ y ∈ Nx, y ∈ col.region := fun y hy => by
      refine (mem_region_iff hd y).2 (lt_trans hy.2 ?_)
      linarith
    have hNd : ∀ y ∈ Nx, Ω.dist y = col.depth y := fun y hy => dist_eq_depth (hNr y hy) (subset_closure hy.1)
    refine ⟨Nx ∩ O1, I, hNo.inter hO1o, ⟨hxN, hxO1⟩, fun y hy => hy.1.1, card_near hP le_rfl _ |>.trans ?_,
      fun y hy => ?_, fun α _ => ?_, fun α _ => ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · rw [hwdef y]
      refine congrArg _ (Finset.sum_subset (Finset.subset_univ I) fun α _ hα => ?_).symm
      exact hO1 y hy.2 α hα
    · refine ContDiffOn.mono ?_ inter_subset_left
      have s1 : ContDiffOn ℝ ∞ (fun y => col.ζ (col.depth y)) Nx :=
        (col.smooth_cutoffs.1.comp_contDiffOn contDiffOn_depth).mono hNr
      have s2 : ∀ j ∈ Finset.Icc (P.birth α) (n + 2),
          ContDiffOn ℝ ∞ (fun y => E.Z α j (phi col ε y)) Nx := by
        intro j hj y hy
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
        have hm : phi col ε y ∈ layerSet col := phi_mem hε0 (hNr y hy) (hNd y hy ▸ infDist_nonneg)
        exact ((Stages.smoothNear_contDiffAt (hZs j hj2 α hj1) hm).comp y
          ((contDiffOn_phi ε).contDiffAt (isOpen_region.mem_nhds (hNr y hy)))).contDiffWithinAt
      refine (s1.smul (ContDiffOn.sum s2)).congr fun y hy => ?_
      simp only [pieceSum, hNd y hy, phi]
      rfl
    · have hfz := frozenPiece hd hP ⟨hq0', hq1⟩ α
      exact hKp A χ f g q Θ (max H 1) σ P E α hq0' hq1 hεr hΘ hA hAr hE (hbirth α)
        (fun j hj hbj => (hB j hj).2.2 α hbj) hfz
        (fun F hF i => ⟨(hdef q _ _ _ hfz F hF i).1, (hdef q _ _ _ hfz F hF i).2.1⟩)
        (fun F hF i => ⟨(hdef' q _ _ _ hfz F hF i).1, (hdef' q _ _ _ hfz F hF i).2.1⟩) x hx h
  obtain ⟨O, I, hOo, hxO, hOi, hcard, hwO, hsm, hjet⟩ := hkey
  have sin : ContDiffOn ℝ ∞ (inPart ε (n + 2) E) O := (contDiffOn_inner hχ hE).mono hOi
  have sw : ContDiffOn ℝ ∞ w O := (sin.add (ContDiffOn.sum hsm)).congr hwO
  set R : Field d m := fun y => ε ^ 2 • (f (y, ε⁻¹ • y) - ellipticOp (oscillating A ε) w y) with hRdef
  have hR1 : ∀ y ∈ O, R y = innerRes A ε n E (y, ε⁻¹ • y) +
      ∑ α ∈ I, dv ε (flx A ε (pieceSum col ε (n + 2) E α)) y := by
    intro y hy
    rw [hRdef]
    change ε ^ 2 • (f (y, ε⁻¹ • y) - ellipticOp (oscillating A ε) w y) = _
    rw [residual_eq hA hε0.ne' hOo sw (fun y => f (y, ε⁻¹ • y)) hy,
      dv_flx_sum hA ε hOo I sin hsm hwO hy,
      ← inner_identity hA hχ hE hε0.ne' (fun j hj => (hB j hj).2.1) (hOi hy), add_assoc]
  have sdvO : ∀ α ∈ I, SmoothNear {x} (dv ε (flx A ε (pieceSum col ε (n + 2) E α))) := by
    intro α hα
    refine smoothNear_singleton hOo ?_ hxO
    exact ContDiffOn.sum fun i _ =>
      (contDiffOn_derivCoord hOo (contDiffOn_flx hA ε hOo (hsm α hα) i) i).const_smul ε
  have sIn : SmoothNear {x} fun y => innerRes A ε n E (y, ε⁻¹ • y) := by
    have hsm2 : SmoothNear (Stages.closedSet Ω) (innerRes A ε n E) := by
      have s1 : SmoothNear (Stages.closedSet Ω) fun z => ∑ i, slowD i (E.F (n + 1) i) z :=
        SmoothNear.finset_sum _ fun i _ => (Stages.smoothNear_F hA hχ hE (by omega) i).fderiv_apply (basis i, 0)
      have s2 : SmoothNear (Stages.closedSet Ω) fun z =>
          ∑ i, (fastD i (lastFlux A (n + 2) E i) z + ε • slowD i (lastFlux A (n + 2) E i) z) :=
        SmoothNear.finset_sum _ fun i _ => Stages.smoothNear_add
          ((smoothNear_lastFlux hA hχ hE i).fderiv_apply (0, basis i))
          (((smoothNear_lastFlux hA hχ hE i).fderiv_apply (basis i, 0)).clm_comp
            (ε • ContinuousLinearMap.id ℝ (Value m)))
      exact Stages.smoothNear_add (s1.clm_comp ((ε ^ 2) • ContinuousLinearMap.id ℝ (Value m)))
        (s2.clm_comp (ε • ContinuousLinearMap.id ℝ (Value m)))
    exact smoothNear_twoScale hsm2 ε (singleton_subset_iff.2 hxc)
  have J1 := inner_bound (r := r) hA hχ hE hq0' hq1 hΘ hM₀ hAr (fun j hj => (hB j hj).1) hx
  have J2 := JetBound.finset_sum I hjet sdvO
  have J := J1.add J2 sIn (SmoothNear.finset_sum I sdvO)
  have JR : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x}
      (fun _ => (Cin + Cl + 1) * C0 * N * q ^ (n + 2 + 1)) R := by
    refine (J.mono fun _ _ => ?_).congr_near fun z hz => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hQ : 0 ≤ Θ * q ^ (n + 3) := mul_nonneg hΘ (pow_nonneg hq0'.le _)
      have h1 : (I.card : ℝ) * (Kp * Θ * q ^ (n + 2 + 1)) ≤ Cl * (Θ * q ^ (n + 3)) := by
        refine (mul_le_mul_of_nonneg_right hcard ?_).trans (le_of_eq ?_)
        · exact mul_nonneg (mul_nonneg hKp0 hΘ) (pow_nonneg hq0'.le _)
        · rw [hCl]
          ring
      refine (add_le_add le_rfl h1).trans ?_
      have e : (Cin + Cl + 1) * C0 * N * q ^ (n + 2 + 1) =
          Cin * Θ * q ^ (n + 3) + Cl * (Θ * q ^ (n + 3)) + Θ * q ^ (n + 3) := by
        rw [hΘd]
        ring
      rw [e]
      exact le_add_of_nonneg_right hQ
    rw [mem_singleton_iff.1 hz]
    filter_upwards [hOo.mem_nhds hxO] with y hy
    exact hR1 y hy
  have h := (JetBound.smul_id_iff.1 JR) i hi x rfl
  rw [abs_of_pos hε0] at h
  exact h

end BoundaryLayers.Residual
