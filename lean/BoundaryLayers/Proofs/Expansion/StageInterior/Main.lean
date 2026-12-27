/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.StageInterior.Local

/-! Steps 2 to 6 of the proof of Proposition 7.1: the interior functions of one order, from the trace estimate, the
cell estimate, the bound for the homogenized problem and the local elliptic estimate. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

namespace StageInterior

variable {d m : ℕ}

private theorem slice_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : Point d × Point d → F}
    {x z : Point d} {s B : ℝ} {n i : ℕ} (hs : 0 < s) (hi : i ≤ n)
    (su : SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d))) h)
    (hb : JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => B) h) :
    ‖iteratedFDeriv ℝ i (fun x' => h (x', z)) x‖ ≤ B / s ^ i := by
  have h1 := JetBound.smul_id_iff.1 (hb.slowScale_fst su z) i hi x ⟨rfl, mem_univ _⟩
  rw [abs_of_pos hs] at h1
  rw [le_div_iff₀ (pow_pos hs i), mul_comm]
  exact h1

/-- The arithmetic of the source in the local estimate. -/
private theorem source_arith {q s s' γ K : ℝ} (hq : 0 < q) (hs : 0 < s) (hγ : 0 ≤ γ) (hγ2 : γ ≤ 1 / 2)
    (hqs : q ^ 3 ≤ s) (hss : s / 2 ≤ s') (hK : 0 ≤ K) (i : ℕ) :
    (γ * s) ^ (i + 2) * (K * q ^ 3 / s' ^ (3 + i)) ≤ 2 * K := by
  have h1 : K * q ^ 3 / s' ^ (3 + i) ≤ K * q ^ 3 / (s / 2) ^ (3 + i) := by
    gcongr
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have e : (γ * s) ^ (i + 2) * (K * q ^ 3 / (s / 2) ^ (3 + i)) =
      2 * K * (q ^ 3 / s) * (2 * γ) ^ (i + 2) := by
    rw [show 3 + i = (i + 2) + 1 by omega, pow_succ (s / 2), mul_pow, mul_pow, div_pow]
    field_simp
  rw [e]
  have h2 : q ^ 3 / s ≤ 1 := (div_le_one hs).2 hqs
  have h3 : (2 * γ) ^ (i + 2) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h4 : 2 * K * (q ^ 3 / s) ≤ 2 * K := mul_le_of_le_one_right (by positivity) h2
  exact (mul_le_of_le_one_right (by positivity) h3).trans h4

private theorem exists_dist_bound (Ω : SmoothDomain d) : ∃ D ≥ 0, ∀ x ∈ closure Ω.interior, Ω.dist x ≤ D := by
  obtain ⟨R, hR⟩ := Ω.bounded.closure.subset_closedBall 0
  refine ⟨2 * max R 0, by positivity, fun x hx => ?_⟩
  rcases Ω.boundary.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · change infDist x Ω.boundary ≤ _
    rw [h, infDist_empty]
    positivity
  · have h1 := mem_closedBall.1 (hR hx)
    have h2 := mem_closedBall.1 (hR (frontier_subset_closure hz))
    have h3 := dist_triangle_right x z 0
    have h4 := le_max_left R 0
    exact (infDist_le_dist_of_mem hz).trans (by linarith)

end StageInterior

open StageInterior

/-- Steps 2 to 6 of the proof of Proposition 7.1. -/
public theorem Expansion.StageInterior.of_inputs (hT : Expansion.StageTrace.Stmt)
    (hCe : Expansion.StageCells.Stmt) (hB : Expansion.BulkSup.Stmt) (hL : Expansion.DomainLocal.Stmt) :
    Expansion.StageInterior.Stmt := by
  intro d m Ω col ell hd hell L σ j r hj
  obtain ⟨kB, hBk⟩ := hB d hd
  obtain ⟨kD, hDk⟩ := hL (m := m) Ω (r + 2) hd
  have hcells : ∃ kc : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ) (C₀ : ℝ), 0 ≤ M₀ → 0 < C₀ → ∃ C > 0, ∃ q₀ > 0,
      ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound kc M₀ A →
        IsCorrector A χ →
      ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L kc H Hs σ P →
      ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω kc N f →
        BoundaryDataBound col kc N g →
      ∀ E, IsExpansion col A χ f g (q ^ 4) L P E → 1 ≤ j →
      InteriorBounds Ω q (j - 1) kc (C₀ * N * q ^ (j - 1)) E →
      ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P (j - 1) x s →
        PointBound (kB + kD + r + 2) s x (C * N * q ^ (j - 1) * (q ^ 4 / s ^ 2)) (E.c j) ∧
        ∀ i, PointBound (kB + kD + r + 2) s x (C * N * q ^ (j - 1) * (q ^ 4 / s ^ 2)) (E.Pc j i) := by
    by_cases hj1 : 1 ≤ j
    · obtain ⟨kc, h⟩ := hCe Ω col ell hd hell L σ j (kB + kD + r + 2) hj1 hj
      refine ⟨kc, fun M₀ H Hs C₀ hM₀ hC₀ => ?_⟩
      obtain ⟨C, hC, q₀, hq₀, h'⟩ := h M₀ H Hs C₀ hM₀ hC₀
      exact ⟨C, hC, q₀, hq₀, fun A χ hE hA hAb hχ q hq P hP f g N hf hg hfN hgN E hX _ hI =>
        h' A χ hE hA hAb hχ q hq P hP f g N hf hg hfN hgN E hX hI⟩
    · exact ⟨0, fun _ _ _ _ _ _ => ⟨1, one_pos, 1, one_pos,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h hj1⟩⟩
  obtain ⟨kc, hcells⟩ := hcells
  refine ⟨kc + kD + kB + r + d + 10, fun M₀ H Hs C₀ hM₀ hC₀ => ?_⟩
  obtain ⟨ellA, hellA, MA, hMA, heff⟩ := effective_const d m hell hM₀
  obtain ⟨Cχ, hCχ, hcor⟩ := corrector_jet d m (r + 1) hell hM₀
  obtain ⟨CT, hCT, qT, hqT, htr⟩ := hT Ω col hd L H σ j kD hj C₀ hC₀
  obtain ⟨Cc, hCc, qc, hqc, hcell⟩ := hcells M₀ H Hs C₀ hM₀ hC₀
  obtain ⟨CB, hCB, hbulk⟩ := hBk (m := m) Ω ellA MA hellA hMA
  obtain ⟨CL, hCL, hloc⟩ := hDk ellA MA hellA hMA
  obtain ⟨D, hD, hdist⟩ := exists_dist_bound Ω
  have hD1 : (0 : ℝ) < 1 + D := by linarith
  have hrad := col.radius_pos
  set γ : ℝ := min ((2 ^ (L + 5))⁻¹) (min (1 / (1 + D)) (col.radius / (4 * (1 + D)))) with hγdef
  have hγ : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγL : γ ≤ (2 ^ (L + 5))⁻¹ := min_le_left _ _
  have hγ32 : γ ≤ 1 / 32 := by
    refine hγL.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (L + 5) := pow_le_pow_right₀ one_le_two (by omega)
  have hγD : γ * (1 + D) ≤ 1 := by
    have h : γ ≤ 1 / (1 + D) := (min_le_right _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ hD1).1 h
  have hγr : γ * (1 + D) ≤ col.radius / 4 := by
    have h : γ ≤ col.radius / (4 * (1 + D)) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity)).1 h
    linarith
  set V : ℝ := Real.sqrt (volume (ball (0 : Point d) 1)).toReal with hVdef
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  set Cs : ℝ := CB * (CT + d * Cc + (1 + D) ^ (3 + kB)) with hCsdef
  have hCs : 0 ≤ Cs := by positivity
  set Cv : ℝ := γ⁻¹ ^ (r + 2) * (CL * (V * Cs + (2 * d * Cc + 1) + CT)) with hCvdef
  have hCv : 0 < Cv := by
    have : 0 < V * Cs + (2 * d * Cc + 1) + CT := by positivity
    positivity
  set CF : ℝ := Cc + 2 ^ r * d * m ^ 2 * M₀ * (Cv + d * m * 2 ^ (r + 1) * Cχ * Cv) with hCFdef
  have hCF : 0 ≤ CF := by positivity
  set CK : ℝ := Cc + d * m * 2 ^ r * Cχ * Cv with hCKdef
  have hCK : 0 ≤ CK := by positivity
  refine ⟨Cv + CF + CK, by positivity, min 1 (min qT qc), lt_min one_pos (lt_min hqT hqc), ?_⟩
  intro A χ hEl hA hAb hχ q hq P hP f g N hf hg hfN hgN E hX hPieces hInt
  have hq0 : 0 < q := hq.1
  have hq1 : q ≤ 1 := (hq.2.trans_le (min_le_left _ _)).le
  have hqqT : q ∈ Ioo 0 qT := ⟨hq0, hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hqqc : q ∈ Ioo 0 qc := ⟨hq0, hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hfN 0 (Nat.zero_le _) x (subset_closure hx) 0)
  obtain ⟨Hs', hHs', hadm⟩ := hP
  have hT1 : ∀ β, 1 ≤ P.scale β := fun β => (hadm.scale_mem β).1
  have hTq : ∀ β, P.scale β ≤ q⁻¹ := fun β => (hadm.scale_mem β).2
  set T : ℝ := N * q ^ j with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hcoefmono : ∀ n, n ≤ kc + kD + kB + r + d + 10 → CoefficientBound n M₀ A := fun n hn a ha =>
    hAb a (ha.trans hn)
  obtain ⟨hBel, hBb⟩ := heff A χ hEl hA (hcoefmono _ (by omega)) hχ
  have hvs : SmoothNear (closure Ω.interior) (E.v j) := hX.bulk_smooth j hj
  -- Step 3: the cell functions
  set Bc : ℝ := if j = 0 then 0 else Cc with hBcdef
  have hBc0 : 0 ≤ Bc := by
    rw [hBcdef]
    split
    · exact le_rfl
    · exact hCc.le
  have hBcle : Bc ≤ Cc := by
    rw [hBcdef]
    split
    · exact hCc.le
    · exact le_rfl
  have hcj : ∀ y ∈ closure Ω.interior, ∀ s, IsLength Ω q P (j - 1) y s →
      JetBound (slowScale d (Point d) s) (kB + kD + r + 2) ({y} ×ˢ univ) (fun _ => Bc * T * q ^ 3 / s ^ 2)
        (E.c j) ∧ ∀ i, JetBound (slowScale d (Point d) s) (kB + kD + r + 2) ({y} ×ˢ univ)
        (fun _ => Bc * T * q ^ 3 / s ^ 2) (E.Pc j i) := by
    intro y hy s hs
    by_cases hj0 : j = 0
    · have e : (fun _ : Point d × Point d => Bc * T * q ^ 3 / s ^ 2) = fun _ => (0 : ℝ) := by
        funext _
        rw [hBcdef, ite_eq_left hj0]
        simp
      rw [e, hj0]
      exact cell_zero_jet (by omega) hEl hA hχ hX _ _ hy
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
      have hI := hInt hj1
      have hI' : InteriorBounds Ω q (j - 1) kc (C₀ * N * q ^ (j - 1)) E :=
        ⟨fun x hx s h => (hI.bulk x hx s h).of_le (by omega),
          fun x hx s h i => (hI.flux x hx s h i).of_le (by omega),
          fun x hx s h => (hI.cell x hx s h).of_le (by omega)⟩
      have h := hcell A χ hEl hA (hcoefmono _ (by omega)) hχ q hqqc P
        ⟨Hs', fun i hi => hHs' i (by omega), hadm⟩ f g N hf hg (fun i hi => hfN i (by omega))
        (fun i hi => hgN i (by omega)) E hX hj1 hI' y hy s hs
      have e : (fun _ : Point d × Point d => Cc * N * q ^ (j - 1) * (q ^ 4 / s ^ 2)) =
          fun _ => Bc * T * q ^ 3 / s ^ 2 := by
        funext _
        have hp : q ^ (j - 1) * q ^ 4 = q ^ j * q ^ 3 := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [hBcdef, ite_eq_right hj0, hTdef]
        linear_combination (Cc * N / s ^ 2) * hp
      unfold PointBound at h
      rwa [e] at h
  have hcsm : ∀ y ∈ closure Ω.interior,
      SmoothNear (({y} : Set (Point d)) ×ˢ (univ : Set (Point d))) (E.c j) ∧
      ∀ i, SmoothNear (({y} : Set (Point d)) ×ˢ (univ : Set (Point d))) (E.Pc j i) := by
    intro y hy
    have hsub : ({y} : Set (Point d)) ×ˢ (univ : Set (Point d)) ⊆ Stages.closedSet Ω :=
      prod_mono (singleton_subset_iff.2 hy) Subset.rfl
    exact ⟨smoothNear_mono (hX.cell_smooth j hj).1 hsub,
      fun i => smoothNear_mono (Stages.smoothNear_Pc hA hχ hX hj i) hsub⟩
  have hPcd : ∀ y ∈ closure Ω.interior, ∀ s, 0 < s → IsLength Ω q P (j - 1) y s → ∀ i, i + 1 ≤ kB + kD + r + 2 →
      ∀ k z, ‖iteratedFDeriv ℝ (i + 1) (fun x => E.Pc j k (x, z)) y‖ ≤ Bc * T * q ^ 3 / s ^ (3 + i) := by
    intro y hy s hs0 hs i hi k z
    refine (slice_bound hs0 hi ((hcsm y hy).2 k) ((hcj y hy s hs).2 k)).trans_eq ?_
    rw [div_div, ← pow_add, show 2 + (i + 1) = 3 + i by omega]
  -- Step 2: the boundary values
  set G : Field d m := fun p => ∑ α with P.birth α ≤ j, E.b α j (col.foot p, (q ^ 4)⁻¹ • col.foot p) with hGdef
  have hpieces : ∀ α, P.birth α ≤ j → PieceBounds col q j kD 0 (C₀ * T) E α := by
    intro α hα
    have h := hPieces α hα
    rw [show C₀ * N * q ^ j = C₀ * T by rw [hTdef, mul_assoc]] at h
    have hle : kD ≤ kc + kD + kB + r + d + 10 := by omega
    exact ⟨h.layer_field, h.tail_field, h.free, h.tail.of_le hle,
      ⟨h.step.value.of_le hle, fun i => (h.step.gradient i).of_le hle, fun i => (h.step.flux i).of_le hle⟩⟩
  have htrace := htr q hqqT Hs' P hadm E T hpieces
  have hregion : Ω.boundary ⊆ col.region := self_subset_thickening col.radius_pos _
  have hsub2 : col.region ⊆ thickening (2 * col.radius) Ω.boundary := thickening_mono (by linarith) _
  have hGsm : SmoothNear col.region G := by
    refine SmoothNear.finset_sum _ fun α hα => ?_
    have hα' : P.birth α ≤ j := (Finset.mem_filter.1 hα).2
    have hfoot : ContDiffOn ℝ ∞ col.foot col.region := col.smooth.1.mono hsub2
    have hψ : SmoothNear col.region fun p => (col.foot p, (q ^ 4)⁻¹ • col.foot p) :=
      ⟨col.region, isOpen_thickening, Subset.rfl, hfoot.prodMk (hfoot.const_smul (q ^ 4)⁻¹)⟩
    exact (hpieces α hα').tail_field.smooth.comp_mapsTo hψ fun p hp =>
      ⟨hregion (col.foot_mem_boundary (hsub2 hp)), mem_univ _⟩
  have hvG : EqOn (E.v j) G Ω.boundary := by
    intro p hp
    rw [hX.bulk_trace j hj p hp, hGdef]
    simp only [col.foot_of_mem_boundary hp]
  -- Step 4: the bound for v_j
  have hsup : ∀ y ∈ closure Ω.interior, ‖E.v j y‖ ≤ Cs * T := by
    set τ : ℝ := if j = 0 then 1 else q ^ 3 with hτdef
    set Θ : ℝ := (CT + d * Cc + (1 + D) ^ (3 + kB)) * T with hΘdef
    have hτ : τ ∈ Ioc (0 : ℝ) 1 := by
      rw [hτdef]
      split
      · exact ⟨one_pos, le_rfl⟩
      · exact ⟨pow_pos hq0 3, pow_le_one₀ hq0.le hq1⟩
    have hΘ : 0 ≤ Θ := by positivity
    have hbd : ∀ p ∈ Ω.boundary, ‖E.v j p‖ ≤ Θ := by
      intro p hp
      have h := (htrace p (q ^ 3) (hregion hp) (Or.inl rfl)).norm_apply (mem_singleton p)
      rw [hvG hp]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hT0)
      have h1 : 0 ≤ (d : ℝ) * Cc := by positivity
      have h2 : 0 ≤ (1 + D) ^ (3 + kB) := by positivity
      linarith
    have hder : ∀ i ≤ kB, ∀ x ∈ Ω.interior, ‖iteratedFDeriv ℝ i (ellipticOp (fun _ => effective A χ) (E.v j)) x‖ ≤
        Θ * (τ / (τ + Ω.dist x) ^ (3 + i)) := by
      intro i hi x hx
      have hxc := subset_closure hx
      set s := q ^ 3 + Ω.dist x with hsdef
      have hδ : 0 ≤ Ω.dist x := Metric.infDist_nonneg
      have hs0 : 0 < s := by
        have := pow_pos hq0 3
        linarith
      have hfb : j = 0 → ∀ z, ‖iteratedFDeriv ℝ i (fun x => f (x, z)) x‖ ≤ N := by
        intro _ z
        have e : slowScale d (Point d) 1 = ContinuousLinearMap.id ℝ (Point d × Point d) := by
          ext w <;> simp [slowScale]
        have hfj : JetBound (slowScale d (Point d) 1) kB ({x} ×ˢ univ) (fun _ => N) f := by
          rw [e, JetBound.id_iff]
          rintro a ha ⟨x', y⟩ ⟨hx', -⟩
          have hx'' : x' = x := hx'
          rw [hx'']
          exact hfN a (by omega) x hxc y
        have h := slice_bound (z := z) one_pos hi (Stages.smoothNear_of_contDiff hf.1) hfj
        simpa using h
      have h := source_bound (N := N) hA hχ hX hf hj hx i
        (hPcd x hxc s hs0 (Or.inl rfl) i (by omega)) hfb
      refine h.trans ?_
      by_cases hj0 : j = 0
      · have hTN : T = N := by rw [hTdef, hj0, pow_zero, mul_one]
        rw [ite_eq_left hj0, hτdef, ite_eq_left hj0, hBcdef, ite_eq_left hj0]
        simp only [zero_mul, zero_div, mul_zero, zero_add]
        have h1 : (1 + Ω.dist x) ^ (3 + i) ≤ (1 + D) ^ (3 + kB) := by
          have h0 : 1 + Ω.dist x ≤ 1 + D := by linarith [hdist x hxc]
          refine (pow_le_pow_left₀ (by linarith) h0 _).trans ?_
          exact pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : (1 + D) ^ (3 + kB) * N ≤ Θ := by
          rw [hΘdef, hTN]
          refine mul_le_mul_of_nonneg_right ?_ hN
          have : 0 ≤ (d : ℝ) * Cc := by positivity
          linarith [hCT]
        rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
        exact (mul_le_mul_of_nonneg_right h1 hN).trans h2
      · rw [ite_eq_right hj0, hτdef, ite_eq_right hj0, ← hsdef, add_zero]
        have h1 : (d : ℝ) * (Bc * T) ≤ Θ := by
          rw [hΘdef, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hT0
          have h2 : (d : ℝ) * Bc ≤ d * Cc := mul_le_mul_of_nonneg_left hBcle (Nat.cast_nonneg d)
          have h3 : 0 ≤ (1 + D) ^ (3 + kB) := by positivity
          linarith
        have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ q ^ 3 / s ^ (3 + i) by positivity)
        refine le_trans (le_of_eq ?_) h4
        ring
    intro y hy
    have h := hbulk (effective A χ) hBel hBb τ Θ (ellipticOp (fun _ => effective A χ) (E.v j)) (E.v j) hτ hΘ
      (source_smooth _ hvs) hvs (fun _ _ => rfl) hbd hder y hy
    refine h.trans_eq ?_
    rw [hCsdef, hΘdef, mul_assoc]
  -- Step 5: the derivatives of v_j
  have hvder : ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P j x s →
      JetBound (s • ContinuousLinearMap.id ℝ (Point d)) (r + 2) {x} (fun _ => Cv * T) (E.v j) := by
    intro x hx s hs
    have hqs : q ^ 3 ≤ s := length_lower hq0 hT1 hs
    have hs0 : 0 < s := (pow_pos hq0 3).trans_le hqs
    have hsD : s ≤ 1 + D := length_upper hq0 hq1 hTq hD (hdist x hx) hs
    set ρ := γ * s with hρdef
    have hρ : 0 < ρ := mul_pos hγ hs0
    have hρD : ρ ≤ γ * (1 + D) := mul_le_mul_of_nonneg_left hsD hγ.le
    have hρ1 : ρ ≤ 1 := hρD.trans hγD
    have hρr : ρ ≤ col.radius / 4 := hρD.trans hγr
    have hnear : (Ω.boundary ∩ ball x ρ).Nonempty → ∀ y ∈ ball x ρ, y ∈ col.region := by
      rintro ⟨z, hz, hzx⟩ y hy
      refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
      have h1 := dist_triangle_right y z x
      have h2 := mem_ball.1 hy
      have h3 := mem_ball.1 hzx
      linarith
    have hF : ∀ i ≤ kD, ∀ y ∈ Ω.interior ∩ ball x ρ,
        ρ ^ (i + 2) * ‖iteratedFDeriv ℝ i (ellipticOp (fun _ => effective A χ) (E.v j)) y‖ ≤
          (2 * d * Cc + 1) * T := by
      intro i hi y hy
      have hyc := subset_closure hy.1
      have hfb : j = 0 → ∀ z, ‖iteratedFDeriv ℝ i (fun x => f (x, z)) y‖ ≤ N := by
        intro _ z
        have e : slowScale d (Point d) 1 = ContinuousLinearMap.id ℝ (Point d × Point d) := by
          ext w <;> simp [slowScale]
        have hfj : JetBound (slowScale d (Point d) 1) kD ({y} ×ˢ univ) (fun _ => N) f := by
          rw [e, JetBound.id_iff]
          rintro a ha ⟨x', w⟩ ⟨hx', -⟩
          have hx'' : x' = y := hx'
          rw [hx'']
          exact hfN a (by omega) y hyc w
        have h := slice_bound (z := z) one_pos hi (Stages.smoothNear_of_contDiff hf.1) hfj
        simpa using h
      by_cases hj0 : j = 0
      · have hTN : T = N := by rw [hTdef, hj0, pow_zero, mul_one]
        have hδ : 0 ≤ Ω.dist y := Metric.infDist_nonneg
        have hs' : 0 < q ^ 3 + Ω.dist y := by
          have := pow_pos hq0 3
          linarith
        have h := source_bound (N := N) hA hχ hX hf hj hy.1 i
          (hPcd y hyc _ hs' (Or.inl rfl) i (by omega)) hfb
        rw [ite_eq_left hj0, hBcdef, ite_eq_left hj0] at h
        simp only [zero_mul, zero_div, mul_zero, zero_add] at h
        have h1 : ρ ^ (i + 2) ≤ 1 := pow_le_one₀ hρ.le hρ1
        refine (mul_le_mul h1 h (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul, ← hTN]
        refine le_mul_of_one_le_left hT0 ?_
        have : 0 ≤ 2 * (d : ℝ) * Cc := by positivity
        linarith
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
        have hγj : γ ≤ (2 ^ (j + 2))⁻¹ :=
          hγL.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
        obtain ⟨s', hss, hs'⟩ := length_nbhd hq0 hTq hj1 hγj hs hs0.le (mem_ball.1 hy.2)
        have hs'0 : 0 < s' := lt_of_lt_of_le (by positivity) hss
        have h := source_bound (N := N) hA hχ hX hf hj hy.1 i (hPcd y hyc s' hs'0 hs' i (by omega)) hfb
        rw [ite_eq_right hj0, add_zero] at h
        have h1 : (d : ℝ) * (Bc * T * q ^ 3 / s' ^ (3 + i)) ≤ (d * Cc * T) * q ^ 3 / s' ^ (3 + i) := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBcle (Nat.cast_nonneg d)) hT0) (pow_nonneg hq0.le 3)
        refine (mul_le_mul_of_nonneg_left (h.trans h1) (pow_nonneg hρ.le _)).trans ?_
        refine (source_arith hq0 hs0 hγ.le (by linarith) hqs hss (by positivity) i).trans ?_
        have e : (2 * d * Cc + 1) * T = 2 * (d * Cc * T) + T := by ring
        rw [e]
        exact le_add_of_nonneg_right hT0
    have hGb : (Ω.boundary ∩ ball x ρ).Nonempty → ∀ i ≤ kD, ∀ y ∈ closure Ω.interior ∩ ball x ρ,
        ρ ^ i * ‖iteratedFDeriv ℝ i G y‖ ≤ CT * T := by
      intro hne i hi y hy
      have hyr := hnear hne y hy.2
      obtain ⟨z, hz, hzx⟩ := hne
      have hzx' := mem_ball.1 hzx
      have hyx := mem_ball.1 hy.2
      have hxz : Ω.dist x ≤ Dist.dist x z := infDist_le_dist_of_mem hz
      rw [_root_.dist_comm] at hxz
      have key : ∀ s'', 0 < s'' → ρ ≤ s'' →
          JetBound (s'' • ContinuousLinearMap.id ℝ (Point d)) kD {y} (fun _ => CT * T) G →
          ρ ^ i * ‖iteratedFDeriv ℝ i G y‖ ≤ CT * T := by
        intro s'' hs'' hle h
        have h1 := JetBound.smul_id_iff.1 h i hi y (mem_singleton y)
        rw [abs_of_pos hs''] at h1
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hle i) (norm_nonneg _)).trans h1
      have hρ32 : ρ ≤ 1 / 32 * s := mul_le_mul_of_nonneg_right hγ32 hs0.le
      rcases hs with hs | ⟨β, hβ, hsβ, p', hp', hxp⟩
      · refine key (q ^ 3) (pow_pos hq0 3) ?_ (htrace y (q ^ 3) hyr (Or.inl rfl))
        linarith
      · have hsq : s ≤ q ^ 2 := hsβ ▸ scale_le_sq hq0 (hTq β)
        refine key s hs0 (by linarith) (htrace y s hyr (Or.inr ⟨β, hβ, hsβ, p', hp', ?_⟩))
        have h1 : Dist.dist (col.foot y) y = Ω.dist y := by
          rw [_root_.dist_comm]
          exact col.dist_foot (hsub2 hyr)
        have h2 : Ω.dist y ≤ Dist.dist y z := infDist_le_dist_of_mem hz
        have h3 := dist_triangle_right y z x
        have h4 := dist_triangle4 (col.foot y) y x p'
        have h5 : ((2 : ℝ) ^ (j + 2))⁻¹ ≤ 1 / 4 := by
          rw [one_div]
          refine inv_anti₀ (by norm_num) ?_
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (j + 2) := pow_le_pow_right₀ one_le_two (by omega)
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg q)
        have h7 := sq_nonneg q
        linarith
    have hstep := local_step (m := m) (r := r + 2) (k := kD) (ell := ellA) (M := MA) (C := CL) hloc hCL.le hBel hBb
      hx hρ hρ1 hvs (G := G) (fun hne => smoothNear_mono hGsm fun y hy => hnear hne y hy.2) hvG
      (mul_nonneg hCs hT0) (show 0 ≤ (2 * d * Cc + 1) * T by positivity) (mul_nonneg hCT.le hT0) hsup hF hGb
    rw [JetBound.smul_id_iff]
    intro i hi y hy
    rw [mem_singleton_iff.1 hy, abs_of_pos hs0]
    have h1 := hstep i hi
    have hsρ : s = γ⁻¹ * ρ := by
      rw [hρdef, inv_mul_cancel_left₀ hγ.ne']
    have hγ1 : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).2 (by linarith)
    calc s ^ i * ‖iteratedFDeriv ℝ i (E.v j) x‖ = γ⁻¹ ^ i * (ρ ^ i * ‖iteratedFDeriv ℝ i (E.v j) x‖) := by
          rw [← mul_assoc, ← mul_pow, ← hsρ]
      _ ≤ γ⁻¹ ^ (r + 2) * (CL * (V * (Cs * T) + (2 * d * Cc + 1) * T + CT * T)) :=
          mul_le_mul (pow_le_pow_right₀ hγ1 hi) h1 (by positivity) (by positivity)
      _ = Cv * T := by
          rw [hCvdef]
          ring
  -- Step 6 and the conclusion
  have hCeq : (Cv + CF + CK) * N * q ^ j = (Cv + CF + CK) * T := by rw [hTdef, mul_assoc]
  have hvx : ∀ x ∈ closure Ω.interior, SmoothNear ({x} : Set (Point d)) (E.v j) := fun x hx =>
    smoothNear_mono hvs (singleton_subset_iff.2 hx)
  have hprod : ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P j x s → 0 < s ∧
      (∀ i, JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => CF * T / s) (E.F j i)) ∧
      JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => CK * T * (q ^ 4 / s)) (E.K (j + 1)) := by
    intro x hx s hs
    have hqs : q ^ 3 ≤ s := length_lower hq0 hT1 hs
    have hs0 : 0 < s := (pow_pos hq0 3).trans_le hqs
    obtain ⟨hcb, hPb⟩ := hcj x hx s (length_pred hs)
    obtain ⟨hFp, hKp⟩ := product_step (χ := χ) (fun k β => (hχ k β).1) hA (hvx x hx) (hcsm x hx).1 (hcsm x hx).2
      (M := Cv * T) (Cχ := Cχ) (Ma := M₀) (Bc := Bc * T * q ^ 3 / s ^ 2) hs0 (r := r) (hvder x hx s hs)
      (hcor A χ hEl hA (hcoefmono _ (by omega)) hχ) (coeff_jet hA (hcoefmono r (by omega)))
      (hcb.of_le (by omega)) (fun i => (hPb i).of_le (by omega)) (q ^ 4)
    have hbc : Bc * T * q ^ 3 / s ^ 2 ≤ Cc * T / s := by
      have e : Bc * T * q ^ 3 / s ^ 2 = Bc * T / s * (q ^ 3 / s) := by ring
      rw [e]
      refine (mul_le_of_le_one_right (by positivity) ((div_le_one hs0).2 hqs)).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBcle hT0) hs0.le
    refine ⟨hs0, fun i => ?_, ?_⟩
    · have e : E.F j i = fun z => E.Pc j i z +
          act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i :=
        funext fun z => hX.next_flux j hj z i
      rw [e]
      refine (hFp i).mono fun _ _ => ?_
      refine (add_le_add hbc le_rfl).trans_eq ?_
      rw [hCFdef]
      ring
    · have e : E.K (j + 1) = fun z => q ^ 4 • (E.c j z + firstCell χ (E.v j) z) :=
        funext fun z => hX.next_cell j hj z
      rw [e]
      refine hKp.mono fun _ _ => ?_
      rw [abs_of_pos (pow_pos hq0 4)]
      refine (mul_le_mul_of_nonneg_left (add_le_add hbc le_rfl) (pow_nonneg hq0.le 4)).trans_eq ?_
      rw [hCKdef]
      ring
  refine ⟨fun x hx s hs => ?_, fun x hx s hs i => ?_, fun x hx s hs => ?_⟩
  · refine (jet_fst (hvx x hx) ((hvder x hx s hs).of_le (by omega))).mono fun _ _ => ?_
    rw [hCeq]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  · obtain ⟨hs0, hFx, -⟩ := hprod x hx s hs
    refine (hFx i).mono fun _ _ => ?_
    rw [hCeq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT0) hs0.le
  · obtain ⟨hs0, -, hKx⟩ := hprod x hx s hs
    refine hKx.mono fun _ _ => ?_
    rw [hCeq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT0)
      (div_nonneg (pow_nonneg hq0.le 4) hs0.le)

end BoundaryLayers
