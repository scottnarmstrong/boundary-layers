/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.Main.Basic
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.Support.Restriction
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts

/-! The expansion to all orders, up to the boundary. Expansion paper, Section 8.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

open ExpMain

public theorem Expansion.Bounds.of_inputs (hS : Expansion.Solvable.Stmt)
    (hT : Expansion.TermBounds.Stmt) (hR : Expansion.Residual.Stmt)
    (hL : Expansion.DomainLocal.Stmt) (hEn : Expansion.DomainEnergy.Stmt) :
    Expansion.Bounds.Stmt := by
  intro d m Ω col ell hd J a σ
  by_cases hell : 0 < ell
  swap
  · exact ⟨0, fun M H Hs => ⟨1, 1, one_pos, one_pos, fun A χ hA => absurd hA.1 hell⟩⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = J + 2 * d + 16 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = max a 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a' := ha' ▸ le_max_right _ _
  have haa : a ≤ a' := ha' ▸ le_max_left _ _
  obtain ⟨kT, hkT⟩ := hT (m := m) Ω col ell hd hell L a' σ
  obtain ⟨kL, hkL⟩ := hL (m := m) Ω a' hd
  obtain ⟨kR, hkR⟩ := hR (m := m) Ω col ell hd hell L kL σ (by omega)
  refine ⟨max kT (max kR kL), fun M H Hs => ?_⟩
  have hkkT : kT ≤ max kT (max kR kL) := le_max_left _ _
  have hkkR : kR ≤ max kT (max kR kL) := (le_max_left _ _).trans (le_max_right _ _)
  have hkkL : kL ≤ max kT (max kR kL) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k, hk⟩ : ∃ k, k = max kT (max kR kL) := ⟨_, rfl⟩
  rw [← hk] at hkkT hkkR hkkL ⊢
  obtain ⟨H', Hs', hext⟩ := extension_to Ω col hd J L (by omega) H Hs σ
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max M 0 := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := hM₀ ▸ le_max_right _ _
  have hMM₀ : M ≤ M₀ := hM₀ ▸ le_max_left _ _
  obtain ⟨CT, hCT, qT, hqT, hT'⟩ := hkT M₀ H' Hs' hM₀0
  obtain ⟨CR, hCR, qR, hqR, hR'⟩ := hkR M₀ H' Hs' hM₀0
  obtain ⟨CL, hCL, hL'⟩ := hkL ell M₀ hell hM₀0
  obtain ⟨CE, hCE, hEn'⟩ := hEn Ω hd
  -- size of the domain
  have hbne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ω.interior, Ω.dist x ≤ D := by
    obtain ⟨p, hp⟩ := hbne
    obtain ⟨R, hR0⟩ := Ω.bounded.subset_closedBall p
    refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
    exact (infDist_le_dist_of_mem hp).trans ((hR0 hx).trans (le_max_left _ _))
  have hfin : volume Ω.interior ≠ ⊤ := Ω.bounded.measure_lt_top.ne
  obtain ⟨Vh, hVh⟩ : ∃ Vh : ℝ,
      Vh = ((volume.restrict Ω.interior) univ ^ (2 : ENNReal).toReal⁻¹).toReal := ⟨_, rfl⟩
  have hVh0 : 0 ≤ Vh := hVh ▸ ENNReal.toReal_nonneg
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = CL * CR * (CE * ell⁻¹ * Vh + 1) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (1 + D) * C₁ + ((L : ℝ) + 1) * CT := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₂ + CT + 1, min (qT ^ 4) (min (qR ^ 4) 1), by positivity,
    lt_min (by positivity) (lt_min (by positivity) one_pos), ?_⟩
  intro A χ hA hAs hAk hχ f g N hf hg hfN hgN ε hε P hP E hE u hu
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hfN 0 (Nat.zero_le _) x (subset_closure hx) 0)
  have hεpos : 0 < ε := hε.1
  have hεT : ε < qT ^ 4 := hε.2.trans_le (min_le_left _ _)
  have hεR : ε < qR ^ 4 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ε ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hqdef] at hP
  have hq0 : 0 < q := hqdef ▸ Real.rpow_pos_of_pos hεpos _
  have hq4 : q ^ 4 = ε := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hεpos.le]
    norm_num
  subst hq4
  have hq1 : q ≤ 1 := ((pow_lt_one_iff_of_nonneg hq0.le (by norm_num)).1 hε1).le
  have hqT' : q ∈ Ioo 0 qT := ⟨hq0, (pow_lt_pow_iff_left₀ hq0.le hqT.le (by norm_num)).1 hεT⟩
  have hqR' : q ∈ Ioo 0 qR := ⟨hq0, (pow_lt_pow_iff_left₀ hq0.le hqR.le (by norm_num)).1 hεR⟩
  have hs0 : (0 : ℝ) < q ^ 4 := hεpos
  have hs1 : q ^ 4 ≤ (1 : ℝ) := hε1.le
  have hroot : (q ^ 4 : ℝ) ^ (1 / 4 : ℝ) = q := hqdef.symm
  have hAk' : CoefficientBound k M₀ A := coefficientBound_mono le_rfl hMM₀ hAk
  -- extension of the family, solution of the recursion, restriction
  obtain ⟨P', hP'adm, hext'⟩ := hext k q ⟨hq0, hq1⟩ P hP
  obtain ⟨Hsa, -, hP'a⟩ := id hP'adm
  obtain ⟨E', hE', -⟩ := hS Ω col ell A χ hd hA hAs hχ L H' Hsa σ (q ^ 4) ⟨hs0, hε1⟩ P'
    (by rw [hroot]; exact hP'a) f g hf hg
  obtain ⟨E'', hE'', hterm''⟩ := Expansion.Restriction.proof Ω col A χ f g (q ^ 4) J L P P'
    (by omega) hext' E' hE'
  have hterm : ∀ j ≤ J, EqOn (term col (q ^ 4) P E j) (term col (q ^ 4) P' E' j)
      (closure Ω.interior) := by
    obtain ⟨Hsb, -, hPb⟩ := id hP
    obtain ⟨E₀, -, -, huni⟩ := hS Ω col ell A χ hd hA hAs hχ J H Hsb σ (q ^ 4) ⟨hs0, hε1⟩ P
      (by rw [hroot]; exact hPb) f g hf hg
    intro j hj x hx
    rw [← hterm'' j hj, (huni E hE j hj).1 hx, (huni E'' hE'' j hj).1 hx]
  have TB := hT' A χ hA hAs (coefficientBound_mono hkkT le_rfl hAk') hχ q hqT' P'
    (admissibleTo_mono hkkT hP'adm) f g N hf hg (dataBound_mono hkkT hfN)
    (boundaryDataBound_mono hkkT hgN) E' hE'
  have hVex : ∀ j, ∃ V : Field d m, j ≤ L → SmoothNear (closure Ω.interior) V ∧
      EqOn V (term col (q ^ 4) P' E' j) (closure Ω.interior) := by
    intro j
    by_cases hj : j ≤ L
    · obtain ⟨V, hV⟩ := (TB j hj).1
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose V hV using hVex
  obtain ⟨⟨w', hw's, hw'eq⟩, hwtr, hres⟩ := hR' A χ hA hAs (coefficientBound_mono hkkR le_rfl hAk')
    hχ q hqR' P' (admissibleTo_mono hkkR hP'adm) f g N hf hg (dataBound_mono hkkR hfN)
    (boundaryDataBound_mono hkkR hgN) E' hE'
  -- a common neighbourhood of the closure
  have hint : IsOpen Ω.interior := Collar.isOpen_domain Ω
  obtain ⟨U, hUo, hUsub, huU, hw'U, hVU⟩ : ∃ U : Set (Point d), IsOpen U ∧ closure Ω.interior ⊆ U ∧
      ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ w' U ∧ ∀ j ≤ L, ContDiffOn ℝ ∞ (V j) U := by
    obtain ⟨U₁, h1o, h1s, h1⟩ := hu.smooth
    obtain ⟨U₂, h2o, h2s, h2⟩ := hw's
    have h3 : ∀ j, ∃ W : Set (Point d), IsOpen W ∧ closure Ω.interior ⊆ W ∧
        (j ≤ L → ContDiffOn ℝ ∞ (V j) W) := by
      intro j
      by_cases hj : j ≤ L
      · obtain ⟨W, hWo, hWs, hW⟩ := (hV j hj).1
        exact ⟨W, hWo, hWs, fun _ => hW⟩
      · exact ⟨univ, isOpen_univ, subset_univ _, fun h => absurd h hj⟩
    choose W hWo hWs hW using h3
    refine ⟨U₁ ∩ U₂ ∩ ⋂ j ∈ Finset.range (L + 1), W j,
      (h1o.inter h2o).inter (isOpen_biInter_finset fun j _ => hWo j),
      subset_inter (subset_inter h1s h2s) (subset_iInter₂ fun j _ => hWs j),
      h1.mono fun x hx => hx.1.1, h2.mono fun x hx => hx.1.2, fun j hj => ?_⟩
    refine (hW j hj).mono fun x hx => ?_
    exact mem_iInter₂.1 hx.2 j (Finset.mem_range.2 (by omega))
  have hmemU : ∀ x ∈ closure Ω.interior, U ∈ 𝓝 x := fun x hx => hUo.mem_nhds (hUsub hx)
  -- the error `e = u - w_*`
  obtain ⟨B, hBdef⟩ : ∃ B : Coeff d m, B = oscillating A (q ^ 4) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : Field d m, e = fun x => u x - w' x := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Field d m,
      F = fun x => f (x, (q ^ 4)⁻¹ • x) - ellipticOp B w' x := ⟨_, rfl⟩
  have hBell : Elliptic ell B := hBdef ▸ ⟨hA.1, fun y ξ => hA.2 ((q ^ 4)⁻¹ • y) ξ⟩
  have hBc : ∀ i j α β, ContDiff ℝ ∞ (fun y => B y i j α β) := fun i j α β =>
    hBdef ▸ (hAs.2 i j α β).comp (contDiff_const_smul (R := ℝ) (q ^ 4 : ℝ)⁻¹)
  have hBs : ∀ S : Set (Point d), SmoothCoeffNear S B := fun S i j α β =>
    ⟨univ, isOpen_univ, subset_univ _, (hBc i j α β).contDiffOn⟩
  have heU : ContDiffOn ℝ ∞ e U := hedef ▸ huU.sub hw'U
  have hes : SmoothNear (closure Ω.interior) e := ⟨U, hUo, hUsub, heU⟩
  have he0 : EqOn e 0 Ω.boundary := by
    intro p hp
    have hpc : p ∈ closure Ω.interior := frontier_subset_closure hp
    rw [hedef]
    change u p - w' p = 0
    rw [hu.trace p hp, hw'eq hpc]
    exact sub_eq_zero.2 (hwtr p hp).symm
  have hFU : ContDiffOn ℝ ∞ F U := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun x => f (x, (q ^ 4)⁻¹ • x)) x :=
      (hf.1.comp (contDiff_id.prodMk (contDiff_const_smul (R := ℝ) (q ^ 4 : ℝ)⁻¹))).contDiffAt
    rw [hFdef]
    exact h1.sub (contDiffAt_ellipticOp hBc hUo hw'U hx)
  have heF : EqOn (ellipticOp B e) F Ω.interior := by
    intro x hx
    have hxc : x ∈ closure Ω.interior := subset_closure hx
    rw [hedef, CenterGradient.ellipticOp_sub (fun i j α β => (hBc i j α β).contDiffAt)
      (huU.contDiffAt (hmemU x hxc)) (hw'U.contDiffAt (hmemU x hxc)), hFdef]
    congr 1
    rw [hBdef]
    exact hu.equation x hx
  -- bounds for the source
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ, F₀ = CR * N * q ^ (L + 1) / (q ^ 4) ^ 2 := ⟨_, rfl⟩
  have hF₀0 : 0 ≤ F₀ := by rw [hF₀]; positivity
  have hFint : ∀ i ≤ kL, ∀ x ∈ Ω.interior, (q ^ 4) ^ i * ‖iteratedFDeriv ℝ i F x‖ ≤ F₀ := by
    intro i hi x hx
    have h1 := hres i hi x hx
    have hev : (fun y => (q ^ 4) ^ 2 • (f (y, (q ^ 4)⁻¹ • y) - ellipticOp (oscillating A (q ^ 4))
        (fun x => approximation col (q ^ 4) L P' E' x -
          (1 - col.η (Ω.dist x / q ^ 4)) • E'.K (L + 1) (x, (q ^ 4)⁻¹ • x)) y))
        =ᶠ[𝓝 x] fun y => (q ^ 4) ^ 2 • F y := by
      filter_upwards [hint.mem_nhds hx] with y hy
      rw [hFdef, hBdef]
      have : w' =ᶠ[𝓝 y] fun x => approximation col (q ^ 4) L P' E' x -
          (1 - col.η (Ω.dist x / q ^ 4)) • E'.K (L + 1) (x, (q ^ 4)⁻¹ • x) := by
        filter_upwards [hint.mem_nhds hy] with z hz using hw'eq (subset_closure hz)
      simp only [ellipticOp_congr this]
    have hFx : ContDiffAt ℝ i F x := (hFU.contDiffAt (hmemU x (subset_closure hx))).of_le
      (by exact_mod_cast le_top)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_smul_apply' hFx, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h1
    rw [hF₀, le_div_iff₀ (by positivity)]
    linear_combination h1
  have hFcl : ∀ i ≤ kL, ∀ x ∈ closure Ω.interior,
      (q ^ 4) ^ i * ‖iteratedFDeriv ℝ i F x‖ ≤ F₀ :=
    fun i hi => le_on_closure_of_smooth hUo hUsub hFU i (hFint i hi)
  -- the energy estimate
  obtain ⟨hMem, hLe, -⟩ := hEn' ell B e hBell (hBs _) hes he0
  have hsrc : normLp 2 (volume.restrict Ω.interior) (ellipticOp B e) ≤ Vh * F₀ := by
    have hae : ∀ᵐ x ∂(volume.restrict Ω.interior), ‖ellipticOp B e x‖ ≤ F₀ := by
      refine (ae_restrict_iff' hint.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      rw [heF hx]
      have := hFint 0 (Nat.zero_le _) x hx
      simpa using this
    have h1 := eLpNorm_le_of_ae_bound (p := 2) hMem.aestronglyMeasurable
      (by simpa [exponent] using hae)
    have h2 : (volume.restrict Ω.interior) univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      rwa [Measure.restrict_apply_univ]
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF₀0, ← hVh] at h3
    have hexp : exponent 2 = 2 := by simp [exponent]
    unfold normLp
    rw [hexp]
    exact h3
  have hel2 : normLp 2 (volume.restrict Ω.interior) e ≤ CE * ell⁻¹ * (Vh * F₀) :=
    hLe.2.trans (mul_le_mul_of_nonneg_left hsrc (by positivity))
  -- local estimates in balls of radius `ε`
  have hloc : ∀ j ≤ a', ∀ x ∈ closure Ω.interior,
      (q ^ 4) ^ j * ‖iteratedFDeriv ℝ j e x‖ ≤ C₁ * N * q ^ (J + 9) := by
    intro j hj x hx
    have hsub : closure (Ω.interior ∩ ball x (q ^ 4)) ⊆ U :=
      (closure_mono inter_subset_left).trans hUsub
    have h0 : ScaledDerivBound kL (q ^ 4) (closure Ω.interior ∩ ball x (q ^ 4)) 0 (0 : Field d m) := by
      intro i _ y _
      simp
    have h := hL' B x (q ^ 4) F 0 e F₀ 0 hx hs0 hs1 hBell (hBs _)
      (hBdef ▸ scaledCoeffBound hAs (coefficientBound_mono hkkL le_rfl hAk') hs0 _)
      ⟨U, hUo, hsub, heU⟩
      ⟨U, hUo, inter_subset_left.trans hUsub, hFU⟩
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
      (fun i hi y hy => hFcl i hi y hy.1) h0 hF₀0 le_rfl (heF.mono inter_subset_left)
      (he0.mono inter_subset_left) j hj x ⟨hx, mem_ball_self (by positivity)⟩
    have hmono : normLp 2 (volume.restrict (Ω.interior ∩ ball x (q ^ 4))) e ≤
        normLp 2 (volume.restrict Ω.interior) e := by
      have hexp : exponent 2 = 2 := by simp [exponent]
      have hm := hLe.1.eLpNorm_ne_top
      rw [hexp] at hm
      unfold normLp
      rw [hexp]
      exact ENNReal.toReal_mono hm
        (eLpNorm_mono_measure e (Measure.restrict_mono inter_subset_left le_rfl))
    rw [rpow_dim hq0.le, add_zero] at h
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (hmono.trans hel2) (by positivity)) le_rfl) hCL.le).trans ?_
    have hF₀' : (q ^ 4) ^ 2 * F₀ = CR * N * q ^ (L + 1) := by
      rw [hF₀]
      field_simp
    have hpow : (q ^ (2 * d))⁻¹ * F₀ * q ^ (2 * d) * q ^ 8 = CR * N * q ^ (L + 1) := by
      rw [hF₀]
      field_simp
    have hX : (q ^ (2 * d))⁻¹ * F₀ = CR * N * q ^ (J + 9) := by
      have hne : q ^ (2 * d) * q ^ 8 ≠ 0 := by positivity
      refine mul_right_cancel₀ hne ?_
      rw [← mul_assoc, hpow, hLdef]
      ring
    have hY : (q ^ 4) ^ 2 * F₀ ≤ CR * N * q ^ (J + 9) := by
      rw [hF₀']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by omega)) (by positivity)
    calc CL * ((q ^ (2 * d))⁻¹ * (CE * ell⁻¹ * (Vh * F₀)) + (q ^ 4) ^ 2 * F₀)
        = CL * (CE * ell⁻¹ * Vh * ((q ^ (2 * d))⁻¹ * F₀) + (q ^ 4) ^ 2 * F₀) := by ring
      _ ≤ CL * (CE * ell⁻¹ * Vh * (CR * N * q ^ (J + 9)) + CR * N * q ^ (J + 9)) := by
          rw [hX]
          gcongr
      _ = C₁ * N * q ^ (J + 9) := by rw [hC₁]; ring
  -- the three parts of `u - w_J`
  obtain ⟨R, hRdef⟩ : ∃ R : Field d m, R = fun x => u x - ∑ j ∈ Finset.range (J + 1), V j x :=
    ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Field d m,
      K = fun x => ∑ j ∈ Finset.range (L + 1), V j x - w' x := ⟨_, rfl⟩
  have hsplit : R = fun x => e x + ∑ j ∈ Finset.Ico (J + 1) (L + 1), V j x - K x := by
    funext x
    rw [hRdef, hedef, hKdef]
    change u x - ∑ j ∈ Finset.range (J + 1), V j x =
      u x - w' x + ∑ j ∈ Finset.Ico (J + 1) (L + 1), V j x -
        (∑ j ∈ Finset.range (L + 1), V j x - w' x)
    rw [← Finset.sum_range_add_sum_Ico (fun j => V j x) (show J + 1 ≤ L + 1 by omega)]
    abel
  have hRU : ContDiffOn ℝ ∞ R U := by
    rw [hRdef]
    exact huU.sub (ContDiffOn.sum fun j hj => hVU j (by have := Finset.mem_range.1 hj; omega))
  have hKfun : ∀ x ∈ Ω.interior, K =ᶠ[𝓝 x]
      fun x => (1 - col.η (Ω.dist x / q ^ 4)) • E'.K (L + 1) (x, (q ^ 4)⁻¹ • x) := by
    intro x hx
    filter_upwards [hint.mem_nhds hx] with y hy
    have hyc : y ∈ closure Ω.interior := subset_closure hy
    have hsum : ∑ j ∈ Finset.range (L + 1), V j y = approximation col (q ^ 4) L P' E' y :=
      Finset.sum_congr rfl fun j hj => (hV j (by have := Finset.mem_range.1 hj; omega)).2 hyc
    rw [hKdef]
    change ∑ j ∈ Finset.range (L + 1), V j y - w' y = _
    rw [hsum, hw'eq hyc]
    exact sub_sub_cancel _ _
  have hVterm : ∀ j ≤ L, ∀ x ∈ Ω.interior, V j =ᶠ[𝓝 x] term col (q ^ 4) P' E' j := by
    intro j hj x hx
    filter_upwards [hint.mem_nhds hx] with y hy using (hV j hj).2 (subset_closure hy)
  have hBrV : ∀ j ≤ L, ∀ x ∈ Ω.interior,
      Br (q ^ 4) (Ω.dist x) a' x (CT * N * q ^ j) (V j) := by
    intro j hj x hx
    have h := (TB j hj).2.2 (term col (q ^ 4) P' E' j) (Or.inl rfl) x hx
    have hs := (hVU j hj).contDiffAt (hmemU x (subset_closure hx))
    refine Br.congr (h := term col (q ^ 4) P' E' j) ?_ (hVterm j hj x hx)
    exact ⟨hs.congr_of_eventuallyEq (hVterm j hj x hx).symm, h.1, h.2⟩
  have hBrK : ∀ x ∈ Ω.interior, Br (q ^ 4) (Ω.dist x) a' x (CT * N * q ^ L) K := by
    intro x hx
    have h := (TB L le_rfl).2.2 _ (Or.inr (Or.inr rfl)) x hx
    have hxc : x ∈ closure Ω.interior := subset_closure hx
    have hs : ContDiffAt ℝ ∞ K x := by
      rw [hKdef]
      exact (ContDiffAt.sum fun j hj => (hVU j (by have := Finset.mem_range.1 hj; omega)).contDiffAt
        (hmemU x hxc)).sub (hw'U.contDiffAt (hmemU x hxc))
    refine Br.congr ?_ (hKfun x hx)
    exact ⟨hs.congr_of_eventuallyEq (hKfun x hx).symm, h.1, h.2⟩
  have hBre : ∀ x ∈ Ω.interior,
      Br (q ^ 4) (Ω.dist x) a' x ((1 + D) * C₁ * N * q ^ (J + 1)) e := by
    intro x hx
    have hxc : x ∈ closure Ω.interior := subset_closure hx
    have hsmall : C₁ * N * q ^ (J + 5) ≤ C₁ * N * q ^ (J + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by omega)) (by positivity)
    have hD1 : C₁ * N * q ^ (J + 1) ≤ (1 + D) * C₁ * N * q ^ (J + 1) := by
      have : 0 ≤ D * (C₁ * N * q ^ (J + 1)) := by positivity
      linear_combination this
    refine ⟨heU.contDiffAt (hmemU x hxc), ?_, fun i hi1 hi => ?_⟩
    · have h0 := hloc 0 (Nat.zero_le _) x hxc
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      refine h0.trans (le_trans ?_ (hsmall.trans hD1))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by omega)) (by positivity)
    · have h1 := hloc i hi x hxc
      have hδ := hD x hx
      have hδ0 : 0 ≤ Ω.dist x := infDist_nonneg
      have hpow : (q ^ 4) ^ (i - 1) * q ^ 4 = (q ^ 4 : ℝ) ^ i := by
        rw [← pow_succ, Nat.sub_add_cancel hi1]
      have hG : (q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i e x‖ ≤ C₁ * N * q ^ (J + 5) := by
        refine le_of_mul_le_mul_right ?_ hs0
        calc (q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i e x‖ * q ^ 4
            = (q ^ 4) ^ i * ‖iteratedFDeriv ℝ i e x‖ := by rw [← hpow]; ring
          _ ≤ C₁ * N * q ^ (J + 9) := h1
          _ = C₁ * N * q ^ (J + 5) * q ^ 4 := by ring
      calc (q ^ 4 + Ω.dist x) * (q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i e x‖
          = (q ^ 4 + Ω.dist x) * ((q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i e x‖) := by ring
        _ ≤ (1 + D) * (C₁ * N * q ^ (J + 5)) :=
            mul_le_mul (add_le_add hs1 hδ) hG (by positivity) (by positivity)
        _ ≤ (1 + D) * (C₁ * N * q ^ (J + 1)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (1 + D) * C₁ * N * q ^ (J + 1) := by ring
  have hBrR : ∀ x ∈ Ω.interior, Br (q ^ 4) (Ω.dist x) a' x (C₂ * N * q ^ (J + 1)) R := by
    intro x hx
    have hδ0 : 0 ≤ Ω.dist x := infDist_nonneg
    have hI : Br (q ^ 4) (Ω.dist x) a' x
        ((Finset.Ico (J + 1) (L + 1)).card * (CT * N * q ^ (J + 1)))
        (fun y => ∑ j ∈ Finset.Ico (J + 1) (L + 1), V j y) := by
      refine Br.sum hs0.le hδ0 _ fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      refine (hBrV j (by omega) x hx).mono ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 hj1) (by positivity)
    have hK' := (hBrK x hx).mono (B' := CT * N * q ^ (J + 1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by omega)) (by positivity))
    have h := (Br.add hs0.le hδ0 (hBre x hx) hI).sub hs0.le hδ0 hK'
    rw [hsplit]
    refine h.mono ?_
    have hcard : ((Finset.Ico (J + 1) (L + 1)).card : ℝ) ≤ L := by
      rw [Nat.card_Ico]
      exact_mod_cast (show L + 1 - (J + 1) ≤ L by omega)
    have h1 : ((Finset.Ico (J + 1) (L + 1)).card : ℝ) * (CT * N * q ^ (J + 1)) ≤
        L * (CT * N * q ^ (J + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    rw [hC₂]
    linear_combination h1
  -- the factor `min 1 (dist / ε)`
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = C₂ * N * q ^ (J + 1) := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  have hRb : ∀ p ∈ Ω.boundary, R p = 0 := by
    intro p hp
    have hpc : p ∈ closure Ω.interior := frontier_subset_closure hp
    have hsum : ∑ j ∈ Finset.range (J + 1), V j p = g (p, (q ^ 4)⁻¹ • p) := by
      have : ∀ j ∈ Finset.range (J + 1), V j p = if j = 0 then g (p, (q ^ 4)⁻¹ • p) else 0 := by
        intro j hj
        have hjL : j ≤ L := by have := Finset.mem_range.1 hj; omega
        rw [(hV j hjL).2 hpc]
        exact (TB j hjL).2.1 p hp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hRdef]
    change u p - ∑ j ∈ Finset.range (J + 1), V j p = 0
    rw [hsum, hu.trace p hp, sub_self]
  have hgradint : ∀ x ∈ Ω.interior, q ^ 4 * ‖iteratedFDeriv ℝ 1 R x‖ ≤ Bd := by
    intro x hx
    have h := (hBrR x hx).deriv 1 le_rfl ha1
    rw [Nat.sub_self, pow_zero, mul_one] at h
    rw [hBd]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h
    exact le_add_of_nonneg_right infDist_nonneg
  have hgrad := le_on_closure_of_smooth hUo hUsub hRU 1 hgradint
  have hmin : ∀ x ∈ Ω.interior, ‖R x‖ ≤ Bd * min 1 (Ω.dist x / q ^ 4) := by
    intro x hx
    have h1 : ‖R x‖ ≤ Bd := hBd ▸ (hBrR x hx).value
    have h2 : ‖R x‖ ≤ Bd * (Ω.dist x / q ^ 4) := by
      obtain ⟨p, hp, hxp⟩ := Collar.exists_nearest hbne x
      have hseg := Collar.segment_nearest_subset_closure (subset_closure hx) hp hxp
      have h := (convex_segment x p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := R)
        (C := Bd / q ^ 4)
        (fun y hy => (hRU.contDiffAt (hmemU y (hseg hy))).differentiableAt (by simp))
        (fun y hy => by
          rw [← norm_iteratedFDeriv_one, le_div_iff₀ hs0, mul_comm]
          exact hgrad y (hseg hy))
        (left_mem_segment ℝ x p) (right_mem_segment ℝ x p)
      rw [hRb p hp, zero_sub, norm_neg, ← dist_eq_norm, dist_comm, ← hxp] at h
      refine h.trans_eq ?_
      change Bd / q ^ 4 * Ω.dist x = _
      ring
    rw [mul_min_of_nonneg _ _ hBd0, mul_one]
    exact le_min h1 h2
  -- conclusion
  have hquarter : ∀ n : ℕ, ∀ t : ℝ, t = n → (q ^ 4 : ℝ) ^ (t / 4) = q ^ n :=
    fun n t ht => rpow_quarter hq0.le n ht
  intro w error
  have herr : error = (C₂ + CT + 1) * N * q ^ (J + 1) := by
    change (C₂ + CT + 1) * N * (q ^ 4 : ℝ) ^ (((J : ℝ) + 1) / 4) = _
    rw [hquarter (J + 1) _ (by push_cast; ring)]
  have hBe : Bd ≤ error := by
    rw [hBd, herr]
    gcongr
    linarith
  have hRw : EqOn (fun x => u x - w x) R (closure Ω.interior) := by
    intro x hx
    have hsum : w x = ∑ j ∈ Finset.range (J + 1), V j x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ : j ≤ J := by have := Finset.mem_range.1 hj; omega
      rw [hterm j hjJ hx, (hV j (by omega)).2 hx]
    rw [hRdef]
    change u x - w x = u x - ∑ j ∈ Finset.range (J + 1), V j x
    rw [hsum]
  refine ⟨fun p hp => ?_, fun j hj => ?_, fun x hx => ?_⟩
  · have hpc : p ∈ closure Ω.interior := frontier_subset_closure hp
    have h1 : u p - w p = 0 := (hRw hpc).trans (hRb p hp)
    rw [← sub_eq_zero.1 h1]
    exact hu.trace p hp
  · exact ⟨V j, (hV j (by omega)).1, fun x hx => ((hV j (by omega)).2 hx).trans (hterm j hj hx).symm⟩
  have hxc : x ∈ closure Ω.interior := subset_closure hx
  have hev : (fun x => u x - w x) =ᶠ[𝓝 x] R := by
    filter_upwards [hint.mem_nhds hx] with y hy using hRw (subset_closure hy)
  have hmin0 : 0 ≤ min 1 (Ω.dist x / q ^ 4) :=
    le_min zero_le_one (div_nonneg infDist_nonneg hs0.le)
  refine ⟨?_, fun i hi1 hi => ?_, fun j hj => ?_⟩
  · rw [show u x - w x = R x from hRw hxc]
    exact (hmin x hx).trans (mul_le_mul_of_nonneg_right hBe hmin0)
  · rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (hBd ▸ (hBrR x hx).deriv i hi1 (hi.trans haa) :
      (q ^ 4 + Ω.dist x) * (q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i R x‖ ≤ Bd).trans hBe
  · have hjL : j ≤ L := by omega
    have hevj : term col (q ^ 4) P E j =ᶠ[𝓝 x] V j := by
      filter_upwards [hint.mem_nhds hx] with y hy
      rw [hterm j hj (subset_closure hy), (hV j hjL).2 (subset_closure hy)]
    rw [hquarter j _ rfl]
    have hle : CT * N * q ^ j ≤ (C₂ + CT + 1) * N * q ^ j := by
      gcongr
      linarith
    have hb := (hBrV j hjL x hx).mono hle
    refine ⟨?_, fun i hi1 hi => ?_⟩
    · rw [hevj.eq_of_nhds]
      exact hb.value
    · rw [(hevj.iteratedFDeriv ℝ i).eq_of_nhds]
      exact hb.deriv i hi1 (hi.trans haa)

end BoundaryLayers
