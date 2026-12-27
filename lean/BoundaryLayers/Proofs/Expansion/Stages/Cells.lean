/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Stages.Core
public import BoundaryLayers.Proofs.Expansion.StageInterior.Basic

/-! The cell functions of order `j ≥ 1`. Expansion paper, (7.6). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Stages

variable {d m : ℕ}

private theorem act_add' (T : Tensor d m) (G G' : Fin d → Value m) (i : Fin d) :
    act T (fun k => G k + G' k) i = act T G i + act T G' i := by
  ext α
  simp only [act, vec, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem norm_dir_slow (k : Fin d) : ‖((basis k, 0) : Point d × Point d)‖ = 1 := by
  simp [Prod.norm_def, basis]

private theorem norm_dir_fast (k : Fin d) : ‖((0, basis k) : Point d × Point d)‖ = 1 := by
  simp [Prod.norm_def, basis]

/-- A slow derivative costs one power of the length. -/
private theorem slow_bound {r : ℕ} {s B : ℝ} (hs : 0 < s) {S : Set (Point d × Point d)} {u : TwoScale d m}
    (h : JetBound (slowScale d (Point d) s) (r + 1) S (fun _ => B) u) (su : SmoothNear S u) (k : Fin d) :
    JetBound (slowScale d (Point d) s) r S (fun _ => B / s) (slowD k u) := by
  have h1 := h.fderiv_apply' su (basis k, 0) (basis k, 0) hs (by simp [slowScale])
  refine h1.mono fun _ _ => le_of_eq ?_
  rw [norm_dir_slow]
  ring

private theorem fast_bound {r : ℕ} {s B : ℝ} {S : Set (Point d × Point d)} {u : TwoScale d m}
    (h : JetBound (slowScale d (Point d) s) (r + 1) S (fun _ => B) u) (su : SmoothNear S u) (k : Fin d) :
    JetBound (slowScale d (Point d) s) r S (fun _ => B) (fastD k u) := by
  have h1 := h.fderiv_apply su (0, basis k)
  have he : slowScale d (Point d) s (0, basis k) = (0, basis k) := by simp [slowScale]
  rw [he, norm_dir_fast] at h1
  simp only [one_mul] at h1
  exact h1

/-- The coefficient, as a function of both variables. -/
private theorem coeff_bound {A : Coeff d m} (hA : SmoothCoefficients A) {n r : ℕ} {M : ℝ}
    (hM : CoefficientBound n M A) (hr : r ≤ n) (s : ℝ) (x : Point d) (i j : Fin d) (α β : Fin m) :
    JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => M) (fun z => A z.2 i j α β) := by
  have h := (StageInterior.coeff_jet hA hM i j α β).of_le hr
  have h1 := h.comp_dir_of_norm_le_one (ContinuousLinearMap.snd ℝ (Point d) (Point d))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact _root_.norm_snd_le z)
  have h2 := h1.comp_linear (smoothNear_of_contDiff (hA.2 i j α β))
    (ContinuousLinearMap.snd ℝ (Point d) (Point d)) (slowScale d (Point d) s)
    (by
      ext z <;> simp [slowScale])
  exact h2.mono_set (subset_univ _)

private theorem norm_slowScale_le' {s S : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) (hS : 1 ≤ S) :
    ‖slowScale d (Point d) s‖ ≤ S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hS) fun z => ?_
  change max ‖s • z.1‖ ‖z.2‖ ≤ S * ‖z‖
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul hsS (norm_fst_le z) (norm_nonneg _) (zero_le_one.trans hS)
  · exact (norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hS)

/-- The datum, measured with a length which is not larger than `S`. -/
private theorem datum_bound {Ω : SmoothDomain d} {k r : ℕ} {N s S : ℝ} {f : TwoScale d m} (hf : DataBound Ω k N f)
    (hr : r ≤ k) (hN : 0 ≤ N) (hs : 0 < s) (hsS : s ≤ S) (hS : 1 ≤ S) {x : Point d} (hx : x ∈ closure Ω.interior) :
    JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => N * S ^ (r + 2) / s ^ 2) f := by
  rintro i hi ⟨a, y⟩ ⟨ha, -⟩
  have ha' : a = x := ha
  rw [ha']
  have h1 := hf i (hi.trans hr) x hx y
  have h2 : N * S ^ r ≤ N * S ^ (r + 2) / s ^ 2 := by
    rw [le_div_iff₀ (pow_pos hs 2), pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsS 2)
      (mul_nonneg hN (pow_nonneg (zero_le_one.trans hS) _))
  refine le_trans ?_ h2
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul h1 ?_ (pow_nonneg (norm_nonneg _) _) hN
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_slowScale_le' hs.le hsS hS) i).trans (pow_le_pow_right₀ hS hi)

end BoundaryLayers.Stages

namespace BoundaryLayers

open Stages

public theorem Expansion.StageCells.proof : Expansion.StageCells.Stmt := by
  intro d m Ω col ell _ hell L σ j r hj1 hjL
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hnL : n ≤ L := by omega
  set R : ℕ := (r + 1) + ((r + 1) + d + 2) with hR
  refine ⟨R + 1, fun M₀ H Hs C₀ hM₀ hC₀ => ?_⟩
  obtain ⟨Cw, hCw1, hw⟩ := exists_jetBound_of_words d (r + 1)
  obtain ⟨Cc, hCc, hcore⟩ := cell_core ell M₀ hell hM₀ d m (r + 1)
  obtain ⟨D, hD⟩ := Ω.bounded.isCompact_closure.exists_bound_of_continuousOn
    (show Continuous Ω.dist from Metric.continuous_infDist_pt _).continuousOn
  obtain ⟨x0, hx0⟩ := Ω.nonempty
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x0 (subset_closure hx0))
  set Sm : ℝ := 1 + D with hSm
  have hSm1 : 1 ≤ Sm := le_add_of_nonneg_right hD0
  set Cd : ℝ := max (2 ^ R * d * (m : ℝ) ^ 2 * M₀) (d + Sm ^ (R + 2) / C₀) with hCd
  have hCd0 : 0 ≤ Cd := le_trans (by positivity) (le_max_left _ _)
  set C1 : ℝ := Cw * (Cc * Cd) with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg (zero_le_one.trans hCw1) (mul_nonneg hCc.le hCd0)
  set C2 : ℝ := 2 ^ r * d * (m : ℝ) ^ 2 * M₀ * (1 + C1) with hC2
  have hC20 : 0 ≤ C2 := mul_nonneg (by positivity) (by positivity)
  refine ⟨(C1 + C2) * C₀ + 1, by positivity, 1, one_pos, ?_⟩
  intro A χ hE hA hcoef hχ q hq P hadm f g N hf _ hdata _ E hex hint x hx s hs
  have hq0 : 0 < q := hq.1
  have hq1 : q ≤ 1 := hq.2.le
  rw [Nat.add_sub_cancel] at hint hs ⊢
  have hN : 0 ≤ N := (norm_nonneg _).trans (hdata 0 (Nat.zero_le _) x0 (subset_closure hx0) 0)
  set Θ : ℝ := C₀ * N * q ^ n with hΘ
  have hΘ0 : 0 ≤ Θ := mul_nonneg (mul_nonneg hC₀.le hN) (pow_nonneg hq0.le _)
  have hsb : 0 < s ∧ s ≤ Sm := by
    have h3 : 0 < q ^ 3 := by positivity
    rcases hs with rfl | ⟨β, -, rfl, -⟩
    · refine ⟨add_pos_of_pos_of_nonneg h3 Metric.infDist_nonneg, add_le_add (pow_le_one₀ hq0.le hq1) ?_⟩
      exact (le_abs_self _).trans (hD x hx)
    · obtain ⟨Hs', -, hP⟩ := hadm
      have hT := hP.scale_mem β
      have hT0 : 0 < P.scale β := lt_of_lt_of_le one_pos hT.1
      refine ⟨mul_pos h3 hT0, le_trans ?_ hSm1⟩
      calc q ^ 3 * P.scale β ≤ q ^ 3 * q⁻¹ := mul_le_mul_of_nonneg_left hT.2 h3.le
        _ = q ^ 2 := by field_simp
        _ ≤ 1 := pow_le_one₀ hq0.le hq1
  obtain ⟨hs0, hsS⟩ := hsb
  set B : ℝ := Θ * (q ^ 4 / s ^ 2) with hB
  have hB0 : 0 ≤ B := mul_nonneg hΘ0 (div_nonneg (pow_nonneg hq0.le _) (sq_nonneg _))
  -- a common open set on which all functions are smooth
  obtain ⟨Uc, hUc, hsc, hcc⟩ := (hex.cell_smooth (n + 1) hjL).1
  obtain ⟨UK, hUK, hsK, hKc⟩ := smoothNear_K hχ hex (n := n + 1) (by omega)
  choose UF hUF hsF hFc using fun i => smoothNear_F hA hχ hex hnL i
  set U : Set (Point d × Point d) := Uc ∩ UK ∩ ⋂ i, UF i with hUdef
  have hU : IsOpen U := (hUc.inter hUK).inter (isOpen_iInter_of_finite hUF)
  have hsub : closedSet Ω ⊆ U := subset_inter (subset_inter hsc hsK) (subset_iInter hsF)
  have hc : ContDiffOn ℝ ∞ (E.c (n + 1)) U := hcc.mono fun z hz => hz.1.1
  have hK : ContDiffOn ℝ ∞ (E.K (n + 1)) U := hKc.mono fun z hz => hz.1.2
  have hF : ∀ i, ContDiffOn ℝ ∞ (E.F n i) U := fun i => (hFc i).mono fun z hz => mem_iInter.1 hz.2 i
  set S : Set (Point d × Point d) := {x} ×ˢ univ with hS
  have hSsub : S ⊆ closedSet Ω := by
    rintro ⟨a, y⟩ ⟨ha, -⟩
    have ha' : a = x := ha
    rw [ha']
    exact ⟨hx, mem_univ _⟩
  have hsn : ∀ {u : TwoScale d m}, ContDiffOn ℝ ∞ u U → SmoothNear S u :=
    fun hu => ⟨U, hU, hSsub.trans hsub, hu⟩
  set G : Fin d → TwoScale d m := fun i z => act (A z.2) (fun k => slowD k (E.K (n + 1)) z) i with hGdef
  set gg : TwoScale d m := fun z => q ^ 4 • ((∑ i, slowD i (E.F n i) z) + if n + 1 = 1 then f z else 0) with hgg
  have hslowK : ∀ k, ContDiffOn ℝ ∞ (slowD k (E.K (n + 1))) U :=
    fun k => contDiffOn_words hU hK [Sum.inl k]
  have hslowF : ∀ i, ContDiffOn ℝ ∞ (slowD i (E.F n i)) U :=
    fun i => contDiffOn_words hU (hF i) [Sum.inl i]
  have hfast : ∀ k, ContDiffOn ℝ ∞ (fastD k (E.c (n + 1))) U :=
    fun k => contDiffOn_words hU hc [Sum.inr k]
  have hAs : ∀ i j α β, SmoothNear S fun z => A z.2 i j α β := fun i j α β => smoothNear_coeff hA S i j α β
  have hGs : ∀ i, ContDiffOn ℝ ∞ (G i) U := by
    intro i
    refine contDiffOn_euclidean.mpr fun α => ?_
    change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.2 i j α β * slowD j (E.K (n + 1)) z β) U
    refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
    exact ((hA.2 i j α β).comp contDiff_snd).contDiffOn.mul (contDiffOn_euclidean.mp (hslowK j) β)
  have hfs : ContDiffOn ℝ ∞ (fun z => if n + 1 = 1 then f z else 0) U := by
    split_ifs
    · exact hf.1.contDiffOn
    · exact contDiffOn_const
  have hsum : ContDiffOn ℝ ∞ (fun z => ∑ i, slowD i (E.F n i) z) U := ContDiffOn.sum fun i _ => hslowF i
  have hggs : ContDiffOn ℝ ∞ gg U := (hsum.add hfs).const_smul (q ^ 4)
  -- bounds for the data
  have hKj : JetBound (slowScale d (Point d) s) (R + 1) S (fun _ => Θ * (q ^ 4 / s)) (E.K (n + 1)) :=
    hint.cell x hx s hs
  have hFj : ∀ i, JetBound (slowScale d (Point d) s) (R + 1) S (fun _ => Θ / s) (E.F n i) :=
    fun i => hint.flux x hx s hs i
  have hKslow : ∀ k, JetBound (slowScale d (Point d) s) R S (fun _ => B) (slowD k (E.K (n + 1))) := by
    intro k
    refine (slow_bound hs0 hKj (hsn hK) k).mono fun _ _ => le_of_eq ?_
    rw [hB]
    field_simp
  have hGb : ∀ i, JetBound (slowScale d (Point d) s) R S (fun _ => Cd * B) (G i) := by
    intro i
    refine (JetBound.act (A := fun z => A z.2) (Gr := fun k => slowD k (E.K (n + 1))) (Ba := fun _ => M₀)
      (Bg := fun _ => B) (fun i j α β => coeff_bound hA hcoef (by omega) s x i j α β) hKslow hAs
      (fun k => hsn (hslowK k)) i).mono fun _ _ => ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
  have hggb : JetBound (slowScale d (Point d) s) R S (fun _ => Cd * B) gg := by
    have h1 : JetBound (slowScale d (Point d) s) R S (fun _ => (d : ℝ) * (Θ / s ^ 2))
        (fun z => ∑ i, slowD i (E.F n i) z) := by
      refine (JetBound.finset_sum Finset.univ (Bf := fun _ _ => Θ / s ^ 2) (f := fun i => slowD i (E.F n i))
        (fun i _ => ?_) fun i _ => hsn (hslowF i)).mono fun _ _ => le_of_eq ?_
      · refine (slow_bound hs0 (hFj i) (hsn (hF i)) i).mono fun _ _ => le_of_eq ?_
        field_simp
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : JetBound (slowScale d (Point d) s) R S (fun _ => Sm ^ (R + 2) / C₀ * (Θ / s ^ 2))
        (fun z => if n + 1 = 1 then f z else 0) := by
      split_ifs with hn
      · have hn0 : n = 0 := by omega
        refine (datum_bound hdata (by omega) hN hs0 hsS hSm1 hx).mono fun _ _ => le_of_eq ?_
        rw [hΘ, hn0, pow_zero, mul_one]
        field_simp
      · exact JetBound.zero fun _ _ => mul_nonneg
          (div_nonneg (pow_nonneg (zero_le_one.trans hSm1) _) hC₀.le) (div_nonneg hΘ0 (sq_nonneg _))
    have h3 := (h1.add h2 (hsn hsum) (hsn hfs)).const_smul (hsn (hsum.add hfs)) (q ^ 4)
    refine h3.mono fun _ _ => ?_
    have he : |q ^ 4| * ((d : ℝ) * (Θ / s ^ 2) + Sm ^ (R + 2) / C₀ * (Θ / s ^ 2)) =
        (d + Sm ^ (R + 2) / C₀) * B := by
      rw [abs_of_nonneg (pow_nonneg hq0.le 4), hB]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB0
  -- the cell problem
  have hint' : ∀ x' ∈ Ω.interior, Periodic fun y => E.K (n + 1) (x', y) := periodic_K hχ hex (by omega)
  have hpc : ∀ x' ∈ Ω.interior, Periodic fun y => E.c (n + 1) (x', y) :=
    fun x' hx' => ((hex.cell_smooth (n + 1) hjL).2 x' (subset_closure hx')).1
  have hpG : ∀ i, ∀ x' ∈ Ω.interior, Periodic fun y => G i (x', y) := by
    intro i x' hx' y z
    have h1 : ∀ k, slowD k (E.K (n + 1)) (x', y + lattice z) = slowD k (E.K (n + 1)) (x', y) := fun k =>
      periodic_fderiv (Collar.isOpen_domain Ω) hint' (basis k, 0) hx' y z
    simp only [hGdef, h1, hA.1 y z]
  have hpg : ∀ x' ∈ Ω.interior, Periodic fun y => gg (x', y) := by
    intro x' hx' y z
    have h1 : ∀ i, slowD i (E.F n i) (x', y + lattice z) = slowD i (E.F n i) (x', y) := fun i =>
      periodic_fderiv (Collar.isOpen_domain Ω) (periodic_F hA hχ hex hnL i) (basis i, 0) hx' y z
    have h2 : f (x', y + lattice z) = f (x', y) := hf.2 x' y z
    simp only [hgg, h1, h2]
  have heq : ∀ x' ∈ Ω.interior, ∀ y, -∑ i, words [Sum.inr i] (fastFlux A i (E.c (n + 1))) (x', y) =
      (∑ i, words [Sum.inr i] (G i) (x', y)) + gg (x', y) := by
    intro x' hx' y
    have hz : (x', y) ∈ U := hsub ⟨subset_closure hx', mem_univ _⟩
    have h1 : ∀ i, fastD i (E.Pc (n + 1) i) (x', y) =
        words [Sum.inr i] (G i) (x', y) + words [Sum.inr i] (fastFlux A i (E.c (n + 1))) (x', y) := by
      intro i
      have hP : E.Pc (n + 1) i = fun z => G i z + fastFlux A i (E.c (n + 1)) z := by
        funext z
        rw [hex.cell_flux (n + 1) hjL, act_add']
        rfl
      rw [hP]
      exact words_add hU (hGs i) (contDiffOn_fastFlux hA hU hc i) [Sum.inr i] hz
    have h2 := hex.cell_equation (n + 1) hjL x' (subset_closure hx') y
    have h3 : previous 0 E.F (n + 1) = E.F n := by simp [previous]
    simp only [h1, h3, Finset.sum_add_distrib, neg_smul] at h2
    have h4 : gg (x', y) = q ^ 4 • ((∑ i, slowD i (E.F n i) (x', y)) + if n + 1 = 1 then f (x', y) else 0) := rfl
    rw [h4]
    rw [neg_eq_iff_add_eq_zero]
    refine Eq.trans ?_ (eq_neg_iff_add_eq_zero.1 h2)
    abel
  have hwords : ∀ (u : TwoScale d m), ContDiffOn ℝ ∞ u U →
      JetBound (slowScale d (Point d) s) R S (fun _ => Cd * B) u →
      ∀ l : List (Fin d ⊕ Fin d), l.length ≤ (r + 1) + ((r + 1) + d + 2) → ∀ y,
        ‖words l u (x, y)‖ ≤ Cd * B / s ^ slowCount l :=
    fun u hu hb l hl y => norm_words_le hU hu hs0 hb (hsub ⟨hx, mem_univ _⟩) (show (x, y) ∈ S from ⟨mem_singleton _, mem_univ _⟩) (hR ▸ hl)
  have hsol := hcore Ω A hE hA (fun i hi => hcoef i (by omega)) (E.c (n + 1)) gg G U hU hsub hc hggs hGs hpc hpg hpG
    (fun x' hx' => ((hex.cell_smooth (n + 1) hjL).2 x' (subset_closure hx')).2) heq x hx s (Cd * B) hs0
    (mul_nonneg hCd0 hB0) (hwords gg hggs hggb) (fun i => hwords (G i) (hGs i) (hGb i))
  have hcb : JetBound (slowScale d (Point d) s) (r + 1) S (fun _ => C1 * B) (E.c (n + 1)) := by
    have h := hw (Value m) U (E.c (n + 1)) hU hc x (fun y => hsub ⟨hx, mem_univ _⟩) s (Cc * (Cd * B)) hs0
      (mul_nonneg hCc.le (mul_nonneg hCd0 hB0)) hsol
    refine h.mono fun _ _ => le_of_eq ?_
    rw [hC1]
    ring
  have hfinal : ∀ K : ℝ, 0 ≤ K → K ≤ C1 + C2 →
      K * B ≤ ((C1 + C2) * C₀ + 1) * N * q ^ n * (q ^ 4 / s ^ 2) := by
    intro K _ hK
    have h0 : 0 ≤ N * q ^ n * (q ^ 4 / s ^ 2) :=
      mul_nonneg (mul_nonneg hN (pow_nonneg hq0.le _)) (div_nonneg (pow_nonneg hq0.le _) (sq_nonneg _))
    calc K * B = K * C₀ * (N * q ^ n * (q ^ 4 / s ^ 2)) := by rw [hB, hΘ]; ring
      _ ≤ ((C1 + C2) * C₀ + 1) * (N * q ^ n * (q ^ 4 / s ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact (mul_le_mul_of_nonneg_right hK hC₀.le).trans (le_add_of_nonneg_right zero_le_one)
      _ = _ := by ring
  constructor
  · exact (hcb.of_le (by omega : r ≤ r + 1)).mono fun _ _ => hfinal C1 hC10 (le_add_of_nonneg_right hC20)
  · intro i
    have hrows : ∀ k, JetBound (slowScale d (Point d) s) r S (fun _ => (1 + C1) * B)
        (fun z => slowD k (E.K (n + 1)) z + fastD k (E.c (n + 1)) z) := by
      intro k
      have h1 := (hKslow k).of_le (r' := r) (by omega)
      have h2 := fast_bound hcb (hsn hc) k
      refine (h1.add h2 (hsn (hslowK k)) (hsn (hfast k))).mono fun _ _ => le_of_eq ?_
      ring
    have h := JetBound.act (A := fun z => A z.2)
      (Gr := fun k z => slowD k (E.K (n + 1)) z + fastD k (E.c (n + 1)) z) (Ba := fun _ => M₀)
      (Bg := fun _ => (1 + C1) * B) (fun i j α β => coeff_bound hA hcoef (by omega) s x i j α β) hrows hAs
      (fun k => hsn ((hslowK k).add (hfast k))) i
    have hP : E.Pc (n + 1) i = fun z => act (A z.2)
        (fun k => slowD k (E.K (n + 1)) z + fastD k (E.c (n + 1)) z) i :=
      funext fun z => hex.cell_flux (n + 1) hjL z i
    change JetBound (slowScale d (Point d) s) r S _ (E.Pc (n + 1) i)
    rw [hP]
    refine h.mono fun _ _ => ?_
    refine le_trans (le_of_eq ?_) (hfinal C2 hC20 (le_add_of_nonneg_left hC10))
    rw [hC2]
    ring

end BoundaryLayers
