/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.Ball.Output
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import all BoundaryLayers.Proofs.Regularity.PoleAssembly.Main

/-! The two normalized slow blocks of the assembled graph. -/

open Set Filter ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.RegSlowBlock

open RegLayer RegPoleAssembly

public theorem assembly (h1 : RegSlowColumns.Stmt) (h2 : RegFastColumns.Stmt) :
    ∀ e : ℕ → ℕ, ∃ d : ℕ, e 0 ≤ d ∧
    ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (K : ℝ) (Θ Θ' : Set E) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (o : ℝ × E → LayerOps U W G)
      (a : σ → ℝ × E → ℝ) (τ : σ → ℝ × E → V →L[ℂ] G),
      2 ≤ K → PoleFamily K e Θ slow fast o a τ → IsOpen Θ' →
      (∀ θ ∈ Θ', Metric.ball θ (K ^ e 0)⁻¹ ⊆ Θ) →
      let S := Ioo (-(K ^ d)⁻¹) (K ^ d)⁻¹ ×ˢ Θ'
      ∃ (P Q : σ → ℝ × E → V →L[ℂ] U) (Λ : σ → ℝ × E → V →L[ℂ] V)
        (R : σ → ℝ × E → V →L[ℂ] F) (g : σ → ℝ × E → V →L[ℂ] V) (C : ℝ), 0 < C ∧
        (∀ j, ContinuousOn (P j) S ∧ ContinuousOn (Q j) S ∧
          ContinuousOn (Λ j) S ∧ ContinuousOn (R j) S) ∧
        (∀ j x, x ∈ S → (∀ v, 0 ≤ (inner ℂ v (Λ j x v)).re) ∧ IsUnit (Λ j x) ∧
          (∀ v, ContinuousLinearMap.adjoint (slow j) (P j x v) = 0) ∧
          (∀ v, (o x).generator (slow j v + (x.1 : ℂ) • P j x v,
              (x.1 : ℂ) • (slow j (Λ j x v) + fast (R j x v) + (x.1 : ℂ) • Q j x v)) =
            (slow j (g j x v) + (x.1 : ℂ) • P j x (g j x v),
              (x.1 : ℂ) • (slow j (Λ j x (g j x v)) + fast (R j x (g j x v)) +
                (x.1 : ℂ) • Q j x (g j x v))))) ∧
        ∀ x ∈ S, 0 < x.1 → ∃ X : U →L[ℂ] U,
          GraphInvariant (o x).generator X ∧ (∀ u, 0 ≤ (inner ℂ u (X u)).re) ∧
          ∀ j k v,
            ‖ContinuousLinearMap.adjoint (slow j) (X (slow k v)) -
                (if j = k then (x.1 : ℂ) • Λ k (0, x.2) v else 0)‖ ≤ C * x.1 ^ 2 * ‖v‖ ∧
            ‖(x.1 : ℂ) • ContinuousLinearMap.adjoint (slow j) (X.inverse (slow k v)) -
                (if j = k then (Λ k (0, x.2)).inverse v else 0)‖ ≤ C * x.1 * ‖v‖ := by
  intro e
  obtain ⟨b1, e1, hb1, H1⟩ := h1 e
  obtain ⟨b2, e2, -, H2⟩ := h2 e
  set α : ℕ → ℕ := fun j => e j + e1 j + e2 j with hα
  set m := α 0 with hm
  set c0 := max b1 b2 with hc0
  set hh := 2 * c0 + m + 3 with hhh
  set d := max c0 (max (hh + m + 4) (2 * m + 3)) with hd
  refine ⟨d, by omega, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Θ Θ' slow fast o a τ hK hfam
    hΘ' hball
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hsp := hfam.split
  have hsub : Θ' ⊆ Θ := fun θ hθ => hball θ hθ (Metric.mem_ball_self (by positivity))
  have hslow := H1 σ E V F U W G K Θ Θ' slow fast o a τ hK hfam hΘ' hball
  obtain ⟨P, Q, X, g, -, -, hP, hQ, hX, -, hfast⟩ :=
    H2 σ E V F U W G K Θ Θ' slow fast o a τ hK hfam hΘ' hball
  choose Pj Qj Λj Rj gj hPj hQj hΛj hRj hcol using hslow
  -- the common domain
  have hrad : ∀ {p q : ℕ}, p ≤ q → (K ^ q)⁻¹ ≤ (K ^ p)⁻¹ := fun hpq =>
    inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hpq)
  have hdom : ∀ {p q : ℕ}, p ≤ q →
      Ioo (-(K ^ q)⁻¹) (K ^ q)⁻¹ ×ˢ Θ' ⊆ Ioo (-(K ^ p)⁻¹) (K ^ p)⁻¹ ×ˢ Θ' := fun hpq =>
    prod_mono (Ioo_subset_Ioo (neg_le_neg (hrad hpq)) (hrad hpq)) subset_rfl
  set D : Set (ℝ × E) := Ioo (-(K ^ d)⁻¹) (K ^ d)⁻¹ ×ˢ Θ' with hD
  have hDo : IsOpen D := isOpen_Ioo.prod hΘ'
  have hD1 : D ⊆ Ioo (-(K ^ b1)⁻¹) (K ^ b1)⁻¹ ×ˢ Θ' := hdom (by omega)
  have hD2 : D ⊆ Ioo (-(K ^ b2)⁻¹) (K ^ b2)⁻¹ ×ˢ Θ' := hdom (by omega)
  have hD0 : D ⊆ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ :=
    (hdom (p := e 0) (by omega)).trans (prod_mono subset_rfl hsub)
  have hDρ : ∀ x ∈ D, |x.1| ≤ 1 := fun x hx =>
    (abs_lt.2 hx.1).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hK1))
  -- the bounds of the data
  have mono : ∀ {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y} {a : ℕ → ℕ},
      PowerBound D K a f → (∀ j, a j ≤ α j) → PowerBound D K α f := fun hf ha =>
    pb_mono hf hK1 ha
  have le1 : ∀ j, e1 j ≤ α j := fun j => by simp only [hα]; omega
  have le2 : ∀ j, e2 j ≤ α j := fun j => by simp only [hα]; omega
  have bP : PowerBound D K α P := mono (pb_restrict hP hD2) le2
  have bQ : PowerBound D K α Q := mono (pb_restrict hQ hD2) le2
  have bX : PowerBound D K α X := mono (pb_restrict hX hD2) le2
  have bPj : ∀ j, PowerBound D K α (Pj j) := fun j => mono (pb_restrict (hPj j) hD1) le1
  have bQj : ∀ j, PowerBound D K α (Qj j) := fun j => mono (pb_restrict (hQj j) hD1) le1
  have bΛj : ∀ j, PowerBound D K α (Λj j) := fun j => mono (pb_restrict (hΛj j) hD1) le1
  have bRj : ∀ j, PowerBound D K α (Rj j) := fun j => mono (pb_restrict (hRj j) hD1) le1
  have n0 : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y},
      PowerBound D K α f → ∀ x ∈ D, ‖f x‖ ≤ K ^ m := fun hf x hx => by
    simpa only [norm_iteratedFDeriv_zero] using hf.2 0 x hx
  -- constants
  have cslow : ∀ j, PowerBound D K eZ (fun _ : ℝ × E => slow j) := fun j =>
    pb_const _ (norm_slow hsp j)
  have cadj : ∀ j, PowerBound D K eZ (fun _ : ℝ × E => ContinuousLinearMap.adjoint (slow j)) := fun j =>
    pb_const _ (norm_adjoint_slow hsp j)
  have cfast : PowerBound D K eZ (fun _ : ℝ × E => fast) := pb_const _ (norm_fast hsp)
  have cafast : PowerBound D K eZ (fun _ : ℝ × E => ContinuousLinearMap.adjoint fast) :=
    pb_const _ (norm_adjoint_fast hsp)
  have cproj : PowerBound D K eZ (fun _ : ℝ × E => proj fast) := pb_const _ (norm_proj hsp)
  have cone : PowerBound D K eZ (fun _ : ℝ × E => (1 : U →L[ℂ] U)) := pb_const _ norm_id_le
  have bρ := pb_radius (K := K) hDρ
  -- the families
  set Pot : ℝ × E → U →L[ℂ] U := fun x => pot slow fast x.1 (fun j => Pj j x) (P x) with hPot
  set Ham : ℝ × E → U →L[ℂ] U := fun x => ham slow fast x.1 (fun j => Λj j x) (fun j => Rj j x)
    (fun j => Qj j x) (Q x) (X x) with hHam
  set Sc : ℝ × E → U →L[ℂ] U := fun x => scal fast x.1 with hSc
  let Flux : ℝ × E → U →L[ℂ] U := fun x => (Sc x).comp (Ham x)
  have bPot : PowerBound D K (kPot α) Pot :=
    pb_add (pb_add cone (pb_comp bP cafast hDo hK) hDo hK)
      (pb_smul bρ (pb_sum (fun j => pb_comp (bPj j) (cadj j) hDo hK) hDo hK0.le hfam.card_le)
        hDo hK) hDo hK
  have bOne : ∀ j, PowerBound D K (kOne α) (fun x =>
      (Qj j x - (proj fast).comp (Qj j x) + fast.comp (Rj j x) +
        (x.1 : ℂ) • (proj fast).comp (Qj j x)).comp (ContinuousLinearMap.adjoint (slow j))) := fun j =>
    pb_comp (pb_add (pb_add (pb_sub (bQj j) (pb_comp cproj (bQj j) hDo hK) hDo hK)
      (pb_comp cfast (bRj j) hDo hK) hDo hK)
      (pb_smul bρ (pb_comp cproj (bQj j) hDo hK) hDo hK) hDo hK) (cadj j) hDo hK
  have bHam : PowerBound D K (kHam α) Ham :=
    pb_add (pb_add (pb_add
      (pb_sum (fun j => pb_comp (cslow j) (pb_comp (bΛj j) (cadj j) hDo hK) hDo hK) hDo hK0.le
        hfam.card_le)
      (pb_comp cfast (pb_comp bX cafast hDo hK) hDo hK) hDo hK)
      (pb_comp bQ cafast hDo hK) hDo hK)
      (pb_smul bρ (pb_sum bOne hDo hK0.le hfam.card_le) hDo hK) hDo hK
  -- invertibility
  have uPot : ∀ x ∈ D, IsUnit (Pot x) ∧ ‖Ring.inverse (Pot x)‖ ≤ K ^ (m + 2) := by
    intro x hx
    refine isUnit_of_bound _ (by positivity) fun z => ?_
    refine pot_estimate hsp hK hfam.card_le ((abs_lt.2 hx.1).le.trans (hrad (by omega)))
      (fun j => n0 (bPj j) x hx) (n0 bP x hx) (fun f => ((hfast x (hD2 hx)).2.1 f).1) z
  have uHam : ∀ x ∈ D, IsUnit (Ham x) ∧ ‖Ring.inverse (Ham x)‖ ≤ K ^ (hh + 1) := by
    intro x hx
    refine isUnit_of_bound _ (by positivity) fun z => ?_
    refine ham_estimate hsp hK hfam.card_le (c := c0)
      ((abs_lt.2 hx.1).le.trans (hrad (by omega)))
      (fun j => n0 (bRj j) x hx) (fun j => n0 (bQj j) x hx) (n0 bQ x hx)
      (fun f => ((hfast x (hD2 hx)).2.1 f).2) (fun j v => ?_) (fun f => ?_) z
    · refine le_trans ?_ ((hcol j x (hD1 hx)).1 v)
      gcongr
      omega
    · refine le_trans ?_ ((hfast x (hD2 hx)).1 f)
      gcongr
      omega
  let F₁ := fun x => (Ham x).comp (Ring.inverse (Pot x))
  let F₂ := fun x => (Pot x).comp (Ring.inverse (Ham x))
  let k₁ := eC (kHam α) (eI (kPot α) (m + 2))
  let k₂ := eC (kPot α) (eI (kHam α) (hh + 1))
  have b₁ : PowerBound D K k₁ F₁ := pb_comp bHam
    (pb_inverse bPot hDo hK (fun x hx => (uPot x hx).1) (fun x hx => (uPot x hx).2)) hDo hK
  have b₂ : PowerBound D K k₂ F₂ := pb_comp bPot
    (pb_inverse bHam hDo hK (fun x hx => (uHam x hx).1) (fun x hx => (uHam x hx).2)) hDo hK
  have uΛ (j : σ) (x : ℝ × E) (hx : x ∈ D) : IsUnit (Λj j x) :=
    (isUnit_of_bound _ (pow_pos hK0 b1).le fun v =>
      norm_le_of_coercive (pow_pos hK0 b1) ((hcol j x (hD1 hx)).1 v)).1
  let C := K ^ k₁ 1 + K ^ k₂ 1
  have hC : 0 < C := by positivity
  refine ⟨Pj, Qj, Λj, Rj, gj, C, hC, ?_, ?_, ?_⟩
  · exact fun j => ⟨(bPj j).1.continuousOn, (bQj j).1.continuousOn,
      (bΛj j).1.continuousOn, (bRj j).1.continuousOn⟩
  · intro j x hx
    have h := hcol j x (hD1 hx)
    exact ⟨fun v => le_trans (by positivity) (h.1 v), uΛ j x hx, h.2.1, h.2.2.1⟩
  intro x hx hρ
  let XX := fun x => (Flux x).comp (Ring.inverse (Pot x))
  have hXX : ∀ x, XX x = (Flux x).comp (Ring.inverse (Pot x)) := fun _ => rfl
  have cancel : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      {T : Y →L[ℂ] Y}, IsUnit T →
      (∀ u, T (Ring.inverse T u) = u) ∧ ∀ u, Ring.inverse T (T u) = u := by
    intro Y _ _ T hT
    refine ⟨fun u => ?_, fun u => ?_⟩
    · have := DFunLike.congr_fun (Ring.mul_inverse_cancel T hT) u
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
    · have := DFunLike.congr_fun (Ring.inverse_mul_cancel T hT) u
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
  have hPu := (uPot x hx).1
  -- Column invariance and decay give the forward graph.
  have hρc : (x.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  set Si : U →L[ℂ] U := (x.1 : ℂ)⁻¹ • (1 - proj fast) + proj fast with hSi
  have hpp : ∀ u, proj fast (proj fast u) = proj fast u := proj_proj hsp
  have s1 : (Sc x).comp Si = 1 := by
    ext u
    simp only [hSc, hSi, comp_apply, scal_apply, add_apply, smul_apply, sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hpp, sub_self, smul_zero, zero_add,
      add_sub_cancel_right]
    rw [inv_smul_smul₀ hρc, sub_add_cancel]
  have s2 : Si.comp (Sc x) = 1 := by
    ext u
    simp only [hSc, hSi, comp_apply, scal_apply, add_apply, smul_apply, sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hpp, sub_self, smul_zero, zero_add,
      add_sub_cancel_right]
    rw [smul_inv_smul₀ hρc, sub_add_cancel]
  let uS : (U →L[ℂ] U)ˣ := ⟨Sc x, Si, s1, s2⟩
  have hFu : IsUnit (Flux x) := (show IsUnit (Sc x) from uS.isUnit).mul (uHam x hx).1
  have hFi : Ring.inverse (Flux x) = (Ring.inverse (Ham x)).comp Si := by
    obtain ⟨uH, huH⟩ := (uHam x hx).1
    change Ring.inverse ((uS : U →L[ℂ] U) * Ham x) = Ring.inverse (Ham x) * Si
    rw [← huH, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    rfl
  have hXP : ∀ w, XX x (Pot x w) = Flux x w := fun w => by
    simp only [hXX, comp_apply, (cancel hPu).2]
  -- the columns form an invariant space
  let gen := diag slow fast (fun j => gj j x) (g x)
  have hcolumns : ∀ w, (o x).generator (Pot x w, Flux x w) =
      (Pot x (gen w), Flux x (gen w)) := by
    have hslowc : ∀ j v, (o x).generator (Pot x (slow j v), Flux x (slow j v)) =
        (Pot x (gen (slow j v)), Flux x (gen (slow j v))) := by
      intro j v
      have hP' : ∀ v, Pot x (slow j v) = slow j v + (x.1 : ℂ) • Pj j x v := fun v =>
        pot_slow hsp _ _ _ j v
      have hF' : ∀ v, Flux x (slow j v) = (x.1 : ℂ) • (slow j (Λj j x v) + fast (Rj j x v) +
          (x.1 : ℂ) • Qj j x v) := fun v => flux_slow hsp _ _ _ _ _ _ j v
      rw [show gen (slow j v) = slow j (gj j x v) from diag_slow hsp _ _ j v, hP', hF', hP', hF']
      exact (hcol j x (hD1 hx)).2.2.1 v
    have hfastc : ∀ f, (o x).generator (Pot x (fast f), Flux x (fast f)) =
        (Pot x (gen (fast f)), Flux x (gen (fast f))) := by
      intro f
      have hP' : ∀ f, Pot x (fast f) = fast f + P x f := fun f => pot_fast hsp _ _ _ f
      have hF' : ∀ f, Flux x (fast f) = fast (X x f) + (x.1 : ℂ) • Q x f := fun f =>
        flux_fast hsp _ _ _ _ _ _ f ((hfast x (hD2 hx)).2.1 f).2
      rw [show gen (fast f) = fast (g x f) from diag_fast hsp _ _ f, hP', hF', hP', hF']
      exact (hfast x (hD2 hx)).2.2.1 f
    have h : (o x).generator.comp ((Pot x).prod (Flux x)) =
        ((Pot x).prod (Flux x)).comp gen := ext_split hsp hslowc hfastc
    exact fun w => DFunLike.congr_fun h w
  have hdecay : Decays gen := by
    intro w
    have hs : ∀ j v, Filter.Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen) (slow j v))
        Filter.atTop (nhds 0) := by
      intro j v
      have h := ((slow j).continuous.tendsto 0).comp ((hcol j x (hD1 hx)).2.2.2 hρ v)
      rw [map_zero] at h
      exact h.congr fun t => exp_intertwine (gj j x) gen (slow j)
        (fun z => (diag_slow hsp (fun k => gj k x) (g x) j z).symm) t v
    have hf : ∀ f, Filter.Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen) (fast f))
        Filter.atTop (nhds 0) := by
      intro f
      have h := (fast.continuous.tendsto 0).comp ((hfast x (hD2 hx)).2.2.2 f)
      rw [map_zero] at h
      exact h.congr fun t => exp_intertwine (g x) gen fast
        (fun z => (diag_fast hsp (fun k => gj k x) (g x) z).symm) t f
    have h := (tendsto_finsetSum Finset.univ fun j _ => hs j (ContinuousLinearMap.adjoint (slow j) w)).add
      (hf (ContinuousLinearMap.adjoint fast w))
    rw [Finset.sum_const_zero, add_zero] at h
    exact h.congr fun t => by rw [← map_sum, ← map_add, hsp.total]
  let XX' := (Pot x).comp (Ring.inverse (Flux x))
  have hXX' : (XX x).inverse = XX' := by
    refine Ball.inverse_from_pair fun u => ⟨?_, ?_⟩
    · change Pot x (Ring.inverse (Flux x) (XX x u)) = u
      rw [hXX, comp_apply, (cancel hFu).2, (cancel hPu).1]
    · change XX x (Pot x (Ring.inverse (Flux x) u)) = u
      rw [hXP, (cancel hFu).1]
  refine ⟨XX x, ?_, ?_, ?_⟩
  · intro u
    have h := hcolumns (Ring.inverse (Pot x) u)
    rw [(cancel hPu).1] at h
    change ((o x).generator (u, XX x u)).2 = XX x ((o x).generator (u, XX x u)).1
    rw [hXX, comp_apply, h]
    exact (hXP _).symm
  · intro u
    have h := energy_nonneg hK (hfam.layer x (hD0 hx)) (Pot x) (Flux x) gen hcolumns hdecay
      (Ring.inverse (Pot x) u)
    rwa [(cancel hPu).1] at h
  intro j k v
  let z : ℝ × E := (0, x.2)
  have hz : z ∈ D := ⟨⟨neg_lt_zero.mpr (by positivity), by positivity⟩, hx.2⟩
  have hp0 (w : V) : Pot z (slow k w) = slow k w := by
    rw [hPot, pot_slow hsp]
    simp [z]
  have hh0 (w : V) : Ham z (slow k w) = slow k (Λj k z w) := by
    rw [hHam, ham_slow hsp]
    simp [z]
  have hi0 : Ring.inverse (Ham z) (slow k v) =
      slow k (Ring.inverse (Λj k z) v) := by
    have h := hh0 (Ring.inverse (Λj k z) v)
    rw [(cancel (uΛ k z hz)).1] at h
    rw [← h, (cancel (uHam z hz).1).2]
  have hF₁z : F₁ z (slow k v) = slow k (Λj k z v) := by
    change Ham z (Ring.inverse (Pot z) (slow k v)) = _
    rw [← hp0 v, (cancel (uPot z hz).1).2, hh0]
  have hF₂z : F₂ z (slow k v) = slow k ((Λj k z).inverse v) := by
    change Pot z (Ring.inverse (Ham z) (slow k v)) = _
    rw [hi0, hp0, ringInverse_eq_inverse]
  let sj := ContinuousLinearMap.adjoint (slow j)
  have hs' (w : V) : sj (slow k w) = if j = k then w else 0 := by
    by_cases hjk : j = k
    · subst j
      simp [sj, adjoint_slow_slow hsp]
    · simp [sj, hjk, adjoint_slow_of_ne hsp hjk]
  have hSc' (u : U) : sj (Sc x u) = (x.1 : ℂ) • sj u := by
    rw [hSc, scal_apply]
    simp [sj, RegPoleAssembly.proj, adjoint_slow_fast hsp]
  have hSi' : Si (slow k v) = (x.1 : ℂ)⁻¹ • slow k v := by
    simp [hSi, proj_slow hsp]
  have h₁ : sj (XX x (slow k v)) = (x.1 : ℂ) • sj (F₁ x (slow k v)) := by
    change sj (Sc x (Ham x (Ring.inverse (Pot x) (slow k v)))) = _
    rw [hSc']
    rfl
  have h₂ : (x.1 : ℂ) • sj ((XX x).inverse (slow k v)) = sj (F₂ x (slow k v)) := by
    rw [hXX']
    simp only [XX', comp_apply, hFi, hSi', map_smul, smul_inv_smul₀ hρc]
    rfl
  have bound {F : ℝ × E → U →L[ℂ] U} {q : ℕ → ℕ} (hF : PowerBound D K q F) :
      ‖sj (F x (slow k v)) - sj (F z (slow k v))‖ ≤ K ^ q 1 * x.1 * ‖v‖ := by
    have hr := radius_lipschitz (r := (K ^ d)⁻¹) (T := Θ') (f := F)
      (hF.1.differentiableOn (by simp)) hΘ' (hF.2 1) ⟨hρ, hx.1.2⟩ hx.2
    rw [← map_sub, ← sub_apply]
    calc
      _ ≤ ‖(F x - F z) (slow k v)‖ := by
        exact (sj.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_adjoint_slow hsp j))
      _ ≤ ‖F x - F z‖ * ‖slow k v‖ := (F x - F z).le_opNorm _
      _ ≤ _ := by rw [hsp.slow_norm]; gcongr
  have hdiag₁ : (if j = k then (x.1 : ℂ) • Λj k z v else 0) =
      (x.1 : ℂ) • sj (F₁ z (slow k v)) := by
    rw [hF₁z, hs']
    split_ifs <;> simp
  constructor
  · change ‖sj (XX x (slow k v)) - (if j = k then (x.1 : ℂ) • Λj k z v else 0)‖ ≤ _
    rw [h₁, hdiag₁, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    calc
      _ ≤ x.1 * (K ^ k₁ 1 * x.1 * ‖v‖) := by gcongr; exact bound b₁
      _ = K ^ k₁ 1 * x.1 ^ 2 * ‖v‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · change ‖(x.1 : ℂ) • sj ((XX x).inverse (slow k v)) -
      (if j = k then (Λj k z).inverse v else 0)‖ ≤ _
    rw [h₂, ← hs', ← hF₂z]
    exact (bound b₂).trans (by gcongr; exact le_add_of_nonneg_left (by positivity))

end BoundaryLayers.RegSlowBlock
