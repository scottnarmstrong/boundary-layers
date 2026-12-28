/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowBlock.Assembly
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
public import BoundaryLayers.Proofs.Regularity.SlowBlock.PoleLimit
public import BoundaryLayers.Proofs.Regularity.FastColumns.Assembly
import all BoundaryLayers.Proofs.Regularity.PoleAssembly.Tools

/-! Expansion of the two slow blocks at a rational direction. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers

open Ball RegSlowBlock

private theorem inverse_slow_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Y : V →L[ℂ] V) (hY : IsUnit Y) {p : ℂ} (hp : p ≠ 0) :
    ((p • Y : V →L[ℂ] V)).inverse = p⁻¹ • Y.inverse := by
  have h₁ v : Y (Y.inverse v) = v := by
    simpa only [mul_apply_eq_comp, ringInverse_eq_inverse, one_apply_eq_self] using
      DFunLike.congr_fun (Ring.mul_inverse_cancel Y hY) v
  have h₂ v : Y.inverse (Y v) = v := by
    simpa only [mul_apply_eq_comp, ringInverse_eq_inverse, one_apply_eq_self] using
      DFunLike.congr_fun (Ring.inverse_mul_cancel Y hY) v
  refine inverse_from_pair fun v => ⟨?_, ?_⟩
  · simp only [smul_apply, map_smul, h₂, smul_inv_smul₀ hp]
  · simp only [smul_apply, map_smul, h₁, inv_smul_smul₀ hp]

private def slowBlockAt {D m R : ℕ}
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m)
    (ω : Point (D + 1)) (r C : ℝ) (n : Point (D + 1)) (S : Finset (PhaseMode (D + 1))) : Prop :=
  let X := forwardGraph (ballOps L R S n).generator
  ∀ c ∈ slowIndices R k, ∀ c' ∈ slowIndices R k, ∀ v w : PhaseVec (Fin m),
    ‖inner ℂ (arrayRestrict S _ (lp.single 2 (c • k) v)) (X (arrayRestrict S _ (lp.single 2 (c' • k) w))) -
        (if c = c' then (r * ‖phaseFreq (c • k)‖ : ℂ) *
          inner ℂ v (symbol (T c) (direction k) (slowFreq c ω) w) else 0)‖ ≤ C * r ^ 2 * ‖v‖ * ‖w‖ ∧
    ‖(r : ℂ) * inner ℂ (arrayRestrict S _ (lp.single 2 (c • k) v))
          (X.inverse (arrayRestrict S _ (lp.single 2 (c' • k) w))) -
        (if c = c' then (‖phaseFreq (c • k)‖ : ℂ)⁻¹ *
          inner ℂ v ((symbol (T c) (direction k) (slowFreq c ω)).inverse w) else 0)‖ ≤
      C * r * ‖v‖ * ‖w‖

public theorem RegSlowBlock.of_inputs (h1 : RegSlowColumns.Stmt) (h2 : RegFastColumns.Stmt)
    (h3 : RegSymbol.Stmt) : RegSlowBlock.Stmt := by
  classical
  intro D m R ell M L k T _ hell hL hk hkR hT
  let ν := direction k
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  have hν0 : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; norm_num at hν
  obtain ⟨e, he, hframe⟩ := exists_frame hν0
  have hR : 1 ≤ R := by exact_mod_cast (lattice_norm_ge hk.1).trans hkR
  let J := nonzeroModes (D + 1) R
  let B := modeBall (D + 1) R
  let F := activeModes R ν
  let V := PhaseVec (Fin m)
  let K := max (128 * (R : ℝ) ^ 2) (max (B.card : ℝ) (max M ell⁻¹))
  have hK0 : 128 * (R : ℝ) ^ 2 ≤ K := le_max_left _ _
  have hK8 : 8 ≤ K := (RegSlowBlock.base_size hR hK0).1
  have hK : 2 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hKM : M ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKell : K⁻¹ ≤ ell := inv_le_of_inv_le₀ hell
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hKcard : (B.card : ℝ) ≤ K := le_max_of_le_right (le_max_left _ _)
  obtain ⟨q, hq, hcap⟩ := cap_family (D := D) (m := m)
  obtain ⟨d, hqd, hass⟩ := RegSlowBlock.assembly h1 h2 q
  let n := fun x : ℝ × Point D => capPoint ν e (x.1 • x.2)
  let o := poleLayer L R ν e
  let slow := fun j : slowModes R ν => (Ball.oneMode J j.val : V →L[ℂ] ModeArray J V)
  let fast := (includeArray F J : ModeArray F V →L[ℂ] ModeArray J V)
  let S := Ioo (-(K ^ d)⁻¹) (K ^ d)⁻¹ ×ˢ narrowAngles D
  have hS : IsOpen S := isOpen_Ioo.prod narrowAngles_open
  have hfam := hcap L R k e K ell M hR hk.1 hkR he hK0 hKcard hKM hKell hL
  have hKr : ∀ {t : ℕ}, 1 ≤ t → (K ^ t)⁻¹ ≤ K⁻¹ :=
    fun ht => inv_anti₀ hKpos (le_self_pow₀ (by linarith) (by omega))
  have hbuf (θ : Point D) (hθ : θ ∈ narrowAngles D) :
      Metric.ball θ (K ^ q 0)⁻¹ ⊆ wideAngles D :=
    angles_buffer ((hKr hq).trans
      ((inv_anti₀ (by norm_num : (0 : ℝ) < 8) hK8).trans (by norm_num))) hθ
  obtain ⟨P, Q, Λ, A, g, C, hC, hcont, hcol, hest⟩ :=
    hass (slowModes R ν) (Point D) V (ModeArray F V) (ModeArray J V) (ModeArray B V)
      (ModeArray B (PhaseGrad (D + 1) m)) K (wideAngles D) (narrowAngles D) slow fast o
      (fun j x => phaseA (n x) j.val) (fun j => poleTau R ν e j.val)
      hK hfam narrowAngles_open hbuf
  let C' := max C (2 * K ^ d)
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨C', hC', ?_⟩
  intro ω hω hνω r hr hsmall
  obtain ⟨θ, hθω⟩ := hframe ω hνω
  have hθ : ‖θ‖ = 1 := by rw [← e.norm_map, hθω, hω]
  have hθn : θ ∈ narrowAngles D := by change 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2; rw [hθ]; norm_num
  let x := (r, θ)
  let z := ((0 : ℝ), θ)
  have hradius : r < (K ^ d)⁻¹ := hsmall.trans_lt
    ((inv_anti₀ (by positivity) (le_max_right C (2 * K ^ d))).trans_lt
      (inv_strictAnti₀ (by positivity) (by nlinarith [pow_pos hKpos d])))
  have hx : x ∈ S := ⟨⟨(neg_lt_zero.mpr (by positivity)).trans hr, hradius⟩, hθn⟩
  have hz : z ∈ S := ⟨⟨neg_lt_zero.mpr (by positivity), by positivity⟩, hθn⟩
  have hact : activeModes R (n x) = J :=
    RegSlowBlock.active hk.1 hkR he hR hK0 (hKr (hq.trans hqd))
      ⟨hx.1, narrow_subset_wide hx.2⟩ hr
  have hnear : nearPoint ν ω r = n x := by
    change nearPoint ν ω r = capPoint ν e (r • θ)
    rw [cap_near ν e hθ, hθω]
  have hn : ‖n x‖ = 1 := cap_norm hν he
    (cap_input_small ((hKr (hq.trans hqd)).trans
      (by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) hK8))
      ⟨hx.1, narrow_subset_wide hx.2⟩)
  obtain ⟨X, hX, henergy, hentries⟩ := hest x hx hr
  have hgraph : forwardGraph (ballOps L R J (n x)).generator = X :=
    forwardGraph_eq_ball L hL hell hn (nonzeroModes_subset _ _)
      (fun j hj => (Finset.mem_filter.mp (hact.symm ▸ hj : j ∈ activeModes R (n x))).2) hX henergy
  let sIdx := fun c (hc : c ∈ slowIndices R k) =>
    (⟨c • k, (slow_mode_data hk.1 hc).1⟩ : slowModes R ν)
  have hsEq {c c' : ℤ} (hc : c ∈ slowIndices R k) (hc' : c' ∈ slowIndices R k) :
      sIdx c hc = sIdx c' hc' ↔ c = c' := by
    refine ⟨fun h => smul_mode_injective hk.1 (congrArg Subtype.val h), ?_⟩
    intro h
    subst c'
    rfl
  have hslice : ContinuousAt (fun t : ℝ => (t, θ)) 0 := by fun_prop
  have hstay : ∀ᶠ t : ℝ in 𝓝 0, (t, θ) ∈ S := hslice (hS.mem_nhds hz)
  have hcenter (c : ℤ) (hc : c ∈ slowIndices R k) :
      Λ (sIdx c hc) z = (‖phaseFreq (c • k)‖ : ℂ) • symbol (T c) ν (slowFreq c ω) := by
    let j := sIdx c hc
    let H := fun r : ℝ => (slow j).comp (Λ j (r, θ)) + fast.comp (A j (r, θ)) + (r : ℂ) • Q j (r, θ)
    obtain ⟨hb, hνb⟩ := slow_direction ((Finset.mem_filter.mp hc).2.1) hω hνω
    have hb0 : slowFreq c ω ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
    have cP := ((hcont j).1.continuousAt (hS.mem_nhds hz)).comp_of_eq hslice rfl
    have cQ : ContinuousAt (fun r : ℝ => Q j (r, θ)) 0 :=
      ((hcont j).2.1.continuousAt (hS.mem_nhds hz)).comp_of_eq hslice rfl
    have cΛ : ContinuousAt (fun r : ℝ => Λ j (r, θ)) 0 :=
      ((hcont j).2.2.1.continuousAt (hS.mem_nhds hz)).comp_of_eq hslice rfl
    have cA : ContinuousAt (fun r : ℝ => A j (r, θ)) 0 :=
      ((hcont j).2.2.2.continuousAt (hS.mem_nhds hz)).comp_of_eq hslice rfl
    have cr : ContinuousAt (fun r : ℝ => (r : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have cH : ContinuousAt H 0 :=
      ((continuousAt_const.clm_comp cΛ).add (continuousAt_const.clm_comp cA)).add (cr.smul cQ)
    refine cap_column_symbol hL hell hK hν hb0 hνb (slow_mode_data hk.1 hc).2.2
      (narrow_subset_wide hθn) j hfam (hT c hc) ?_ (fun t => P j (t, θ)) H
      (fun t => g j (t, θ)) (Λ j z) cP cH (hcol j z hz).1 ?_ ?_
    · rw [← hθω]
      exact slow_normalization hk.1 hc θ
    · intro v
      change ContinuousLinearMap.adjoint (slow j) (H 0 v) = Λ j z v
      have hsp : PoleSplit slow fast := hfam.split
      simp only [H, add_apply, comp_apply, map_add, Complex.ofReal_zero, zero_smul,
        add_zero, ← show z = ((0 : ℝ), θ) from rfl,
        RegPoleAssembly.adjoint_slow_slow hsp, RegPoleAssembly.adjoint_slow_fast hsp]
    · filter_upwards [hstay.filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨(hcol j (t, θ) ht).2.2.1, (hcol j (t, θ) ht).2.2.2⟩
  have hcenterInv (c : ℤ) (hc : c ∈ slowIndices R k) :
      (Λ (sIdx c hc) z).inverse = (‖phaseFreq (c • k)‖ : ℂ)⁻¹ •
        (symbol (T c) ν (slowFreq c ω)).inverse := by
    have hTc := shifted_accretive hL hell.le (Finset.mem_filter.mp hc).2.2 (hT c hc)
    obtain ⟨hb, hνb⟩ := slow_direction ((Finset.mem_filter.mp hc).2.1) hω hνω
    obtain ⟨a, ha, ha'⟩ := h3 (D + 1) m ell ‖T c‖ hell
    have hc' := (ha' (T c) ν (slowFreq c ω) hTc hν hb hνb).2.1
    have hu : IsUnit (symbol (T c) ν (slowFreq c ω)) :=
      (RegPoleAssembly.isUnit_of_bound _ (inv_nonneg.mpr ha.le) fun v => by
        have h := RegPoleAssembly.norm_le_of_coercive (inv_pos.mpr ha) (by simpa using hc' v)
        exact h).1
    rw [hcenter c hc]
    exact inverse_slow_scale _ hu (Complex.ofReal_ne_zero.mpr (slow_mode_data hk.1 hc).2.2.ne')
  change slowBlockAt L k T ω r C' (nearPoint ν ω r) (activeModes R (nearPoint ν ω r))
  rw [hnear, hact]
  unfold slowBlockAt
  dsimp only
  rw [hgraph]
  intro c hc c' hc' v w
  let j := sIdx c hc
  let l := sIdx c' hc'
  change ‖inner ℂ (slow j v) (X (slow l w)) - _‖ ≤ _ ∧
    ‖(r : ℂ) * inner ℂ (slow j v) (X.inverse (slow l w)) - _‖ ≤ _
  obtain ⟨hfirst, hsecond⟩ := hentries j l w
  have hjl : j = l ↔ c = c' := hsEq hc hc'
  have hlΛ : Λ l z = (‖phaseFreq (c' • k)‖ : ℂ) • symbol (T c') ν (slowFreq c' ω) :=
    hcenter c' hc'
  have hlΛ' : (Λ l z).inverse = (‖phaseFreq (c' • k)‖ : ℂ)⁻¹ •
      (symbol (T c') ν (slowFreq c' ω)).inverse := hcenterInv c' hc'
  simp only [show x.1 = r from rfl, show ((0 : ℝ), x.2) = z from rfl, hjl, hlΛ] at hfirst
  simp only [show x.1 = r from rfl, show ((0 : ℝ), x.2) = z from rfl, hjl, hlΛ'] at hsecond
  have hp₁ : inner ℂ (slow j v) (X (slow l w)) =
      inner ℂ v (ContinuousLinearMap.adjoint (slow j) (X (slow l w))) :=
    (adjoint_inner_right _ _ _).symm
  have hp₂ : (r : ℂ) * inner ℂ (slow j v) (X.inverse (slow l w)) =
      inner ℂ v ((r : ℂ) • ContinuousLinearMap.adjoint (slow j) (X.inverse (slow l w))) := by
    rw [inner_smul_right, adjoint_inner_right]
  rw [hp₁, hp₂]
  have hbound (u u' : V) (a : ℝ) (h : ‖u - u'‖ ≤ a * ‖w‖) :
      ‖inner ℂ v u - inner ℂ v u'‖ ≤ a * ‖v‖ * ‖w‖ := by
    rw [← inner_sub_right]
    calc
      _ ≤ ‖v‖ * ‖u - u'‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (a * ‖w‖) := by gcongr
      _ = _ := by ring
  have hh₁ := hbound _ _ _ hfirst
  have hh₂ := hbound _ _ _ hsecond
  have hCLe : C ≤ C' := le_max_left _ _
  have hb₁ : C * r ^ 2 * ‖v‖ * ‖w‖ ≤ C' * r ^ 2 * ‖v‖ * ‖w‖ := by gcongr
  have hb₂ : C * r * ‖v‖ * ‖w‖ ≤ C' * r * ‖v‖ * ‖w‖ := by gcongr
  by_cases h : c = c'
  · subst c'
    simp only [ite_true, smul_apply, smul_smul, inner_smul_right] at hh₁ hh₂ ⊢
    exact ⟨hh₁.trans hb₁, hh₂.trans hb₂⟩
  · simp only [ite_eq_right h, inner_zero_right] at hh₁ hh₂ ⊢
    exact ⟨hh₁.trans hb₁, hh₂.trans hb₂⟩

end BoundaryLayers
