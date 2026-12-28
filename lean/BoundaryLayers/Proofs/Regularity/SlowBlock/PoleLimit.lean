/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowBlock.Center
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Limit
public import BoundaryLayers.Proofs.Regularity.PoleAssembly.Algebra

/-! The scaled slow flux at the center of a cap. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.RegSlowBlock

open Ball

variable {D m R : ℕ} {ν b : Point (D + 1)} {θ : Point D}
  {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
  {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
  {T : PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
  {ell M K p : ℝ} {q : ℕ → ℕ} {Θ : Set (Point D)}

public theorem cap_column_symbol
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hK : 2 ≤ K) (hν : ‖ν‖ = 1)
    (hb : b ≠ 0) (hνb : inner ℝ ν b = 0) (hp : 0 < p) (hθ : θ ∈ Θ)
    (j : slowModes R ν)
    (hfam : PoleFamily K q Θ
      (fun i : slowModes R ν =>
        (Ball.oneMode (nonzeroModes (D + 1) R) i.val :
          PhaseVec (Fin m) →L[ℂ] ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m))))
      (includeArray (activeModes R ν) (nonzeroModes (D + 1) R)) (poleLayer L R ν e)
      (fun i x => phaseA (capPoint ν e (x.1 • x.2)) i.val) (fun i => poleTau R ν e i.val))
    (hT : ShiftedTensor L R j.val T)
    (hfreq : phaseA ν j.val • slowVector ν e (0, θ) = p • b)
    (P H : ℝ → PhaseVec (Fin m) →L[ℂ] ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m)))
    (g : ℝ → PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (Λ : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (hP : ContinuousAt P 0) (hH : ContinuousAt H 0)
    (hΛ : ∀ v, 0 ≤ (inner ℂ v (Λ v)).re)
    (hH0 : ∀ v, ContinuousLinearMap.adjoint (Ball.oneMode (nonzeroModes (D + 1) R) j.val) (H 0 v) = Λ v)
    (hcol : ∀ᶠ r in 𝓝[>] (0 : ℝ), let o := poleLayer L R ν e (r, θ)
      let s := Ball.oneMode (nonzeroModes (D + 1) R) j.val
      (∀ v, ContinuousLinearMap.adjoint s (P r v) = 0) ∧
      ∀ v, o.generator (s v + (r : ℂ) • P r v, (r : ℂ) • H r v) =
        (s (g r v) + (r : ℂ) • P r (g r v), (r : ℂ) • H r (g r v))) :
    Λ = (p : ℂ) • symbol T ν b := by
  classical
  let J := nonzeroModes (D + 1) R
  let B := modeBall (D + 1) R
  let s : PhaseVec (Fin m) →L[ℂ] ModeArray J (PhaseVec (Fin m)) := Ball.oneMode J j.val
  let o := fun r : ℝ => poleLayer L R ν e (r, θ)
  let a := fun r : ℝ => Complex.I * (phaseA (capPoint ν e (r • θ)) j.val : ℂ)
  let τ := fun r : ℝ => poleTau (m := m) R ν e j.val (r, θ)
  let S := Ioo (-(K ^ q 0)⁻¹) (K ^ q 0)⁻¹ ×ˢ Θ
  have hS : IsOpen S := isOpen_Ioo.prod hfam.isOpen
  have hz : ((0 : ℝ), θ) ∈ S := ⟨⟨neg_lt_zero.mpr (by positivity), by positivity⟩, hθ⟩
  have hslice : ContinuousAt (fun r : ℝ => (r, θ)) 0 := by fun_prop
  have hstay : ∀ᶠ r : ℝ in 𝓝 0, (r, θ) ∈ S := hslice (hS.mem_nhds hz)
  have hfields {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × Point D → Y}
      (h : PowerBound S K q f) : ContinuousAt (fun r : ℝ => f (r, θ)) 0 :=
    (h.1.continuousOn.continuousAt (hS.mem_nhds hz)).comp_of_eq hslice rfl
  have ha : ContinuousAt a 0 := by
    have hh := hfields (hfam.a_bound j)
    dsimp only [a]
    fun_prop
  have hjJ : j.val ∈ J := slowModes_subset _ _ j.2
  have hJB : J ⊆ B := nonzeroModes_subset _ _
  have hjB := hJB hjJ
  have ho0 : o 0 = ballOps L R J ν := by simp [o, poleLayer, cap_zero, J]
  have ha0 : a 0 = Complex.I * (phaseA ν j.val : ℂ) := by simp [a, cap_zero]
  have hτ0 : τ 0 = (Ball.oneMode B j.val).comp (Complex.I • normalMap (p • b)) := by
    change (Ball.oneMode B j.val).comp
      (Complex.I • normalMap (phaseA ν j.val • slowVector ν e (0, θ))) = _
    rw [hfreq]
  have hα : phaseA ν j.val ≠ 0 := by
    intro h
    rw [h, zero_smul] at hfreq
    exact (smul_ne_zero hp.ne' hb) hfreq.symm
  have hf : phaseFreq j.val = phaseA ν j.val • ν :=
    sub_eq_zero.mp (mem_slowModes.mp j.2).2
  refine center_symbol hL hell hν hjB hT hf hα hb hνb hp Λ hΛ fun v => ?_
  have hcol' : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ u, ContinuousLinearMap.adjoint s (P r u) = 0) ∧
      (∀ u, (o r).phase (s u) = a r • s u) ∧
      (∀ u, ContinuousLinearMap.adjoint s ((o r).phase u) = a r • ContinuousLinearMap.adjoint s u) ∧
      (o r).tangent.comp s = (r : ℂ) • τ r ∧
      ∀ u, (o r).generator (s u + (r : ℂ) • P r u, (r : ℂ) • H r u) =
        (s (g r u) + (r : ℂ) • P r (g r u), (r : ℂ) • H r (g r u)) := by
    filter_upwards [hcol, hstay.filter_mono nhdsWithin_le_nhds] with r hr hmem
    refine ⟨hr.1, hfam.phase_slow _ hmem j, fun u => phase_project_row hjJ u, ?_, hr.2⟩
    exact ContinuousLinearMap.ext fun u => hfam.tangent_slow _ hmem j u
  obtain ⟨W, hn, hu, hq, hτq⟩ := column_limit o s P H τ a g K hK (hfam.layer _ hz)
    (hfields hfam.normal_bound) (hfields hfam.tangent_bound) (hfields hfam.phase_bound)
    (hfields hfam.embed_bound) (hfields hfam.coeff_bound)
    hP hH (hfields (hfam.τ_bound j)) ha (RegPoleAssembly.adjoint_slow_slow hfam.split j) hcol' v
  let E := τ 0 v + (o 0).tangent (P 0 v) - (o 0).normal W
  let Q := BallLimit.coeffB L B E
  change ContinuousLinearMap.adjoint (o 0).normal ((o 0).coeff E) = (o 0).embed (H 0 v) at hn
  change (o 0).phase (P 0 v) - a 0 • P 0 v + ContinuousLinearMap.adjoint (o 0).embed W =
    s (ContinuousLinearMap.adjoint s (ContinuousLinearMap.adjoint (o 0).embed W)) at hu
  change (o 0).phase (H 0 v) - a 0 • H 0 v - ContinuousLinearMap.adjoint (o 0).tangent ((o 0).coeff E) = 0 at hq
  change -(ContinuousLinearMap.adjoint (τ 0) ((o 0).coeff E)) =
    ContinuousLinearMap.adjoint s (H 0 (ContinuousLinearMap.adjoint s (ContinuousLinearMap.adjoint (o 0).embed W)))
        at hτq
  rw [ho0] at hn hu hq hτq
  rw [ha0] at hu hq
  refine ⟨P 0 v, H 0 v, W, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [E]
    rw [ho0, hτ0, comp_apply, smul_apply]
    change Ball.oneMode B j.val (Complex.I • normalMap (p • b) v) k +
      (ballOps L R J ν).tangent (P 0 v) k - phaseNormal ν (W k) =
      (if k.val = j.val then Complex.I • phaseNormal (p • b) v else
        Complex.I • phaseNormal (project ν (phaseFreq k.val)) (arrayExtend J _ (P 0 v) k.val)) -
        phaseNormal ν (W k)
    rw [oneMode_apply, Ball.tangent_apply]
    by_cases hk : k.val = j.val
    · have hzero : project ν (phaseFreq k.val) = 0 := hk.symm ▸ (mem_slowModes.mp j.2).2
      rw [ite_eq_left hk, dite_eq_left (hk.symm ▸ hjJ), hzero]
      have hzN (u : PhaseVec (Fin m)) : normalMap (0 : Point (D + 1)) u = 0 :=
        BallLimit.phaseNormal_zero_left u
      simp only [ite_eq_left hk, hzN, smul_zero, add_zero]
      rfl
    · simp only [ite_eq_right hk, zero_add]
      by_cases hkJ : k.val ∈ J
      · rw [dite_eq_left hkJ, BallLimit.extend_of_mem _ _ hkJ]
        rfl
      · rw [dite_eq_right hkJ, BallLimit.extend_of_notMem _ _ hkJ]
        simp [show phaseNormal (project ν (phaseFreq k.val)) (0 : PhaseVec (Fin m)) = 0
          from (normalMap _).map_zero]
  · intro k
    have h := congrArg (fun x : ModeArray B (PhaseVec (Fin m)) => x k) hn
    rw [normal_adjoint_row, embed_row] at h
    exact h
  · intro k hk hk0
    have hkJ : k.val ∈ J := mem_nonzeroModes.mpr ⟨hk0, modeBall_mem.mp k.2⟩
    let i : J := ⟨k.val, hkJ⟩
    have h := congrArg (fun x : ModeArray J (PhaseVec (Fin m)) => x i) hu
    change (ballOps L R J ν).phase (P 0 v) i - (Complex.I * (phaseA ν j.val : ℂ)) • P 0 v i +
      ContinuousLinearMap.adjoint (ballOps L R J ν).embed W i =
        s (ContinuousLinearMap.adjoint s (ContinuousLinearMap.adjoint (ballOps L R J ν).embed W)) i at h
    rw [phase_apply, embed_adjoint_row hJB, show s _ i = 0 from ?_] at h
    · change W k = (Complex.I * ((phaseA ν j.val - phaseA ν k.val : ℝ) : ℂ)) •
        arrayExtend J _ (P 0 v) k.val
      rw [BallLimit.extend_of_mem _ _ hkJ, Complex.ofReal_sub, mul_sub, sub_smul]
      let A := (Complex.I * (phaseA ν i.val : ℂ)) • P 0 v i
      let B' := (Complex.I * (phaseA ν j.val : ℂ)) • P 0 v i
      change A - B' + W k = 0 at h
      change W k = B' - A
      calc
        _ = (A - B' + W k) + (B' - A) := by abel
        _ = _ := by rw [h, zero_add]
    · rw [oneMode_apply, ite_eq_right hk]
  · intro k hk0
    have hkJ : k.val ∈ J := mem_nonzeroModes.mpr ⟨hk0, modeBall_mem.mp k.2⟩
    let i : J := ⟨k.val, hkJ⟩
    have h := congrArg (fun x : ModeArray J (PhaseVec (Fin m)) => x i) hq
    change (ballOps L R J ν).phase (H 0 v) i - (Complex.I * (phaseA ν j.val : ℂ)) • H 0 v i -
      ContinuousLinearMap.adjoint (ballOps L R J ν).tangent Q i = 0 at h
    rw [phase_apply, tangent_adjoint_row hJB, sub_neg_eq_add] at h
    change Complex.I • phaseContract (project ν (phaseFreq k.val)) (Q k) =
      (Complex.I * ((phaseA ν j.val - phaseA ν k.val : ℝ) : ℂ)) • arrayExtend J _ (H 0 v) k.val
    rw [BallLimit.extend_of_mem _ _ hkJ, Complex.ofReal_sub, mul_sub, sub_smul]
    let A := (Complex.I * (phaseA ν i.val : ℂ)) • H 0 v i
    let B' := (Complex.I * (phaseA ν j.val : ℂ)) • H 0 v i
    let J' := Complex.I • phaseContract (project ν (phaseFreq k.val)) (Q k)
    change A - B' + J' = 0 at h
    change J' = B' - A
    calc
      _ = (A - B' + J') + (B' - A) := by abel
      _ = _ := by rw [h, zero_add]
  · change arrayExtend J _ (H 0 v) j.val = Λ v
    exact (oneMode_adjoint_apply j.val (H 0 v)).symm.trans (hH0 v)
  · rw [hH0, oneMode_adjoint_apply, BallLimit.extend_of_mem _ _ hjJ, embed_adjoint_row hJB] at hτq
    change -(ContinuousLinearMap.adjoint (τ 0) Q) = Λ (W ⟨j.val, hjB⟩) at hτq
    rw [hτ0, adjoint_comp, comp_apply, oneMode_adjoint_apply, BallLimit.extend_of_mem _ _ hjB,
      map_smulₛₗ, Complex.conj_I, smul_apply, neg_smul, neg_neg, BallLimit.adjoint_normalMap] at hτq
    exact hτq

end BoundaryLayers.RegSlowBlock
