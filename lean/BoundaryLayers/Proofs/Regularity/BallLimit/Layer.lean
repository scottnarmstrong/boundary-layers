/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! The layer with finitely many modes: its forward graph exists and is invertible, and the
solutions which start on the graph give decaying solutions mode by mode. -/

open Set Filter NormedSpace
open ContinuousLinearMap (adjoint_comp adjoint_adjoint)
open scoped BigOperators Topology

noncomputable section

namespace BoundaryLayers.BallLimit

variable {d m : ℕ} {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
  {R : ℕ} {n : Point d}

/-- The compression of the coefficient to the modes `T`. -/
public abbrev coeffB (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (T : Finset (PhaseMode d)) : ModeArray T (PhaseGrad d m) →L[ℂ] ModeArray T (PhaseGrad d m) :=
  (arrayRestrict _ _).comp (L.comp (arrayExtend _ _))

public theorem coeffB_apply (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (T : Finset (PhaseMode d)) (x : ModeArray T (PhaseGrad d m)) (k : T) :
    coeffB L T x k = L (arrayExtend T _ x) k.1 :=
  restrict_apply _ _ _

public theorem coeffB_norm {M : ℝ} (hL : ‖L‖ ≤ M) (T : Finset (PhaseMode d))
    (x : ModeArray T (PhaseGrad d m)) : ‖coeffB L T x‖ ≤ M * ‖x‖ := by
  refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_restrict_le T) _).trans ?_
  rw [one_mul, ← norm_extend T x]
  exact L.le_of_opNorm_le hL _

public theorem coeffB_accretive {ell : ℝ}
    (hL : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re) (T : Finset (PhaseMode d))
    (x : ModeArray T (PhaseGrad d m)) : ell * ‖x‖ ^ 2 ≤ (inner ℂ x (coeffB L T x)).re := by
  have h : inner ℂ x (coeffB L T x) =
      inner ℂ (arrayExtend T _ x) (L (arrayExtend T _ x)) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [h, ← norm_extend T x]
  exact hL _

public theorem active_sub (R : ℕ) (n : Point d) : activeModes R n ⊆ modeBall d R := by
  classical
  exact Finset.filter_subset _ _

public theorem mem_active {k : PhaseMode d} : k ∈ activeModes R n ↔
    k ∈ modeBall d R ∧ freq n k ≠ 0 := by
  classical
  exact Finset.mem_filter

public theorem notMem_active {k : PhaseMode d} (hk : k ∈ modeBall d R) (h : k ∉ activeModes R n) :
    freq n k = 0 := by
  by_contra h0
  exact h (mem_active.mpr ⟨hk, h0⟩)

/-- The operators of the layer with finitely many modes. -/
public abbrev layer (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ)
    (n : Point d) := ballOps L R (activeModes R n) n

theorem embed_apply (u : ModeArray (activeModes R n) (PhaseVec (Fin m))) (k : modeBall d R) :
    (layer L R n).embed u k = arrayExtend (activeModes R n) _ u k.1 :=
  restrict_apply _ _ _

public theorem tangent_apply (u : ModeArray (activeModes R n) (PhaseVec (Fin m)))
    (k : modeBall d R) :
    (layer L R n).tangent u k =
      Complex.I • phaseNormal (freq n k.1) (arrayExtend (activeModes R n) _ u k.1) := by
  change arrayRestrict (modeBall d R) _ (arrayExtend (activeModes R n) _
    (arrayDiag _ (fun k => Complex.I • normalMap (freq n k)) u)) k = _
  rw [restrict_apply]
  by_cases h : k.1 ∈ activeModes R n
  · rw [extend_of_mem _ _ h, extend_of_mem _ _ h]
    rfl
  · rw [notMem_active k.2 h, phaseNormal_zero_left, smul_zero, extend_of_notMem _ _ h]

theorem normal_apply (w : ModeArray (modeBall d R) (PhaseVec (Fin m))) (k : modeBall d R) :
    (layer L R n).normal w k = phaseNormal n (w k) := rfl

theorem adjoint_normal (g : ModeArray (modeBall d R) (PhaseGrad d m)) (k : modeBall d R) :
    ContinuousLinearMap.adjoint (layer L R n).normal g k = phaseContract n (g k) := by
  change ContinuousLinearMap.adjoint (arrayDiag (modeBall d R) fun _ => normalMap n) g k = _
  rw [adjoint_diag]
  exact adjoint_normalMap n (g k)

theorem adjoint_embed (w : ModeArray (modeBall d R) (PhaseVec (Fin m)))
    (k : activeModes R n) : ContinuousLinearMap.adjoint (layer L R n).embed w k =
      arrayExtend (modeBall d R) _ w k.1 := by
  change ContinuousLinearMap.adjoint ((arrayRestrict (modeBall d R) _).comp
    (arrayExtend (activeModes R n) _)) w k = _
  rw [adjoint_comp, arrayRestrict, adjoint_adjoint]
  exact restrict_apply _ _ _

public theorem adjoint_tangent (g : ModeArray (modeBall d R) (PhaseGrad d m))
    (k : activeModes R n) : ContinuousLinearMap.adjoint (layer L R n).tangent g k =
      -(Complex.I • phaseContract (freq n k.1) (arrayExtend (modeBall d R) _ g k.1)) := by
  change ContinuousLinearMap.adjoint ((arrayRestrict (modeBall d R) _).comp
    ((arrayExtend (activeModes R n) _).comp
      (arrayDiag _ fun k => Complex.I • normalMap (freq n k)))) g k = _
  rw [adjoint_comp, adjoint_comp, arrayRestrict, adjoint_adjoint, adjoint_diag]
  change ContinuousLinearMap.adjoint (Complex.I • normalMap (m := m) (freq n k.1))
    (arrayRestrict (activeModes R n) _ (arrayExtend (modeBall d R) _ g) k) = _
  rw [restrict_apply, map_smulₛₗ, Complex.conj_I, smul_apply, adjoint_normalMap,
    neg_smul]

theorem exists_bound (hn : ‖n‖ = 1) {ell M : ℝ} (hell : 0 < ell) (hL : ‖L‖ ≤ M)
    (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re) :
    ∃ K : ℝ, 2 ≤ K ∧ (layer L R n).IsLayer K ∧ (layer L R n).Active K := by
  set S := activeModes R n
  set P : ℝ := ∑ k ∈ S, ‖freq n k‖⁻¹ with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  set K := 2 + ‖(layer L R n).phase‖ + ‖(layer L R n).tangent‖ + |M| + ell⁻¹ + P with hK
  have hi : 0 < ell⁻¹ := inv_pos.mpr hell
  have h1 := norm_nonneg (layer L R n).phase
  have h2 := norm_nonneg (layer L R n).tangent
  have h3 := abs_nonneg M
  have hK2 : 2 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK2, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [normal_apply, norm_phaseNormal, hn, one_mul]
    · intro u
      have h' : arrayExtend (modeBall d R) _ ((layer L R n).embed u) = arrayExtend S _ u := by
        refine lp.ext (funext fun j => ?_)
        by_cases hj : j ∈ modeBall d R
        · rw [extend_of_mem _ _ hj, embed_apply]
        · rw [extend_of_notMem _ _ hj, extend_of_notMem _ _ fun hS => hj (active_sub R n hS)]
      rw [← norm_extend (modeBall d R), h', norm_extend]
    · intro w u
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [normal_apply, tangent_apply, inner_smul_right, inner_normal_tangent hn, mul_zero]
    · intro u v
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change inner ℂ ((Complex.I * (phaseA n k.1 : ℂ)) • u k) (v k) =
        -inner ℂ (u k) ((Complex.I * (phaseA n k.1 : ℂ)) • v k)
      rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    · linarith
    · linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ hK0.le fun x => ?_
      refine (coeffB_norm hL _ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [le_abs_self M]
    · intro g
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (coeffB_accretive hac _ g)
      exact inv_le_of_inv_le₀ hell (by linarith)
  · intro u
    have h : K⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ‖(layer L R n).tangent u‖ ^ 2 := by
      have hu : ‖arrayExtend (modeBall d R) _ ((layer L R n).tangent u)‖ = ‖(layer L R n).tangent
          u‖ := norm_extend _ _
      rw [PiLp.norm_sq_eq_of_L2 _ u, PiLp.norm_sq_eq_of_L2 _ ((layer L R n).tangent u),
          Finset.mul_sum]
      set f : PhaseMode d → ℝ := fun k => ‖arrayExtend (modeBall d R) _ ((layer L R n).tangent u)
          k‖ ^ 2
      have hf : ∑ k : modeBall d R, ‖(layer L R n).tangent u k‖ ^ 2 = ∑ k ∈ modeBall d R, f k := by
        rw [← Finset.sum_coe_sort (modeBall d R) f]
        exact Finset.sum_congr rfl fun k _ => by simp only [f, extend_of_mem _ _ k.2]
      set g : PhaseMode d → ℝ := fun k => K⁻¹ ^ 2 * ‖arrayExtend S _ u k‖ ^ 2
      have hg : ∑ k : S, K⁻¹ ^ 2 * ‖u k‖ ^ 2 = ∑ k ∈ S, g k := by
        rw [← Finset.sum_coe_sort S g]
        exact Finset.sum_congr rfl fun k _ => by simp only [g, extend_of_mem _ _ k.2]
      rw [hf, hg]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (active_sub R n) fun _ _ _ => sq_nonneg _)
      have hkT := active_sub R n hk
      have hp : 0 < ‖freq n k‖ := norm_pos_iff.mpr (mem_active.mp hk).2
      have hpK : K⁻¹ ≤ ‖freq n k‖ := by
        refine inv_le_of_inv_le₀ hp ?_
        have : ‖freq n k‖⁻¹ ≤ P :=
          Finset.single_le_sum (f := fun k => ‖freq n k‖⁻¹)
            (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hk
        linarith
      simp only [f, g]
      rw [extend_of_mem _ ((layer L R n).tangent u) hkT, tangent_apply, norm_smul, Complex.norm_I,
          one_mul,
        norm_phaseNormal, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hK0.le) hpK 2)
        (sq_nonneg _)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [mul_pow]

/-- The forward graph of the finite layer is invertible, and every point of the graph is the initial
value of a solution which decays exponentially. -/
theorem graph (hn : ‖n‖ = 1) {ell M : ℝ} (hell : 0 < ell) (hL : ‖L‖ ≤ M)
    (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re) :
    let G := (layer L R n).generator
    let X := forwardGraph G
    (∀ h, X (ContinuousLinearMap.inverse X h) = h) ∧ ∀ u, ∃ z : ℝ → _ × _, z 0 = (u, X u) ∧
      (∀ t, HasDerivAt z (G (z t)) t) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t ≥ 0, ‖z t‖ ≤ C * Real.exp (-(κ * t)) := by
  intro G X
  obtain ⟨K, hK, hl, ha⟩ := exists_bound (R := R) hn hell hL hac
  obtain ⟨c, hc, hdis⟩ := RegLayerDissipative.proof
  obtain ⟨c', hsplit⟩ := RegGraphSplit.proof
  have hD : GraphDissipative (K ^ c)⁻¹ (K ^ c) G := hdis _ _ _ _ K hK hl ha
  have hKc : 2 ≤ K ^ c := hK.trans (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨X₀, X', Y, Y', Z, hX, -, hinv, -, -, -, -, -, hpos, hdec⟩ := hsplit _ _ G hKc hD
  set A := graphGenerator G X₀ with hA
  set k : ℝ := (K ^ c) ^ c' with hk
  have hk0 : 0 < k := by
    have : 0 < K ^ c := by linarith
    positivity
  have htraj (u) : ∃ z : ℝ → _ × _, z 0 = (u, X₀ u) ∧ (∀ t, HasDerivAt z (G (z t)) t) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t ≥ 0, ‖z t‖ ≤ C * Real.exp (-(κ * t)) := by
    let y := fun t : ℝ => exp ((t : ℂ) • A) u
    have hy (t : ℝ) : HasDerivAt y (A (y t)) t := by
      let V := ModeArray (activeModes R n) (PhaseVec (Fin m))
      let ev := (ContinuousLinearMap.apply ℂ V u : (V →L[ℂ] V) →L[ℂ] V).restrictScalars ℝ
      exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
    let J := (ContinuousLinearMap.id ℂ _).prod X₀
    refine ⟨fun t => J (y t), ?_, fun t => ?_, (‖J‖ * (k * ‖u‖)), k⁻¹, inv_pos.mpr hk0,
      fun t ht => ?_⟩
    · simp [J, y]
    · have h := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hy t)
      have h' : G (J (y t)) = J (A (y t)) := Prod.ext rfl (hX (y t))
      rw [h']
      exact h
    · have h1 : ‖y t‖ ≤ k * Real.exp (-(t / k)) * ‖u‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (hdec t ht).1 u
      refine (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg J)).trans
        (le_of_eq ?_))
      rw [div_eq_inv_mul]
      ring
  have hXX : X = X₀ := by
    have hex : ∃ X : _ →L[ℂ] _, GraphInvariant G X ∧ ∀ u, 0 ≤ (inner ℂ u (X u)).re :=
      ⟨X₀, hX, fun u => le_trans (by
        have : 0 < K ^ c := by linarith
        positivity) (hpos u).1⟩
    have hspec : GraphInvariant G X ∧ ∀ u, 0 ≤ (inner ℂ u (X u)).re := by
      have hXc : X = hex.choose := dite_eq_left hex
      rw [hXc]
      exact hex.choose_spec
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨z, hz0, hzd, C, κ, hκ, hzb⟩ := htraj u
    have h := RegGraphUnique.proof _ (K ^ c) G X hKc hD hspec.1 hspec.2 z
      (continuous_iff_continuousAt.mpr fun t => (hzd t).continuousAt).continuousOn
      (fun t _ => hzd t) (tendsto_zero_iff_norm_tendsto_zero.mpr ?_) 0 le_rfl
    · rw [hz0] at h
      exact h.symm
    · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono hzb) ?_
      have h : Tendsto (fun t => Real.exp (-(κ * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
      simpa using h.const_mul C
  refine ⟨fun h => ?_, fun u => hXX ▸ htraj u⟩
  let e := ContinuousLinearEquiv.equivOfInverse X₀ X' (fun u => (hinv u).1) (fun u => (hinv u).2.1)
  have he : X = (e : _ →L[ℂ] _) := hXX
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply h

/-- Every potential on the active modes is the boundary value of a decaying solution. -/
public theorem exists_modal (hn : ‖n‖ = 1) {ell M : ℝ} (hell : 0 < ell) (hL : ‖L‖ ≤ M)
    (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re)
    (u₀ : ModeArray (activeModes R n) (PhaseVec (Fin m))) :
    ∃ v η w e q, Modal n (modeBall d R) v η w e q ∧
      (∀ k, v k 0 = arrayExtend (activeModes R n) _ u₀ k) ∧
      (∀ k, η k 0 = arrayExtend (activeModes R n) _ (forwardGraph (layer L R n).generator u₀) k) ∧
      ∀ t, ∀ k ∈ modeBall d R,
        q k t = L (arrayExtend (modeBall d R) _ (WithLp.toLp 2 fun j => e j.1 t)) k := by
  obtain ⟨-, htraj⟩ := graph (R := R) hn hell hL hac
  obtain ⟨z, hz0, hzd, C, κ, hκ, hzb⟩ := htraj u₀
  obtain ⟨K, hK, hl, -⟩ := exists_bound (R := R) hn hell hL hac
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hzd t).continuousAt
  refine ⟨fun k t => arrayExtend (activeModes R n) _ (z t).1 k, fun k t => arrayExtend
      (activeModes R n) _ (z t).2 k,
    fun k t => arrayExtend (modeBall d R) _ ((layer L R n).slope (z t)) k, fun k t => arrayExtend
        (modeBall d R) _ ((layer L R n).gradient (z t)) k,
    fun k t => arrayExtend (modeBall d R) _ ((layer L R n).flux (z t)) k, ?_, ?_, ?_, ?_⟩
  swap
  · intro k
    simp only [hz0]
  swap
  · intro k
    simp only [hz0]
  swap
  · intro t k hk
    have h : (WithLp.toLp 2 fun j : (modeBall d R) => arrayExtend (modeBall d R) _
        ((layer L R n).gradient (z t)) j.1) =
        (layer L R n).gradient (z t) := PiLp.ext fun j => extend_of_mem _ _ j.2
    simp only [h]
    rw [extend_of_mem _ _ hk]
    exact coeffB_apply L (modeBall d R) ((layer L R n).gradient (z t)) ⟨k, hk⟩
  have hbound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : (_ × _) →L[ℂ] E) (t : ℝ)
      (ht : 0 ≤ t) (x : ℝ) (hx : x ≤ ‖F (z t)‖) (c : ℝ) (hc : ‖F‖ ≤ c) :
      x ≤ c * |C| * Real.exp (-(κ * t)) := by
    refine hx.trans ?_
    rw [mul_assoc]
    refine (F.le_of_opNorm_le hc _).trans (mul_le_mul_of_nonneg_left ((hzb t ht).trans ?_)
      ((norm_nonneg F).trans hc))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hle {U : Finset (PhaseMode d)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (x : ModeArray U H) (k : PhaseMode d) :
      ‖arrayExtend U H x k‖ ≤ ‖x‖ :=
    (lp.norm_apply_le_norm two_ne_zero _ _).trans (norm_extend U x).le
  have hcoe (k : modeBall d R) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : ModeArray (modeBall d R) H) : arrayExtend (modeBall d R) H x k.1 = x k := extend_of_mem
          _ _ k.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk t
    have h := hcoe ⟨k, hk⟩ ((layer L R n).gradient (z t))
    have h' := hcoe ⟨k, hk⟩ ((layer L R n).slope (z t))
    dsimp only at h h' ⊢
    rw [h, h']
    change (layer L R n).tangent (z t).1 ⟨k, hk⟩ -
      (layer L R n).normal ((layer L R n).slope (z t)) ⟨k, hk⟩ = _
    rw [tangent_apply, normal_apply]
  · intro k hk hb t
    have h : k ∉ (activeModes R n) := fun h => (mem_active.mp h).2 hb
    exact ⟨extend_of_notMem _ _ h, extend_of_notMem _ _ h⟩
  · intro k hk t
    have h := (RegLayerIdentity.proof _ _ _ (layer L R n) K hK hl (z t)).1
    have h' := congrArg (fun x => x ⟨k, hk⟩) h
    dsimp only at h' ⊢
    rw [adjoint_normal, embed_apply] at h'
    rw [hcoe ⟨k, hk⟩ ((layer L R n).flux (z t))]
    exact h'
  · intro k hk hb t
    have hkS : k ∈ (activeModes R n) := mem_active.mpr ⟨hk, hb⟩
    let V := ModeArray (activeModes R n) (PhaseVec (Fin m))
    let F : (V × V) →L[ℂ] PhaseVec (Fin m) := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : (activeModes R n) =>
        PhaseVec (Fin m))
      ⟨k, hkS⟩).comp (ContinuousLinearMap.fst ℂ _ _)
    have hd := (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
    have hf : (fun t => arrayExtend (activeModes R n) _ (z t).1 k) = (F.restrictScalars ℝ) ∘ z := by
      funext s
      exact extend_of_mem _ _ hkS
    rw [hf]
    refine hd.congr_deriv ?_
    change ((layer L R n).phase (z t).1) ⟨k, hkS⟩ +
      ContinuousLinearMap.adjoint (layer L R n).embed ((layer L R n).slope (z t)) ⟨k, hkS⟩ = _
    rw [adjoint_embed, extend_of_mem _ (z t).1 hkS]
    rfl
  · intro k hk hb t
    have hkS : k ∈ (activeModes R n) := mem_active.mpr ⟨hk, hb⟩
    let V := ModeArray (activeModes R n) (PhaseVec (Fin m))
    let F : (V × V) →L[ℂ] PhaseVec (Fin m) := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : (activeModes R n) =>
        PhaseVec (Fin m))
      ⟨k, hkS⟩).comp (ContinuousLinearMap.snd ℂ _ _)
    have hd := (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
    have hf : (fun t => arrayExtend (activeModes R n) _ (z t).2 k) = (F.restrictScalars ℝ) ∘ z := by
      funext s
      exact extend_of_mem _ _ hkS
    rw [hf]
    refine hd.congr_deriv ?_
    change ((layer L R n).phase (z t).2) ⟨k, hkS⟩ -
      ContinuousLinearMap.adjoint (layer L R n).tangent ((layer L R n).flux (z t)) ⟨k, hkS⟩ = _
    rw [adjoint_tangent, sub_neg_eq_add, extend_of_mem _ (z t).2 hkS]
    rfl
  · refine ⟨(1 + ‖(layer L R n).gradient‖ + ‖(layer L R n).flux‖) * |C|, κ, hκ, fun k hk t ht => ?_⟩
    have h1 := norm_nonneg (layer L R n).gradient
    have h2 := norm_nonneg (layer L R n).flux
    refine ⟨hbound (ContinuousLinearMap.fst ℂ _ _) t ht _ (hle _ _) _ ?_,
      hbound (ContinuousLinearMap.snd ℂ _ _) t ht _ (hle _ _) _ ?_,
      hbound (layer L R n).gradient t ht _ (hle _ _) _ (by linarith),
      hbound (layer L R n).flux t ht _ (hle _ _) _ (by linarith)⟩
    · exact (ContinuousLinearMap.norm_fst_le ℂ _ _).trans (by linarith)
    · exact (ContinuousLinearMap.norm_snd_le ℂ _ _).trans (by linarith)
  · intro k hk
    have h : (fun t => arrayExtend (modeBall d R) _ ((layer L R n).gradient (z t)) k) = fun t =>
        (layer L R n).gradient (z t) ⟨k, hk⟩ :=
      funext fun t => extend_of_mem _ _ hk
    rw [h]
    exact (PiLp.continuous_apply 2 _ _).comp ((layer L R n).gradient.continuous.comp hzc)
  · intro k hk
    have h : (fun t => arrayExtend (modeBall d R) _ ((layer L R n).flux (z t)) k) = fun t =>
        (layer L R n).flux (z t) ⟨k, hk⟩ :=
      funext fun t => extend_of_mem _ _ hk
    rw [h]
    exact (PiLp.continuous_apply 2 _ _).comp ((layer L R n).flux.continuous.comp hzc)

/-- The forward graph of the finite layer is surjective. -/
public theorem graph_surj (hn : ‖n‖ = 1) {ell M : ℝ} (hell : 0 < ell) (hL : ‖L‖ ≤ M)
    (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re)
    (h : ModeArray (activeModes R n) (PhaseVec (Fin m))) :
    forwardGraph (layer L R n).generator
      (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) h) = h :=
  (graph (R := R) hn hell hL hac).1 h

end BoundaryLayers.BallLimit
