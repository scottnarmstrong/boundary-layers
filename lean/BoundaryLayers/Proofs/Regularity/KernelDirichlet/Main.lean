/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Phase
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Factors
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Trace.DirichletMultiplierFluxIdentity.DirichletFlux
import all BoundaryLayers.Proofs.Data.MatrixOrderAndPhaseAverages.Pairing
import all BoundaryLayers.Proofs.Trace.DirichletL2PhaseKernel.DirichletKernel

/-! The Dirichlet kernel. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.KernelDirichlet

variable {D : ℕ}

private abbrev Frame (D : ℕ) :=
  (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)

private def Series {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : ℕ → ℕ → ℝ) (e : Frame D) (K : Point (D + 1) → Point (D + 1) → W) : Prop :=
  ∃ K₀ B, KernelSeries C e K₀ B K

private theorem series_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C C' : ℕ → ℕ → ℝ} {e : Frame D} {K : Point (D + 1) → Point (D + 1) → W}
    (hK : Series C e K) (hC : ∀ j N, C j N ≤ C' j N) : Series C' e K := by
  obtain ⟨K₀, B, h⟩ := hK
  exact ⟨K₀, B, ⟨h.smooth, fun j z hz => (h.bound j z hz).trans (hC j 0), h.periodic,
    h.profile, fun k hk j N z hz => (h.profile_bound k hk j N z hz).trans
      (mul_le_mul_of_nonneg_right (hC j N) (inv_nonneg.mpr (by positivity))),
    h.profile_periodic, h.support, h.hasSum⟩⟩

private theorem series_add (h : RegKernelAlgebra.Stmt) (D : ℕ) (C C' : ℕ → ℕ → ℝ) :
    ∃ C'' : ℕ → ℕ → ℝ, ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e →
      ∀ K K' : Point (D+1) → Point (D+1) → W, Series C e K → Series C' e K' → Series C'' e (fun x y =>
          K x y + K' x y) := by
  obtain ⟨B, hB⟩ := h D C C' (fun _ => 0)
  refine ⟨B, ?_⟩
  intro W _ _ _ e he K K' hK hK'
  obtain ⟨K₀, P, hK⟩ := hK
  obtain ⟨K₀', P', hK'⟩ := hK'
  exact (hB W W e he).1 K K' K₀ K₀' P P' hK hK'

private theorem series_smooth (h : RegKernelAlgebra.Stmt) (D : ℕ) (c : ℕ → ℝ) :
    ∃ C : ℕ → ℕ → ℝ, ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → W,
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) → Series C e (fun x y => a (x, y)) := by
  obtain ⟨B, hB⟩ := h D (fun _ _ => 0) (fun _ _ => 0) c
  exact ⟨B, fun {W} _ _ _ e he => (hB W W e he).2.2⟩

private theorem series_map (h : RegKernelAlgebra.Stmt) (D : ℕ)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :
    ∃ C' : ℕ → ℕ → ℝ, ∀ {W W' : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → W →L[ℝ] W',
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) →
      ∀ K, Series C e K → Series C' e (fun x y => a (x, y) (K x y)) := by
  obtain ⟨B, hB⟩ := h D C (fun _ _ => 0) c
  refine ⟨B, ?_⟩
  intro W W' _ _ _ _ _ _ e he a ha hb hp K hK
  obtain ⟨K₀, P, hK⟩ := hK
  exact (hB W W' e he).2.1 a K K₀ P ha hb hp hK

private theorem series_sum (h : RegKernelAlgebra.Stmt) (D : ℕ) (C : ℕ → ℕ → ℝ) (q : ℕ) :
    ∃ B : ℕ → ℕ → ℝ, ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e → ∀ {ι : Type} (s : Finset ι), s.card ≤ q →
      ∀ K : ι → Point (D+1) → Point (D+1) → W, (∀ i ∈ s, Series C e (K i)) →
        Series B e (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction q with
  | zero =>
    obtain ⟨B, hB⟩ := series_smooth h D (fun _ => 0)
    refine ⟨B, ?_⟩
    intro W _ _ _ e he ι s hs K _
    have e₀ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst s
    simpa using hB e he (fun _ => (0 : W)) contDiffOn_const
      (fun j z _ => by simp) (fun _ _ _ => rfl)
  | succ q ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨B', hB'⟩ := series_add h D C B
    refine ⟨fun j N => max (B j N) (B' j N), ?_⟩
    intro W _ _ _ e he ι s hs K hK
    by_cases hq : s.card ≤ q
    · exact series_mono (hB e he s hq K hK) fun _ _ => le_max_left _ _
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hsub : (s.erase i).card ≤ q := by
      have hc := Finset.card_erase_add_one hi
      omega
    have hrest := hB e he (s.erase i) hsub K (fun k hk => hK k (Finset.mem_of_mem_erase hk))
    have hadd := hB' e he _ _ (hK i hi) hrest
    have heq : (fun x y => K i x y + ∑ k ∈ s.erase i, K k x y) =
        fun x y => ∑ k ∈ s, K k x y := by
      funext x y
      rw [add_comm, Finset.sum_erase_add _ _ hi]
    rw [heq] at hadd
    exact series_mono hadd fun _ _ => le_max_right _ _

private theorem series_smul (h : RegKernelAlgebra.Stmt) (D : ℕ)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :
    ∃ B : ℕ → ℕ → ℝ, ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → ℝ,
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) → ∀ K : Point (D+1) → Point (D+1) → W, Series C e K →
        Series B e (fun x y => a (x, y) • K x y) := by
  obtain ⟨B, hB⟩ := series_map h D C c
  refine ⟨B, ?_⟩
  intro W _ _ _ e he a ha hb hp K hK
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hOpen : IsOpen (shell (D+1) ×ˢ (univ : Set (Point (D+1)))) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_univ
  refine hB e he (fun z => L (a z)) (L.contDiff.comp_contDiffOn ha) (fun j z hz => ?_)
    (fun x y p => congrArg L (hp x y p)) K hK
  have h := L.norm_iteratedFDeriv_comp_left (n := j)
    (ha.contDiffAt (hOpen.mem_nhds hz)) (by simp)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb j z hz))

private theorem phase_series (h1 : RegOutputs.Stmt) (h2 : RegSynthesis.Stmt)
    (D m : ℕ) (ell : ℝ) (M : ℕ → ℝ) (hD : 1 ≤ D) (he : 0 < ell) :
    ∃ C : ℕ → ℕ → ℝ, ∀ (A : Coeff (D+1) m) (χ : Corrector (D+1) m) (e : Frame D),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      IsCorrector A χ → IsFrame e → ∀ k β α,
      ∃ K, Series C e K ∧ ∀ n v, Diophantine n →
        DirichletLift A n (fun y => -χ k β y) v → ∀ θ, K n θ = traceFlux A n v θ α := by
  obtain ⟨B, hB⟩ := cell_input_bounds (D+1) m ell M he
  let M' (s : ℕ) := max (M s) (B s)
  obtain ⟨C, hC⟩ := h1 D m ell M' hD he
  obtain ⟨C', hC'⟩ := h2 D C
  refine ⟨C', ?_⟩
  intro A χ e hE hS hM hχ hFrame k β α
  obtain ⟨L, hL⟩ := exists_kernel hE hS hM
  obtain ⟨x, hx, hxb⟩ := hB A χ hE hS hM hχ k β
  have hM' : ∀ r, CoefficientBound r (M' r) A :=
    fun r j hj y hy i k α β => (hM r j hj y hy i k α β).trans (le_max_left _ _)
  obtain ⟨K₀, B₀, T, hT, hlim⟩ := (hC A L e hS hE hM' hL hFrame).1 x
    (fun s => ⟨(hxb s).1, (hxb s).2.trans (le_max_right _ _)⟩)
  let p : PhaseVec (Fin m) →L[ℂ] ℂ := PiLp.proj 2 _ α
  let r : PhaseVec (Fin m) →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (p.restrictScalars ℝ).toLinearMap
  have hr (z : PhaseVec (Fin m)) : ‖r z‖ ≤ ‖z‖ :=
    (Complex.abs_re_le_norm (z α)).trans (PiLp.norm_apply_le z α)
  obtain ⟨S₀, P, hK⟩ := hC' (PhaseVec (Fin m)) ℝ r e K₀ B₀ T hr hFrame hT
  refine ⟨fun n θ => r (phaseSynthesis (T n) θ), ⟨S₀, P, hK⟩, ?_⟩
  intro n v hn hv θ
  have hf : TorusSmooth (fun y => -χ k β y) :=
    ⟨(hχ k β).1.neg, fun y z => congrArg Neg.neg ((hχ k β).2.1 y z)⟩
  have hcoeff := phase_limit (by omega) hE hS hL hn ⟨hf, hv⟩ hx (hlim n hn.1)
  exact phase_invert (PhaseFaceJet.proof A n v hS hv.1).1 hcoeff θ α

private theorem transpose_flux_entry {d m : ℕ} {A : Coeff d m} {χ : Corrector d m}
    {H : Tensor d m} {V : CylinderCorrector d m} {n θ : Point d}
    (hχ : IsCorrector (adjoint A) χ) (hv : DirichletLayers A χ n V) (a b : Fin m) :
    dirichletMultiplier A H χ V n θ a b =
      ∑ γ, (normalBlock H n)⁻¹ a γ *
        (cellFactor (adjoint A) χ γ b (n, θ) + ∑ k, n k * traceFlux (adjoint A) n (V k γ) θ b) := by
  have he (γ : Fin m) := congrArg (fun x : Value m => x b)
    (TraceDirichletFluxIdentity.proof A χ V n θ hχ hv γ)
  have hentry (γ : Fin m) :
      (normalBlock (adjoint A θ) n * normalSlope χ V n θ) b γ =
        cellFactor (adjoint A) χ γ b (n, θ) + ∑ k, n k * traceFlux (adjoint A) n (V k γ) θ b := by
    simpa only [cellFactor, vec, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib] using he γ
  have hAdj : normalBlock (A θ) n = (normalBlock (adjoint A θ) n).transpose := by
    rw [normalBlock_adjoint, Matrix.transpose_transpose]
  rw [dirichletMultiplier, Matrix.mul_assoc, hAdj, ← Matrix.transpose_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun γ _ => congrArg (_ * ·) (hentry γ)

private theorem embedding_bound (m : ℕ) (a : Fin m × Fin m) :
    ‖ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1 : ℝ) : Vec (Fin m × Fin m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  simp [norm_smul]

public theorem _root_.BoundaryLayers.RegKernelDirichlet.of_inputs
    (h1 : RegOutputs.Stmt) (h2 : RegSynthesis.Stmt) (h3 : RegKernelAlgebra.Stmt) :
    RegKernelDirichlet.Stmt := by
  classical
  intro D m ell M hD _ he
  obtain ⟨CPhase, hPhase⟩ := phase_series h1 h2 D m ell M hD he
  obtain ⟨CN, hN⟩ := series_smul h3 D CPhase (fun _ => 2)
  obtain ⟨CLayer, hLayer⟩ := series_sum h3 D CN (D+1)
  obtain ⟨cCell, hcCell⟩ := cell_factor_bounds (D+1) m ell M he
  obtain ⟨CCell, hCell⟩ := series_smooth h3 D cCell
  obtain ⟨CFlux, hFlux⟩ := series_add h3 D CCell CLayer
  obtain ⟨cInv, hcInv⟩ := inverse_factor_bounds (D+1) m ell M he
  obtain ⟨CInv, hInv⟩ := series_smul h3 D CFlux cInv
  obtain ⟨CEntry, hEntry⟩ := series_sum h3 D CInv m
  obtain ⟨CVec, hVec⟩ := series_map h3 D CEntry (fun _ => 1)
  obtain ⟨C, hTotal⟩ := series_sum h3 D CVec (m*m)
  refine ⟨C, ?_⟩
  intro A χ χstar H e hS hE hM hCells hFrame
  obtain ⟨hAdjE, hAdjS, hAdjB⟩ := CellAdjointCoefficients.proof (D+1) m ell A
  have hA' := hAdjS hS
  have hE' := hAdjE hE
  have hM' (r : ℕ) := hAdjB r (M r) (hM r)
  have hχ := hCells.2.1
  choose K hK hKexact using hPhase (adjoint A) χstar e hE' hA' hM' hχ hFrame
  let fluxEntry (a b : Fin m) (n θ : Point (D+1)) :=
    cellFactor (adjoint A) χstar a b (n, θ) + ∑ k, n k * K k a b n θ
  have hFluxEntry (a b : Fin m) : Series CFlux e (fluxEntry a b) := by
    obtain ⟨hs, hp, hb⟩ := hcCell (adjoint A) χstar hE' hA' hM' hχ a b
    apply hFlux e hFrame _ _ (hCell e hFrame _ hs.contDiffOn hb hp)
    apply hLayer e hFrame Finset.univ (by simp)
    intro k _
    exact hN e hFrame (fun z => z.1 k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst).contDiffOn
      (fun j z hz => normal_factor_bound j k z hz) (fun _ _ _ => rfl) _ (hK k a b)
  let entry (a b : Fin m) (n θ : Point (D+1)) :=
    ∑ γ, (normalBlock H n)⁻¹ a γ * fluxEntry γ b n θ
  have hEntry' (a b : Fin m) : Series CEntry e (entry a b) := by
    apply hEntry e hFrame Finset.univ (by simp)
    intro γ _
    obtain ⟨hs, hb⟩ := hcInv A χ χstar H hE hS hM hCells a γ
    exact hInv e hFrame _ hs hb (fun _ _ _ => rfl) _ (hFluxEntry γ b)
  let Q (n θ : Point (D+1)) : Vec (Fin m × Fin m) :=
    ∑ a : Fin m × Fin m, entry a.1 a.2 n θ • EuclideanSpace.single a (1 : ℝ)
  have hQ : Series C e Q := by
    apply hTotal e hFrame Finset.univ (by simp)
    intro a _
    apply hVec e hFrame (fun _ => ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single a (1 : ℝ) : Vec (Fin m × Fin m)))
      contDiffOn_const ?_ (fun _ _ _ => rfl) _ (hEntry' a.1 a.2)
    intro j z hz
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using embedding_bound m a
    | succ j => simp [iteratedFDeriv_succ_const]
  obtain ⟨Q₀, B, hQ⟩ := hQ
  refine ⟨Q₀, B, Q, hQ, ?_⟩
  intro n V hn hv θ
  have hk (k : Fin (D+1)) (a b : Fin m) :
      K k a b n θ = traceFlux (adjoint A) n (V k a) θ b :=
    hKexact k a b n (V k a) hn (hv.2 k a).1 θ
  have heq (a b : Fin m) : entry a b n θ = dirichletMultiplier A H χstar V n θ a b := by
    rw [transpose_flux_entry hχ hv]
    simp only [entry, fluxEntry, hk]
  apply PiLp.ext
  intro a
  simp [Q, heq, Pi.single_apply, vec]

end BoundaryLayers.KernelDirichlet
