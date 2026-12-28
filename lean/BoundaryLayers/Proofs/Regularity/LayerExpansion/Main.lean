/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Phase
public import BoundaryLayers.Statements.Main.Points
import BoundaryLayers.Proofs.Regularity.Main
import BoundaryLayers.Proofs.Regularity.Order.Outputs
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag
import BoundaryLayers.Proofs.Regularity.Order.Ball
import BoundaryLayers.Proofs.Regularity.Order.Series
import BoundaryLayers.Proofs.Regularity.Order.Synthesis
import BoundaryLayers.Proofs.Regularity.Order.Algebra
import all BoundaryLayers.Proofs.Regularity.Order.Operations
import all BoundaryLayers.Proofs.Regularity.Order.Tables
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Phase
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Factors
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.Kernels
import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannPair

/-! Phase expansions for the outputs and pairings of layers with fixed inputs. -/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LayerExpansion

open BoundaryLayers.Order KernelDirichlet KernelNeumann

variable {d m D : ℕ}

private theorem spectrum_bound {ι : Type} [Fintype ι]
    {f : Point d → Vec ι} {x : PhaseSeq d (PhaseVec ι)} {s : ℕ} {b c : ℝ}
    (hc : ∀ (u : Point d → Vec ι) (B : ℝ), TorusSmooth u →
      CellJetBound (s + d + 2) B u → 0 ≤ B →
      ModeSobolev (s : ℤ) (phaseSlice u) ∧ phaseNorm (s : ℤ) (phaseSlice u) ≤ c * B)
    (hf : TorusSmooth f) (hx : ∀ k, x k = phaseSlice f k)
    (hb : CellJetBound (s + d + 2) b f) (hb₀ : 0 ≤ b) :
    ModeSobolev (s : ℤ) x ∧ phaseNorm (s : ℤ) x ≤ c * b := by
  simpa only [ModeSobolev, phaseNorm, hx] using hc f b hf hb hb₀

private def realPart {ι : Type} [Fintype ι] : PhaseVec ι →ₗ[ℝ] Vec ι where
  toFun z := vec fun i => (z i).re
  map_add' x y := by ext i; simp [vec]
  map_smul' t x := by ext i; simp [vec, Complex.real_smul]

private theorem realPart_bound {ι : Type} [Fintype ι] (z : PhaseVec ι) :
    ‖realPart z‖ ≤ ‖z‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z i)) _

private def pairing {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (y : PhaseSeq d F) : PhaseSeq d F →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)

private theorem pairing_apply {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (y x : PhaseSeq d F) : pairing y x = (inner ℂ y x).re := rfl

private theorem pairing_bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (y : PhaseSeq d F) : ‖pairing y‖ ≤ ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm y x)

/-- A bounded functional on the unweighted spectrum gives a series constant in the phase. -/
private theorem phase_constant {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {C : ℕ → ℕ → ℕ → ℝ} {e : Frame D} {S B T}
    (h : SphereSeries (F := F) C e S B T) (P : PhaseSeq (D + 1) F →L[ℝ] ℝ)
    {b : ℝ} (hb : ‖P‖ ≤ b) :
    Expansion (fun j N => b * |C 0 j N|) e (fun n _ => P (T n)) := by
  obtain ⟨S', hS', hs, hsB⟩ := h.smooth 0
  have hS (n) : S' n = S n := lp.ext (funext fun k => by simpa [PhaseRep, phaseWeight] using hS' n k)
  classical
  have hex k (hk : PrimitiveVector k) := h.profile 0 k hk
  choose B' hB' hp using hex
  have hB k (hk : PrimitiveVector k) z : B' k hk z = B k z :=
    lp.ext (funext fun j => by simpa [PhaseRep, phaseWeight] using hB' k hk z j)
  have hprof k (hk : PrimitiveVector k) (N : ℕ) :
      ConeProfile (fun j => C 0 j N * (‖lattice k‖ ^ N)⁻¹) (B k) := by
    have he : B' k hk = B k := funext (hB k hk)
    exact he ▸ hp k hk N
  have hShell : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hPolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have liftBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
      {f : E → PhaseSeq (D + 1) F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
      (j : ℕ) (z : E × Point (D + 1)) (hz : z.1 ∈ U) :
      ‖iteratedFDeriv ℝ j (fun p : E × Point (D + 1) => P (f p.1)) z‖ ≤
        b * ‖iteratedFDeriv ℝ j f z.1‖ := by
    let L := ContinuousLinearMap.fst ℝ E (Point (D + 1))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ _ _
    have hdiff := hf.contDiffAt (hU.mem_nhds hz)
    have hc := KernelNeumann.affine_deriv_bound L hL f 0 hU hf j z (by simpa [L] using hz)
    simp only [add_zero] at hc
    refine (P.norm_iteratedFDeriv_comp_left (n := j) (hdiff.comp z L.contDiff.contDiffAt)
      (by simp)).trans ?_
    exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hs' : ContDiffOn ℝ ∞ S (shell (D + 1)) := (funext hS) ▸ hs
  refine ⟨fun z => P (S z.1), fun k z => P (B k z.1), ?_⟩
  refine ⟨P.contDiff.comp_contDiffOn (hs'.comp contDiff_fst.contDiffOn fun _ hz => hz.1),
    ?_, fun _ _ _ => rfl, ?_, ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro j z hz
    refine (liftBound hShell hs' j z hz.1).trans ?_
    rw [← funext hS]
    apply mul_le_mul_of_nonneg_left _ ((norm_nonneg P).trans hb)
    exact (hsB j z.1 hz.1).trans (le_abs_self _)
  · intro k hk
    exact P.contDiff.comp_contDiffOn ((hprof k hk 0).1.comp contDiff_fst.contDiffOn fun _ hz => hz.1)
  · intro k hk j N z hz
    refine (liftBound hPolar (hprof k hk N).1 j z hz.1).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((norm_nonneg P).trans hb)
    exact ((hprof k hk N).2.1 j z.1 hz.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · intro k hk z hz hr y
    simp [h.support k hk z hz hr]
  · intro n hn y
    simpa only [capCone, cone, map_sub, map_smul, apply_ite P, map_zero] using P.hasSum (h.hasSum n hn)


private theorem exists_budget (M : ℕ → ℝ) (i : ℕ) : ∃ b : ℕ, ∃ j ≥ i, b = ⌈M j⌉₊ :=
  ⟨_, i, le_rfl, rfl⟩

open Classical in
/-- The least rounded bound at any higher order also controls every derivative at this order. -/
private def layerBudget (M : ℕ → ℝ) (i : ℕ) : ℕ :=
  Nat.find (exists_budget M i)

private theorem layerBudget_spec (M : ℕ → ℝ) (i : ℕ) :
    ∃ j ≥ i, layerBudget M i = ⌈M j⌉₊ := by
  classical
  exact Nat.find_spec (exists_budget M i)

private theorem layerBudget_le (M : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    layerBudget M i ≤ ⌈M j⌉₊ := by
  classical
  exact Nat.find_min' (exists_budget M i) ⟨j, h, rfl⟩

private theorem budget_coefficient {M : ℕ → ℝ} {A : Coeff d m}
    (h : ∀ i, CoefficientBound i (M i) A) (i : ℕ) :
    CoefficientBound i (layerBudget M i) A := by
  obtain ⟨j, hij, hj⟩ := layerBudget_spec M i
  rw [hj]
  exact coeffBound_weaken (h j) hij (Nat.le_ceil _)

private theorem budget_jet {M : ℕ → ℝ} {f : Field d m}
    (h : ∀ i, CellJetBound i (M i) f) (i : ℕ) :
    CellJetBound i (layerBudget M i) f := by
  obtain ⟨j, hij, hj⟩ := layerBudget_spec M i
  rw [hj]
  exact fun w hw x => (h j w (hw.trans hij) x).trans (Nat.le_ceil _)

private theorem fixed_inputs (d m : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (u : Budget) (f : Field d m), TorusSmooth f →
      (∀ i, CellJetBound i (u i) f) →
      ∃ x : PhaseSeq d (PhaseVec (Fin m)), (∀ k, x k = phaseSlice f k) ∧
        ∀ s : ℕ, ModeSobolev (s : ℤ) x ∧ phaseNorm (s : ℤ) x ≤ c s * u (s + d + 2) := by
  choose c _ hc using fun s => slice_bounds d (Fin m) s
  refine ⟨c, fun u f hf hj => ?_⟩
  obtain ⟨x, hx, _⟩ := ConeSum.smoothArray hf
  exact ⟨x, hx, fun s => spectrum_bound (hc s) hf hx (hj _) (Nat.cast_nonneg _)⟩

private theorem fixed_tangent_inputs {u : Budget} {c : ℕ → ℝ}
    (h : ∀ f : Field d m, TorusSmooth f → (∀ i, CellJetBound i (u i) f) →
      ∃ x : PhaseSeq d (PhaseVec (Fin m)), (∀ k, x k = phaseSlice f k) ∧
        ∀ s : ℕ, ModeSobolev (s : ℤ) x ∧ phaseNorm (s : ℤ) x ≤ c s * u (s + d + 2))
    (g : Fin d → Fin d → Field d m) (hg : ∀ i j, TorusSmooth (g i j))
    (hj : ∀ a i j, CellJetBound a (u a) (g i j)) :
    ∃ x : InputIndex d → PhaseSeq d (PhaseGrad d m),
      (∀ a k, x a k = phaseNormal (inputBasis a) (phaseSlice (g a.1 a.2.1) k)) ∧
      ∀ a (s : ℕ), ModeSobolev (s : ℤ) (x a) ∧ phaseNorm (s : ℤ) (x a) ≤ c s * u (s + d + 2) := by
  choose y hy hb using fun a : InputIndex d => h (g a.1 a.2.1) (hg _ _) (fun i => hj i _ _)
  let x (a : InputIndex d) := spectrumNormal a (y a)
  have hx (a : InputIndex d) (k : PhaseMode d) :
      x a k = phaseNormal (inputBasis a) (phaseSlice (g a.1 a.2.1) k) :=
    congrArg (phaseNormal (inputBasis a)) (hy a k)
  refine ⟨x, hx, fun a s => ?_⟩
  have hbasis : ‖inputBasis a‖ = 1 := by unfold inputBasis; split <;> simp [basis]
  have he (k : PhaseMode d) : ‖x a k‖ = ‖y a k‖ := by
    change ‖phaseNormal (inputBasis a) (y a k)‖ = _
    rw [BallExact.normal_norm, hbasis, one_mul]
  simpa only [ModeSobolev, phaseNorm, he] using hb a s

private theorem series_inputCoeff {G : ℕ → ℝ} (ha : KernelAlgebraAt D G)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {C : ℕ → ℕ → ℝ} {e : Frame D} (he : IsFrame e) (a : InputIndex (D + 1))
    {K : Point (D + 1) → Point (D + 1) → W} (hK : Expansion C e K) :
    Expansion (algebraTable G C (fun _ _ => 0) (fun _ => 2)) e
      (fun n θ => inputCoeff n a • K n θ) := by
  apply series_smul D ha C (fun _ => 2) e he (fun z => inputCoeff z.1 a)
    _ _ (fun _ _ _ => rfl) K hK
  · unfold inputCoeff
    split
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) a.1).contDiff.comp contDiff_fst).contDiffOn
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) a.2.1).contDiff.comp contDiff_fst).neg.contDiffOn
  · intro j z hz
    unfold inputCoeff
    split
    · exact normal_factor_bound j a.1 z hz
    · change ‖iteratedFDeriv ℝ j (-(fun z : Point (D + 1) × Point (D + 1) => z.1 a.2.1)) z‖ ≤ 2
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact normal_factor_bound j a.2.1 z hz

private def traceMap (d m : ℕ) : Point d →L[ℝ] PhaseGrad d m →L[ℝ] Vec (NeumannIndex d m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun n => LinearMap.toContinuousLinearMap
        { toFun := fun x => vec fun b => -(phaseContract (tangent n b.1 b.2.1) x b.2.2).re
          map_add' := fun x y => by
            apply PiLp.ext
            intro b
            simp [vec, ← phaseContractCLM_apply, add_comm]
          map_smul' := fun t x => by
            apply PiLp.ext
            intro b
            simp [vec, ← phaseContractCLM_apply, Complex.real_smul] }
      map_add' := fun n p => by
        ext x b
        simp [vec, phaseContract, tangent, add_smul]
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      map_smul' := fun t n => by
        ext x b
        simp [vec, phaseContract, tangent]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }

private theorem traceMap_bound (j : ℕ) (z : Point d × Point d) (hz : z ∈ shell d ×ˢ univ) :
    ‖iteratedFDeriv ℝ j (fun z : Point d × Point d => traceMap d m z.1) z‖ ≤ 2 * ‖traceMap d m‖ := by
  let L := (traceMap d m).comp (ContinuousLinearMap.fst ℝ (Point d) (Point d))
  change ‖iteratedFDeriv ℝ j L z‖ ≤ _
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    change ‖traceMap d m z.1‖ ≤ _
    calc
      _ ≤ ‖traceMap d m‖ * ‖z.1‖ := (traceMap d m).le_opNorm z.1
      _ ≤ ‖traceMap d m‖ * 2 := mul_le_mul_of_nonneg_left hz.1.2.le (norm_nonneg (traceMap d m))
      _ = _ := mul_comm _ _
  | succ j =>
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact ((traceMap d m).opNorm_comp_le (ContinuousLinearMap.fst ℝ (Point d) (Point d))).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.norm_fst_le ℝ (Point d) (Point d)).trans (by norm_num))
          (norm_nonneg _))
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg (traceMap d m))

private theorem neumann_identify {ell : ℝ} {A : Coeff d m} {M : ℕ → ℝ}
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hM : ∀ i, CoefficientBound i (M i) A) (hL : PhaseKernelRep A 1 0 L)
    {g g' : Fin d → Fin d → Field d m} {n : Point d} {v : LiftFunction d m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    (hn : Diophantine n) (hv : NeumannLift A n (liftTangentDatum n g) v)
    (x y T : InputIndex d → PhaseSeq d (PhaseGrad d m))
    (hx : ∀ a k, x a k = phaseNormal (inputBasis a) (phaseSlice (g a.1 a.2.1) k))
    (hy : ∀ a k, y a k = phaseNormal (inputBasis a) (phaseSlice (g' a.1 a.2.1) k))
    (hs : ∀ a, ModeSobolev ((d + 2 : ℕ) + 1 : ℕ) (x a))
    (hT : ∀ a, Tendsto (fun R : ℕ => ballGradient L R n (x a)) atTop (𝓝 (T a))) :
    (fun θ => traceMap d m n (∑ a, inputCoeff n a • phaseSynthesis (T a) θ)) =
        traceTangents n v ∧
      (∑ a, ∑ b, inputCoeff n a * (inputCoeff n b * pairing (y b) (T a))) =
        phasePair (liftTangentDatum n g') (fun θ => v (θ, 0)) := by
  classical
  refine ⟨?_, ?_⟩
  · funext θ
    apply PiLp.ext
    intro b
    have hsum (a) := limit_summable hE.1 hE hA hM hL hn.1 (hs a) (hT a)
    have he := gradient_limit hd hE.1 hA hE hL hn ⟨hg, hv⟩ x T hx hT
    exact reconstruct hv.1 (inputCoeff n) T hsum he b.1 b.2.1 b.2.2 θ
  · let X : PhaseSeq d (PhaseGrad d m) := ∑ a, (inputCoeff n a : ℂ) • x a
    let U : PhaseSeq d (PhaseGrad d m) := ∑ a, (inputCoeff n a : ℂ) • T a
    have hlim : Tendsto (fun R : ℕ => ballGradient L R n X) atTop (𝓝 U) := by
      simpa only [X, U, map_sum, map_smul] using
        (tendsto_finsetSum Finset.univ fun a _ => (hT a).const_smul (inputCoeff n a : ℂ))
    rw [← ConeSum.neumannPair hd hE hA hL hn hg hg' hv (fixed_array x hx n) (fixed_array y hy n) hlim]
    simp only [U, sum_inner, inner_sum, Complex.re_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, pairing_apply]
    simp only [Finset.mul_sum]


private theorem expand {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {C : ℕ → ℕ → ℝ} {e : Frame D} {K : Point (D + 1) → Point (D + 1) → W}
    (h : Expansion C e K) (he : IsFrame e)
    {o : ℕ → ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hp : ∀ (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W]
      [NormedSpace ℝ W] [CompleteSpace W] (e : Frame D) (K₀ : Point (D + 1) × Point (D + 1) → W)
      (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W)
      (K : Point (D + 1) → Point (D + 1) → W), IsFrame e →
        KernelSeries C e K₀ B K →
        PhaseExpansion (fun l s => c l s * ∑ i ∈ Finset.range (o l s), ∑ N ∈ Finset.range (o l s), |C i N|) K)
    {C' : ℕ → ℕ → ℝ}
    (hb : ∀ l s, c l s * (∑ j ∈ Finset.range (o l s), ∑ N ∈ Finset.range (o l s), |C j N|) ≤ C' l s) :
    PhaseExpansion C' K := by
  obtain ⟨K₀, B, h⟩ := h
  exact PhaseExpansionProof.estimate_mono (hp C W e K₀ B K he h) hb

private theorem layers (D m : ℕ) (hD : 1 ≤ D) : LayerPhaseEstimate D m := by
  classical
  let d := D + 1
  let I := InputIndex d
  let V := PhaseGrad d m
  have hd : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨oP, cP, hP⟩ := RegPhaseExpansion.proof D hD
  obtain ⟨rO, hout⟩ :=
    (Order.Outputs.of_inputs (Order.BallPole.of_inputs RegPoleValue.proof) Order.Series.proof) D m hD
  obtain ⟨cS, _, hS⟩ := Order.Synthesis.proof D
  obtain ⟨G, _, hG⟩ := Order.KernelAlgebra.proof D
  obtain ⟨cI, hI⟩ := fixed_inputs d m
  let rI (s : ℕ) := s + d + 2
  let rPair j N := (Finset.range (j + 1)).sup fun i =>
    (Finset.range (N + 1)).sup fun l => max (rO 0 i l) (rI (rO 0 i l))
  let r j N := max (synthesisOrder D rO rI j N) (max (rI 0) (rPair j N))
  let o l s := (Finset.range (oP l s)).sup fun j =>
    (Finset.range (oP l s)).sup (r j)
  refine ⟨o, fun ell => ?_⟩
  by_cases he : 0 < ell
  · obtain ⟨C₀, hout⟩ := hout ell he
    let X (u : Budget) (s : ℕ) : ℝ := cI s * u (rI s)
    let CO (u : Budget) s j N := C₀ s j N (u (rO s j N)) (X u (rO s j N))
    let CS (u : Budget) := synthesisTable D cS (CO u)
    let CP (u : Budget) j N := X u 0 * |CO u 0 j N|
    let alg (C : ℕ → ℕ → ℝ) (a : ℝ) := algebraTable G C (fun _ _ => 0) (fun _ => a)
    let CN (u : Budget) j N := (Fintype.card I : ℝ) * |alg (CS u) 2 j N|
    let CT (u : Budget) := alg (CN u) (2 * ‖traceMap d m‖)
    let CQ (u : Budget) j N :=
      (Fintype.card I : ℝ) * |alg (fun i l => (Fintype.card I : ℝ) * |alg (CP u) 2 i l|) 2 j N|
    let C (u : Budget) j N := |CS u j N| + |CP u j N| + |CT u j N| + |CQ u j N|
    have hLocal (j N) : TableLocal j N (r j N) C := by
      have hzero := TableLocal.const j N (r j N) (fun _ _ => 0)
      have hfactor (a : ℝ) (i : ℕ) (_ : i ≤ j) : Depends (r j N) (fun _ => a) := Depends.const _ _
      have hsyn : TableLocal j N (r j N) CS :=
        synthesisLocal D rO rI (le_max_left _ _) cS C₀ (fun s t => cI s * t)
      have hpair : TableLocal j N (r j N) CP := by
        intro i hi l hl
        have hmax : max (rO 0 i l) (rI (rO 0 i l)) ≤ r j N := by
          have hm : max (rO 0 i l) (rI (rO 0 i l)) ≤
              (Finset.range (N + 1)).sup (fun l => max (rO 0 i l) (rI (rO 0 i l))) :=
            Finset.le_sup (f := fun l => max (rO 0 i l) (rI (rO 0 i l)))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
          have hpair : _ ≤ rPair j N :=
            Finset.le_sup (f := fun i => (Finset.range (N + 1)).sup
              (fun l => max (rO 0 i l) (rI (rO 0 i l)))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
          exact hm.trans (hpair.trans ((le_max_right _ _).trans (le_max_right _ _)))
        have horder := (le_max_left (rO 0 i l) (rI (rO 0 i l))).trans hmax
        have hrI : rI 0 ≤ r j N := (le_max_left _ _).trans (le_max_right _ _)
        have hInput := (le_max_right (rO 0 i l) (rI (rO 0 i l))).trans hmax
        exact Depends.apply₂ (fun x y : ℝ => x * |y|)
          (Depends.apply (fun t : ℕ => cI 0 * t) _ (Depends.entry hrI))
          (Depends.apply₂ (fun a b : ℕ => C₀ 0 i l a (cI (rO 0 i l) * b))
            (Depends.entry horder) (Depends.entry hInput))
      have hn : TableLocal j N (r j N) CN := (hsyn.algebra G hzero (hfactor 2)).sum _
      have ht : TableLocal j N (r j N) CT := hn.algebra G hzero (hfactor _)
      have hq₁ := (hpair.algebra G hzero (hfactor 2)).sum (Fintype.card I : ℝ)
      have hq : TableLocal j N (r j N) CQ := (hq₁.algebra G hzero (hfactor 2)).sum _
      intro i hi l hl
      exact Depends.apply₂ (fun x y : ℝ => x + |y|)
        (Depends.apply₂ (fun x y : ℝ => x + |y|)
          (Depends.apply₂ (fun x y : ℝ => |x| + |y|) (hsyn i hi l hl) (hpair i hi l hl))
          (ht i hi l hl)) (hq i hi l hl)
    refine ⟨fun l s t => |cP l s| * ∑ j ∈ Finset.range (oP l s), ∑ N ∈ Finset.range (oP l s),
      tableBound (r j N) (fun u => C u j N) t, ?_⟩
    intro M A hE hA hM
    let u := layerBudget M
    have hu := budget_coefficient hM
    obtain ⟨e, hf⟩ := exists_frame D
    obtain ⟨L, hL⟩ := exists_kernel hE hA hu
    have hout := hout (fun i => u i) (X u) A L e hA hE hu hL hf
    have hExpand {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        {K : Point d → Point d → W} (h : Expansion (C u) e K) :
        PhaseExpansion (fun l s => |cP l s| * ∑ j ∈ Finset.range (oP l s),
          ∑ N ∈ Finset.range (oP l s), tableBound (r j N) (fun u => C u j N) (M (o l s))) K := by
      apply expand h hf hP
      intro l s
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun N hN => ?_) (abs_nonneg _))
      have hr : r j N ≤ o l s := (Finset.le_sup hN).trans
        (Finset.le_sup (f := fun j => (Finset.range (oP l s)).sup (r j)) hj)
      rw [abs_of_nonneg (by dsimp [C]; positivity)]
      exact le_tableBound (hLocal j N j le_rfl N le_rfl)
        (fun i hi => layerBudget_le M (hi.trans hr))
    constructor
    · intro f f' hfs hfs' hb
      obtain ⟨x, hx, hxb⟩ := hI u f hfs (budget_jet fun i => (hb i).1)
      obtain ⟨y, hy, hyb⟩ := hI u f' hfs' (budget_jet fun i => (hb i).2)
      obtain ⟨S, B, T, hT, hlim⟩ := hout.1 x hxb
      obtain ⟨S', B', hk⟩ := hS (CO u) _ _ realPart e S B T realPart_bound hf hT
      have hy' : ‖pairing y‖ ≤ X u 0 := (pairing_bound y).trans (by
        rw [RegOutputsAux.norm_eq_phaseNorm]
        exact (hyb 0).2)
      have hp := phase_constant hT (pairing y) hy'
      refine ⟨fun n θ => realPart (phaseSynthesis (T n) θ), fun n => pairing y (T n),
        hExpand (series_mono ⟨S', B', hk⟩ (fun j N => ?_)),
        hExpand (series_mono hp (fun j N => ?_)), ?_⟩
      · dsimp [C]
        linarith [le_abs_self (CS u j N), abs_nonneg (CP u j N), abs_nonneg (CT u j N),
          abs_nonneg (CQ u j N)]
      · dsimp [C, CP]
        linarith [le_abs_self (CP u j N), abs_nonneg (CS u j N), abs_nonneg (CT u j N),
          abs_nonneg (CQ u j N)]
      · intro n v hn hv
        have hcoeff := phase_limit hd hE hA hL hn ⟨hfs, hv⟩ hx (hlim n hn.1)
        exact ⟨funext fun θ => PiLp.ext fun α =>
          phase_invert (PhaseFaceJet.proof A n v hA hv.1).1 hcoeff θ α,
          ConeSum.dirichletPair hd hE hA hL hn hfs hfs' hv hx hy (hlim n hn.1)⟩
    · intro g g' hg hg' hb
      obtain ⟨x, hx, hxb⟩ := fixed_tangent_inputs (hI u) g hg (fun a i j =>
        budget_jet (fun t => (hb t i j).1) a)
      obtain ⟨y, hy, hyb⟩ := fixed_tangent_inputs (hI u) g' hg' (fun a i j =>
        budget_jet (fun t => (hb t i j).2) a)
      choose S B T hT hlim using fun a : I => hout.2 (x a) (hxb a)
      let k (a : I) (n θ : Point d) := inputCoeff n a • phaseSynthesis (T a n) θ
      have hk (a : I) : Expansion (alg (CS u) 2) e (k a) := by
        obtain ⟨S', B', hk⟩ := hS (CO u) V V (LinearMap.id (R := ℝ)) e (S a) (B a) (T a)
          (fun _ => le_rfl) hf (hT a)
        exact series_inputCoeff hG hf a ⟨S', B', hk⟩
      have hsum := series_sum D hG _ e hf Finset.univ k (fun a _ => hk a)
      have ht := series_map D hG (CN u) (fun _ => 2 * ‖traceMap d m‖) e hf
        (fun z => traceMap d m z.1) ((traceMap d m).contDiff.comp contDiff_fst).contDiffOn
        (fun j z hz => traceMap_bound j z hz) (fun _ _ _ => rfl) _ (by
          simpa only [Finset.card_univ] using hsum)
      let p (a b : I) (n : Point d) := inputCoeff n b * pairing (y b) (T a n)
      have hp (a b : I) : Expansion (alg (CP u) 2) e (fun n _ => p a b n) := by
        have hy' : ‖pairing (y b)‖ ≤ X u 0 := (pairing_bound (y b)).trans (by
          rw [RegOutputsAux.norm_eq_phaseNorm]
          exact (hyb b 0).2)
        exact series_inputCoeff hG hf b (phase_constant (hT a) (pairing (y b)) hy')
      let q (a : I) (n : Point d) := inputCoeff n a * ∑ b, p a b n
      have hq (a : I) :
          Expansion (alg (fun j N => (Fintype.card I : ℝ) * |alg (CP u) 2 j N|) 2) e
            (fun n _ => q a n) := by
        have hs := series_sum D hG _ e hf Finset.univ
          (fun b n (_ : Point d) => p a b n) (fun b _ => hp a b)
        exact series_inputCoeff hG hf a (by simpa only [Finset.card_univ] using hs)
      have hqsum : Expansion (CQ u) e (fun n _ => ∑ a, q a n) := by
        simpa only [Finset.card_univ] using series_sum D hG _ e hf Finset.univ
          (fun a n (_ : Point d) => q a n) (fun a _ => hq a)
      refine ⟨fun n θ => traceMap d m n (∑ a, k a n θ), fun n => ∑ a, q a n,
        hExpand (series_mono ht (fun j N => ?_)), hExpand (series_mono hqsum (fun j N => ?_)), ?_⟩
      · dsimp [C]
        linarith [le_abs_self (CT u j N), abs_nonneg (CS u j N), abs_nonneg (CP u j N),
          abs_nonneg (CQ u j N)]
      · dsimp [C]
        linarith [le_abs_self (CQ u j N), abs_nonneg (CS u j N), abs_nonneg (CP u j N),
          abs_nonneg (CT u j N)]
      · intro n v hn hv
        simpa only [k, q, p, phasePair, Finset.mul_sum] using
          neumann_identify hd hE hA hu hL hg hg' hn hv x y (fun a => T a n) hx hy
            (fun a => (hxb a _).1) (fun a => hlim a n hn.1)
  · exact ⟨fun _ _ _ => 0, fun _ _ hE => (he hE.1).elim⟩

end BoundaryLayers.LayerExpansion

namespace BoundaryLayers

public theorem PointExpansion.Layers.main : PointExpansion.Layers.Stmt :=
  LayerExpansion.layers

end BoundaryLayers
