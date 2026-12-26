/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.BdryExpansionEnergy
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Microscopic Hessian and gradient traces. PROOF §5.3 uses the multiplicative
trace mechanism of KLS L2217–2225 and supplies the full gradient for SZ16 L260–277. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers
namespace ExpansionTraceEstimate

open ExpansionEstimate

variable {d m : ℕ}

private theorem smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) {x : Point d}
    (hx : x ∈ S) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨V, hV, hSV, hf⟩ := hf
  exact hf.contDiffAt (hV.mem_nhds (hSV hx))

private theorem fderivSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) :
    SmoothNear S (fderiv ℝ f) := by
  obtain ⟨V, hV, hSV, hf⟩ := hf
  exact ⟨V, hV, hSV, hf.fderiv_of_isOpen hV (by simp)⟩

private theorem referenceClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

private def pack {ι : Type*} [Fintype ι] :
    (Point d →L[ℝ] Vec ι) →L[ℝ] Vec (Fin d × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => vec fun i => L (basis i.1) i.2
      map_add' := by intro L M; ext i; rfl
      map_smul' := by intro c L; ext i; rfl }

private theorem pack_smooth {ι : Type*} [Fintype ι] {S : Set (Point d)}
    {f : Point d → Vec ι} (hf : SmoothNear S f) :
    SmoothNear S (pack ∘ fderiv ℝ f) := by
  obtain ⟨V, hV, hSV, hf⟩ := fderivSmooth hf
  exact ⟨V, hV, hSV, pack.contDiff.comp_contDiffOn hf⟩

private theorem pack_derivative_bound {ι : Type*} [Fintype ι] {S : Set (Point d)}
    {f : Point d → Vec ι} (hf : SmoothNear S f) {x : Point d} (hx : x ∈ S) :
    ‖fderiv ℝ (pack ∘ fderiv ℝ f) x‖ ≤
      ‖(pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _)‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hs := ((smoothAt hf hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [(pack.hasFDerivAt.comp x hs.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])

private def divergenceMap (d m : ℕ) :
    (Point d →L[ℝ] Vec (Fin d × Fin m)) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ∑ i, vec fun α => L (basis i) (i, α)
      map_add' := by
        intro L M
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ext α
        rfl
      map_smul' := by
        intro c L
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ext α
        rfl }

private theorem divergence_eq {S : Set (Point d)} {G : FluxField d m}
    (hG : SmoothNear S G) {x : Point d} (hx : x ∈ S) :
    fluxDiv G x = divergenceMap d m (fderiv ℝ G x) := by
  have hdiff := (smoothAt hG hx).differentiableAt (by simp)
  let row (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => vec fun α => v (i, α)
        map_add' := by intro L M; ext α; rfl
        map_smul' := by intro c L; ext α; rfl }
  change (∑ i, fderiv ℝ (row i ∘ G) x (basis i)) =
    ∑ i, vec fun α => fderiv ℝ G x (basis i) (i, α)
  apply Finset.sum_congr rfl
  intro i _
  rw [((row i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
  rfl

private theorem divergence_smooth {S : Set (Point d)} {G : FluxField d m}
    (hG : SmoothNear S G) : SmoothNear S (fluxDiv G) := by
  obtain ⟨V, hV, hSV, hG⟩ := hG
  refine ⟨V, hV, hSV, ?_⟩
  have hD := (divergenceMap d m).contDiff.comp_contDiffOn
    (hG.fderiv_of_isOpen hV (m := ∞) (by simp))
  exact hD.congr (fun x hx => divergence_eq ⟨V, hV, subset_rfl, hG⟩ hx)

private theorem divergence_lp {Ω : Domain d} {G : FluxField d m}
    (hs : SmoothNear (closure Ω.interior) G) (hG : MemLp (fderiv ℝ G) 2 (bulk Ω)) :
    LpBound 2 (bulk Ω) (fluxDiv G) (‖divergenceMap d m‖ * normLp 2 (bulk Ω) (fderiv ℝ G)) := by
  have hg := bulk_lp (Ω := Ω) (smooth_continuous (divergence_smooth hs))
  have hcl : ∀ᵐ x ∂bulk Ω, x ∈ closure Ω.interior := by
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem (μ := volume) (isClosed_closure (s := Ω.interior)).measurableSet)
  apply lp_dominated hg.aestronglyMeasurable hG (norm_nonneg (divergenceMap d m))
  filter_upwards [hcl] with x hx
  rw [divergence_eq hs hx]
  exact (divergenceMap d m).le_opNorm _

private theorem periodic_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (j : ℕ) :
    ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  let box := univ.pi fun _ : Fin d => Icc (0 : ℝ) 1
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hK : IsCompact (e ⁻¹' box) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (hf.continuous_iteratedFDeriv (m := j) (by simp)).norm.continuousOn
  refine ⟨max B 0, le_max_right .., fun x => ?_⟩
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  have heq : (fun t => f (t + lattice z)) = f := funext fun t => hp t z
  rw [← iteratedFDeriv_comp_add_right, heq]
  exact (hB (mem_image_of_mem _ (fun i _ => Ico_subset_Icc_self (hy i)))).trans (le_max_left ..)

private theorem coefficient_jet (A : Coeff d m) (hA : SmoothCoefficients A) :
    ∃ M ≥ 0, ∀ ε > 0, ∀ S : Set (Point d),
      SmoothCoeffNear S (oscillating A ε) ∧ ScaledCoeffBound 1 ε S M (oscillating A ε) := by
  classical
  have hb (w : (Fin d × Fin d × Fin m × Fin m) × Fin 2) :
      ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ (w.2 : ℕ)
        (fun y => A y w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2) x‖ ≤ B := by
    rcases w with ⟨⟨i, j, α, β⟩, k⟩
    exact periodic_jet (hA.2 i j α β)
      (fun x z => congrFun (congrFun (congrFun (congrFun (hA.1 x z) i) j) α) β) k
  choose M hM0 hM using hb
  refine ⟨∑ w, M w, Finset.sum_nonneg (fun w _ => hM0 w), fun ε hε S => ?_⟩
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)
  have hL : ‖L‖ ≤ ε⁻¹ := by
    dsimp [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  refine ⟨fun i j α β => globalSmoothNear ((hA.2 i j α β).comp L.contDiff), ?_⟩
  intro i j α β k hk x _
  let w : (Fin d × Fin d × Fin m × Fin m) × Fin 2 :=
    (⟨i, j, α, β⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
  let a : Point d → ℝ := fun y => A y i j α β
  change ε ^ k * ‖iteratedFDeriv ℝ k (a ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (hA.2 i j α β) x (by simp)]
  calc
    _ ≤ ε ^ k * (‖iteratedFDeriv ℝ k a (L x)‖ * ‖L‖ ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k a (L x)) (fun _ : Fin k => L)
    _ ≤ ε ^ k * (M w * ε⁻¹ ^ k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hM w _) (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (hM0 w))
        (by positivity)
    _ = M w := by
      rw [inv_pow]
      field_simp
    _ ≤ _ := Finset.single_le_sum (fun v _ => hM0 v) (Finset.mem_univ w)

private theorem mem_two {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {B : ℝ} (h : LpBound 2 μ f B) : MemLp f 2 μ := by
  simpa only [exponent, ENNReal.ofReal_ofNat] using h.1

private theorem lp_add {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) :
    normLp 2 μ (f + g) ≤ normLp 2 μ f + normLp 2 μ g := by
  simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using
    (lpNorm_add_le (g := g) hf (by norm_num))

private theorem lp_sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) :
    normLp 2 μ (f - g) ≤ normLp 2 μ f + normLp 2 μ g := by
  simpa only [sub_eq_add_neg, normLp, lpNorm_neg, exponent, ENNReal.ofReal_ofNat] using
    (lpNorm_add_le (g := -g) hf (by norm_num))

private theorem hessian_expansion (hH2 : GlobalSmoothH2.Stmt)
    (energy : BdryExpansionEnergy.Stmt) (equation : BdryExpansionEquation.Stmt)
    (residual : BdryResidualBounds.Stmt) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {ell ell₀ : ℝ} {χ : Corrector d m} {Φ : FluxPotential d m}
    (hd : 2 ≤ d) (hA : Elliptic ell A) (hH : Elliptic ell₀ (fun _ => H))
    (hAs : SmoothCoefficients A) (hχ : IsCorrector A χ) (hΦ : HasFluxPotential A H χ Φ) :
    ∃ C > 0, ∀ {ε M bc U F u u₀ f},
      BdryExpansionProblem Ω bc A H χ U ε F u u₀ → BdrySmoothingBounds Ω ε M u₀ f →
      LpBound 2 (bulk Ω) (hessian (bdryExpansion u u₀ U f))
        (C * bdryLog ε ^ 2 * (M + normLp 2 (bulk Ω) F)) := by
  obtain ⟨K, hK, coeff⟩ := coefficient_jet A hAs
  obtain ⟨C₂, hC₂, h₂⟩ := hH2 (m := m) Ω ell K hd hA.1 hK
  have hC₂R : 0 < (C₂ : ℝ) := by exact_mod_cast hC₂
  obtain ⟨Cₑ, hCₑ, hₑ⟩ := energy Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  obtain ⟨Cᵣ, hCᵣ, hᵣ⟩ := residual Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  let D := ‖divergenceMap d m‖
  refine ⟨C₂ * ((3 + D) * Cᵣ + Cₑ), by dsimp [D]; positivity, ?_⟩
  intro ε M bc U F u u₀ f hp hf
  have ⟨hε, hε₁, _, _, _, _⟩ := hp
  let w := bdryExpansion u u₀ U f
  let G := bdryResidual A H ε U u₀ f
  let P := bdryResidualSource A H ε U f
  let L := bdryLog ε
  let T := M + normLp 2 (bulk Ω) F
  have hL : 1 ≤ L := log_one_le hε hε₁
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLL : L ≤ L ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0]
  have hM := (lp_nonneg _ _).trans hf.2.2.1.2
  have hT : 0 ≤ T := add_nonneg hM (lp_nonneg _ _)
  obtain ⟨hw, hG, hP, hwEq, hwFace, _⟩ := equation Ω A H χ U ε bc F u u₀ f hd hAs hp hf.1
  obtain ⟨hGlp, hdGlp, hPlp⟩ := hᵣ ε M bc U F u u₀ f hp hf
  have hwlp := hₑ ε M bc U F u u₀ f hp hf
  have hDiv := divergence_lp hG (mem_two hdGlp)
  have hStrong : LpBound 2 (bulk Ω) (P - fluxDiv G) ((1 + D) * Cᵣ * L * T) := by
    refine ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using
      (mem_two hPlp).sub (mem_two hDiv), ?_⟩
    calc
      _ ≤ normLp 2 (bulk Ω) P + normLp 2 (bulk Ω) (fluxDiv G) := lp_sub (mem_two hPlp)
      _ ≤ Cᵣ * L * T + D * (Cᵣ * L * T) := by
        exact add_le_add hPlp.2 (hDiv.2.trans (mul_le_mul_of_nonneg_left hdGlp.2 (norm_nonneg (divergenceMap d m))))
      _ = _ := by ring
  obtain ⟨hAsε, hAjet⟩ := coeff ε hε (closure Ω.interior)
  have h := h₂ Ω.interior Ω.normal (referenceClass Ω) bc ε (oscillating A ε)
    (P - fluxDiv G) w G hε hε₁ (oscillating_elliptic hA ε) hAsε hAjet hw
    (smooth_diff hP (divergence_smooth hG)) hG hwEq hwFace
    (mem_two hStrong) (mem_two hGlp) (mem_two hdGlp) (mem_two hwlp)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ C₂ * ((1 + D) * Cᵣ * L * T + Cᵣ * L * T +
        ε⁻¹ * (ε * (Cᵣ * L * T) + Cₑ * ε * L ^ 2 * T)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hStrong.2 hdGlp.2)
          (mul_le_mul_of_nonneg_left (add_le_add hGlp.2 hwlp.2) (inv_nonneg.mpr hε.le))) hC₂R.le
    _ = C₂ * (((3 + D) * Cᵣ) * L * T + Cₑ * L ^ 2 * T) := by
      field_simp; ring
    _ ≤ C₂ * (((3 + D) * Cᵣ) * L ^ 2 * T + Cₑ * L ^ 2 * T) := by
      gcongr
    _ = _ := by ring

private theorem homogenized_hessian (hH2 : GlobalSmoothH2.Stmt)
    (smoothing : BdrySmoothGradient.Stmt) (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (hd : 2 ≤ d) (hH : Elliptic ell (fun _ => H)) :
    ∃ C > 0, ∀ {bc F u₀}, SmoothNear (closure Ω.interior) F →
      BdryTestSolution Ω bc (fun _ => H) F u₀ →
      LpBound 2 (bulk Ω) (hessian u₀) (C * normLp 2 (bulk Ω) F) := by
  obtain ⟨Cₛ, hCₛ, hₛ⟩ := smoothing Ω H ell hd hH
  have hs : SmoothCoefficients (fun _ => H : Coeff d m) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  obtain ⟨K, hK, coeff⟩ := coefficient_jet _ hs
  obtain ⟨C₂, hC₂, h₂⟩ := hH2 (m := m) Ω ell K hd hH.1 hK
  have hC₂R : 0 < (C₂ : ℝ) := by exact_mod_cast hC₂
  refine ⟨C₂ * (1 + 2 * Cₛ), by positivity, ?_⟩
  intro bc F u₀ hF hu
  let T := normLp 2 (bulk Ω) F
  -- Smoothing at unit scale bounds the homogenized gradient before the H² estimate.
  obtain ⟨hFlp, f, _, hf⟩ := hₛ 1 bc F u₀ zero_lt_one le_rfl hF hu
  have hs₀ := hf.2.1
  have hs₁ := hf.2.2.1
  have hG₀ : MemLp (gradVec u₀) 2 (bulk Ω) :=
    bulk_lp (smooth_continuous (grad_smooth hu.1))
  have hGrad : normLp 2 (bulk Ω) (gradVec u₀) ≤ 2 * Cₛ * T := by
    calc
      _ = normLp 2 (bulk Ω) (f - (f - gradVec u₀)) := by rw [sub_sub_cancel]
      _ ≤ normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) (f - gradVec u₀) :=
        lp_sub ((mem_two hs₁).mono_measure Measure.restrict_le_self)
      _ ≤ Cₛ * T + 1 * (Cₛ * T) :=
        add_le_add ((restrict_lp (S := Ω.interior) (mem_two hs₁)).trans hs₁.2) hs₀.2
      _ = _ := by ring
  have ⟨hAs, hAb⟩ := coeff 1 zero_lt_one (closure Ω.interior)
  have hzFace : normalFlux Ω.normal (0 : FluxField d m) = 0 := by
    funext x
    have hr (i : Fin d) : fluxRow (0 : FluxField d m) i x = 0 := by ext α; rfl
    simp [normalFlux, hr]
  have h0 : SmoothNear (closure Ω.interior) (0 : FluxField d m) :=
    globalSmoothNear (by simpa only [Pi.zero_def] using contDiff_const (c := (0 : Vec (Fin d × Fin m))))
  have hz : (fderiv ℝ (0 : FluxField d m)) = 0 := by funext x; simp
  have hdz : MemLp (fun x => fderiv ℝ (0 : FluxField d m) x) 2 (bulk Ω) := by
    change MemLp (fderiv ℝ (0 : FluxField d m)) 2 (bulk Ω)
    rw [hz]
    exact MemLp.zero (α := Point d) (ε := Point d →L[ℝ] Vec (Fin d × Fin m))
      (μ := bulk Ω) (p := 2)
  have hG : MemLp (0 : FluxField d m) 2 (bulk Ω) :=
    MemLp.zero (α := Point d) (ε := Vec (Fin d × Fin m)) (μ := bulk Ω) (p := 2)
  have h : LpBound 2 (bulk Ω) (hessian u₀)
      ((C₂ : ℝ) * (T + normLp 2 (bulk Ω) (gradVec u₀))) := by
    have hh := h₂ Ω.interior Ω.normal (referenceClass Ω) bc 1 (fun _ => H) F u₀ 0
      zero_lt_one le_rfl hH hAs hAb hu.1 hF h0 hu.2.1
      (by cases bc <;> simpa only [hzFace, boundary] using hu.2.2.1) hFlp
      hG hdz hG₀
    change LpBound 2 (bulk Ω) (hessian u₀) ((C₂ : ℝ) *
      (T + normLp 2 (bulk Ω) (fderiv ℝ (0 : FluxField d m)) +
        (1 : ℝ)⁻¹ * (normLp 2 (bulk Ω) (0 : FluxField d m) +
          normLp 2 (bulk Ω) (gradVec u₀)))) at hh
    simpa only [hz, normLp, lpNorm_zero, add_zero, inv_one, one_mul, zero_add] using hh
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ (C₂ : ℝ) * (T + 2 * Cₛ * T) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hGrad) hC₂R.le
    _ = _ := by change _ = (C₂ : ℝ) * (1 + 2 * Cₛ) * T; ring

private theorem pack_bulk {ι : Type*} [Fintype ι] {Ω : Domain d}
    {f : Point d → Vec ι} (hf : SmoothNear (closure Ω.interior) f)
    (hdf : MemLp (fderiv ℝ f) 2 (bulk Ω)) :
    LpBound 2 (bulk Ω) (pack ∘ fderiv ℝ f)
      (‖(pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _)‖ * normLp 2 (bulk Ω) (fderiv ℝ f)) :=
  lp_dominated
    (bulk_lp (smooth_continuous (pack_smooth hf))).aestronglyMeasurable hdf
    (norm_nonneg (pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _))
    (ae_of_all _ fun x => (pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _).le_opNorm (fderiv ℝ f x))

private theorem pack_derivative_lp {ι : Type*} [Fintype ι] {Ω : Domain d}
    {f : Point d → Vec ι} (hf : SmoothNear (closure Ω.interior) f)
    (h₂f : MemLp (iteratedFDeriv ℝ 2 f) 2 (bulk Ω)) :
    LpBound 2 (bulk Ω) (fderiv ℝ (pack ∘ fderiv ℝ f))
      (‖(pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _)‖ * normLp 2 (bulk Ω) (iteratedFDeriv ℝ 2 f)) := by
  have hm := bulk_lp (Ω := Ω) (smooth_continuous (fderivSmooth (pack_smooth hf)))
  apply lp_dominated hm.aestronglyMeasurable h₂f
    (norm_nonneg (pack : (Point d →L[ℝ] Vec ι) →L[ℝ] _))
  refine (ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_mem (μ := volume) (isClosed_closure (s := Ω.interior)).measurableSet)).mono ?_
  exact fun x hx => pack_derivative_bound hf hx

private theorem trace_bound {Ω : Domain d} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : Point d → E}
    {ε C B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hv : MemLp v 2 (surface Ω))
    (htrace : normLp 2 (surface Ω) v ^ 2 ≤ C *
      (normLp 2 (bulk Ω) v * normLp 2 (bulk Ω) (fderiv ℝ v) + normLp 2 (bulk Ω) v ^ 2))
    (hbulk : normLp 2 (bulk Ω) v ≤ ε * B)
    (hder : normLp 2 (bulk Ω) (fderiv ℝ v) ≤ B) :
    LpBound 2 (surface Ω) v (Real.sqrt (2 * C) * Real.sqrt ε * B) := by
  refine ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using hv, ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ C * (normLp 2 (bulk Ω) v * normLp 2 (bulk Ω) (fderiv ℝ v) +
        normLp 2 (bulk Ω) v ^ 2) := htrace
    _ ≤ C * ((ε * B) * B + (ε * B) ^ 2) := by
      gcongr <;> apply lp_nonneg
    _ ≤ C * ((ε * B) * B + (ε * B) * B) := by
      rw [pow_two]
      gcongr
      exact mul_le_of_le_one_left hB hε₁
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * C), Real.sq_sqrt hε.le]
      ring

private theorem affineSmooth (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affine k β) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const

private theorem affineCoord (i k : Fin d) (α β : Fin m) (x : Point d) :
    derivCoord i (affine k β) x α = (if i = k then 1 else 0) * (if α = β then 1 else 0) := by
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  change fderiv ℝ L x (basis i) α = _
  rw [L.fderiv]
  by_cases hik : i = k <;> simp [L, basis, PiLp.single_apply, eq_comm, hik]

private theorem grad_sub {v w : Field d m} {x : Point d}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    gradVec (v - w) x = gradVec v x - gradVec w x := by
  change pack (fderiv ℝ (v - w) x) = pack (fderiv ℝ v x) - pack (fderiv ℝ w x)
  rw [fderiv_sub hv hw, map_sub]

private theorem shift_bound {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {ell : ℝ} {χ : Corrector d m} {Φ : FluxPotential d m}
    (dirichlet : BdryDirichletRemainder.Stmt) (neumann : BdryNeumannRemainder.Stmt)
    (hd : 2 ≤ d) (hA : Elliptic ell A) (hAs : SmoothCoefficients A)
    (hχ : IsCorrector A χ) (hΦ : HasFluxPotential A H χ Φ) :
    ∃ C > 0, ∀ {ε bc U}, 0 < ε → ε ≤ 1 → IsBdryCorrector Ω bc A H χ ε U →
      ∀ k β x, x ∈ closure Ω.interior →
        ‖bdryShift U k β x‖ ≤ C * ε * bdryLog ε ∧ ‖gradVec (bdryShift U k β) x‖ ≤ C := by
  classical
  obtain ⟨CD, hCD, hD⟩ := dirichlet Ω A ell χ H hd hA hAs hχ
  obtain ⟨CN, hCN, hN⟩ := neumann Ω A ell χ H Φ hd hA hAs hχ hΦ
  have hb (w : (Fin d × Fin m) × Fin 2) :
      ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ (w.2 : ℕ) (χ w.1.1 w.1.2) x‖ ≤ B :=
    periodic_jet (hχ w.1.1 w.1.2).1 (hχ w.1.1 w.1.2).2.1 w.2
  choose B hB0 hB using hb
  let K := ∑ w, B w
  have hK : 0 ≤ K := Finset.sum_nonneg fun w _ => hB0 w
  let P := ‖(pack : (Point d →L[ℝ] Value m) →L[ℝ] _)‖
  refine ⟨CD + CN + K + P * K, by dsimp [P]; positivity, ?_⟩
  intro ε bc U hε hε₁ hU k β x hx
  let R := bdryRemainder χ U ε k β
  let S := bdryShift U k β
  let c := χ k β
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)
  have hlog := log_one_le hε hε₁
  have hR : ‖R x‖ ≤ (CD + CN) * ε * bdryLog ε ∧ ‖gradVec R x‖ ≤ CD + CN := by
    cases bc
    · have h := hD ε U hε hε₁ hU k β x hx
      refine ⟨h.1.trans ?_, h.2.1.trans (le_add_of_nonneg_right hCN.le)⟩
      calc
        CD * ε ≤ (CD + CN) * ε := by gcongr; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
    · have h := hN ε U hε hε₁ hU k β x hx
      exact ⟨h.1.trans (by gcongr; linarith), h.2.1.trans (le_add_of_nonneg_left hCD.le)⟩
  have hχ₀ : ‖c (L x)‖ ≤ K := by
    have h := (hB ((k, β), 0) (L x)).trans
      (Finset.single_le_sum (fun w _ => hB0 w) (Finset.mem_univ ((k, β), (0 : Fin 2))))
    simpa only [Fin.val_zero, norm_iteratedFDeriv_zero] using h
  have hχ₁ : ‖fderiv ℝ c (L x)‖ ≤ K := by
    have h := (hB ((k, β), 1) (L x)).trans
      (Finset.single_le_sum (fun w _ => hB0 w) (Finset.mem_univ ((k, β), (1 : Fin 2))))
    simpa using h
  have hS : S = R + ε • (c ∘ L) := by
    funext y
    change U k β y - affine k β y =
      U k β y - (affine k β y + ε • c (L y)) + ε • c (L y)
    abel
  have hcd := (hχ k β).1.differentiable (by simp)
  have hRdiff : DifferentiableAt ℝ R x :=
    ((smoothAt (hU k β).1 hx).differentiableAt (by simp)).sub
      (((affineSmooth k β).differentiable (by simp) x).add
        ((hcd (L x)).comp x L.differentiableAt |>.const_smul ε))
  have hG : gradVec S x = gradVec R x + gradVec c (L x) := by
    have hscale : HasFDerivAt (ε • (c ∘ L)) (fderiv ℝ c (L x)) x := by
      have he := ((hcd (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul ε
      convert he using 1
      ext y α
      change (fderiv ℝ c (L x) y) α = (ε • fderiv ℝ c (L x) (ε⁻¹ • y)) α
      rw [map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    change pack (fderiv ℝ S x) = pack (fderiv ℝ R x) + pack (fderiv ℝ c (L x))
    rw [hS, (hRdiff.hasFDerivAt.add hscale).fderiv, map_add]
  constructor
  · change ‖S x‖ ≤ _
    rw [hS]
    calc
      _ ≤ ‖R x‖ + ε * ‖c (L x)‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hε.le] using norm_add_le (R x) (ε • c (L x))
      _ ≤ (CD + CN) * ε * bdryLog ε + ε * K :=
        add_le_add hR.1 (mul_le_mul_of_nonneg_left hχ₀ hε.le)
      _ ≤ (CD + CN) * ε * bdryLog ε + ε * K * bdryLog ε := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hε.le hK) hlog)
      _ = (CD + CN + K) * ε * bdryLog ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg
          (pack : (Point d →L[ℝ] Value m) →L[ℝ] _)) hK)) hε.le)
        (zero_le_one.trans hlog)
  · change ‖gradVec S x‖ ≤ _
    rw [hG]
    calc
      _ ≤ ‖gradVec R x‖ + ‖gradVec c (L x)‖ := norm_add_le _ _
      _ ≤ CD + CN + P * K := by
        exact add_le_add hR.2 ((pack.le_opNorm (fderiv ℝ c (L x))).trans
          (mul_le_mul_of_nonneg_left hχ₁ (norm_nonneg (pack : (Point d →L[ℝ] Value m) →L[ℝ] _))))
      _ ≤ _ := by linarith

private def columnProduct (U : Corrector d m)
    (D : Point d → Vec (Fin d × (Fin d × Fin m))) : FluxField d m :=
  fun x => vec fun (i, α) => ∑ k, ∑ β, D x (i, (k, β)) * U k β x α

private theorem grad_apply {U : Corrector d m} {f : FluxField d m} {x : Point d}
    (hf : DifferentiableAt ℝ f x) (hU : ∀ k β, DifferentiableAt ℝ (U k β) x) :
    gradVec (bdryApply U f) x =
      bdryApply (fun k β => gradVec (U k β)) f x +
        columnProduct U (pack ∘ fderiv ℝ f) x := by
  let P (k : Fin d) (β : Fin m) := EuclideanSpace.proj (𝕜 := ℝ) (k, β)
  have h (k : Fin d) (β : Fin m) : DifferentiableAt ℝ (fun y => P k β (f y) • U k β y) x :=
    ((P k β).differentiableAt.comp x hf).smul (hU k β)
  have hrow (k : Fin d) : fderiv ℝ (fun y => ∑ β, f y (k, β) • U k β y) x =
      ∑ β, fderiv ℝ (fun y => f y (k, β) • U k β y) x :=
    fderiv_fun_sum fun β _ => h k β
  have hcol (k : Fin d) (β : Fin m) : fderiv ℝ (fun y => f y (k, β) • U k β y) x =
      f x (k, β) • fderiv ℝ (U k β) x +
        ((P k β).comp (fderiv ℝ f x)).smulRight (U k β x) := by
    have hp : HasFDerivAt (fun y => f y (k, β)) ((P k β).comp (fderiv ℝ f x)) x :=
      (P k β).hasFDerivAt.comp x hf.hasFDerivAt
    rw [(hp.fun_smul (hU k β).hasFDerivAt).fderiv]
  change pack (fderiv ℝ (fun y => ∑ k, ∑ β, f y (k, β) • U k β y) x) = _
  have ha (k : Fin d) : DifferentiableAt ℝ (fun y => ∑ β, f y (k, β) • U k β y) x :=
    DifferentiableAt.fun_sum fun β _ => h k β
  rw [fderiv_fun_sum (fun k _ => ha k)]
  simp only [hrow, hcol, map_sum, map_add, map_smul, Finset.sum_add_distrib]
  congr 1
  ext ⟨i, α⟩
  change (EuclideanSpace.proj (𝕜 := ℝ) (i, α)) (∑ k, ∑ β,
    pack (((P k β).comp (fderiv ℝ f x)).smulRight (U k β x))) = _
  simp only [map_sum]
  rfl

private theorem correction_identity {u u₀ : Field d m} {U : Corrector d m} {f : FluxField d m}
    {x : Point d} (hu : DifferentiableAt ℝ u x) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hf : DifferentiableAt ℝ f x) (hU : ∀ k β, DifferentiableAt ℝ (U k β) x) :
    (gradVec u - bdryApply (fun k β => gradVec (U k β)) (gradVec u₀)) x =
      gradVec (bdryExpansion u u₀ U f) x +
      bdryApply (fun k β => gradVec (bdryShift U k β)) (f - gradVec u₀) x +
      columnProduct (bdryShift U) (pack ∘ fderiv ℝ f) x := by
  let K := bdryShift U
  let g := gradVec u₀
  let DK := fun k β => gradVec (K k β)
  have hK (k : Fin d) (β : Fin m) : DifferentiableAt ℝ (K k β) x :=
    (hU k β).sub ((affineSmooth k β).differentiable (by simp) x)
  have hdiff : DifferentiableAt ℝ (bdryApply K f) x :=
    DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun β _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).differentiableAt.comp x hf).smul (hK k β)
  have hgrad : gradVec (bdryExpansion u u₀ U f) x =
      gradVec u x - g x - gradVec (bdryApply K f) x := by
    change gradVec (u - u₀ - bdryApply K f) x = _
    rw [grad_sub (hu.sub hu₀) hdiff, grad_sub hu hu₀]
  have hshift : bdryApply DK g x = bdryApply (fun k β => gradVec (U k β)) g x - g x := by
    have hD (k : Fin d) (β : Fin m) : DK k β x = gradVec (U k β) x - gradVec (affine k β) x :=
      grad_sub (hU k β) ((affineSmooth k β).differentiable (by simp) x)
    have hAf : bdryApply (fun k β => gradVec (affine k β)) g x = g x := by
      ext ⟨i, α⟩
      change (EuclideanSpace.proj (𝕜 := ℝ) (i, α)) (bdryApply _ g x) = _
      simp [bdryApply, map_sum, map_smul, gradVec, vec, affineCoord, mul_ite]
    calc
      _ = bdryApply (fun k β => gradVec (U k β)) g x -
          bdryApply (fun k β => gradVec (affine k β)) g x := by
        simp only [bdryApply, hD, smul_sub, Finset.sum_sub_distrib]
      _ = _ := by rw [hAf]
  have hadd : bdryApply DK (f - g) x = bdryApply DK f x - bdryApply DK g x := by
    simp [bdryApply, sub_smul, Finset.sum_sub_distrib]
  change _ = gradVec (bdryExpansion u u₀ U f) x +
    bdryApply DK (f - g) x + columnProduct K (pack ∘ fderiv ℝ f) x
  rw [hgrad, grad_apply hf hK, hadd, hshift]
  change gradVec u x - bdryApply _ g x = _
  abel

private theorem apply_norm {f : FluxField d m}
    {U : Fin d → Fin m → FluxField d m} {C : ℝ}
    {x : Point d} (hU : ∀ k β, ‖U k β x‖ ≤ C) :
    ‖bdryApply U f x‖ ≤ (d : ℝ) * (m : ℝ) * C * ‖f x‖ := by
  calc
    _ ≤ ∑ k, ∑ β, ‖f x (k, β) • U k β x‖ :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => norm_sum_le ..)
    _ ≤ ∑ _k : Fin d, ∑ _β : Fin m, C * ‖f x‖ := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun β _ => ?_
      rw [norm_smul, mul_comm C]
      exact mul_le_mul (PiLp.norm_apply_le _ _) (hU k β) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem column_norm {U : Corrector d m} {C : ℝ} (hC : 0 ≤ C)
    (D : Point d → Vec (Fin d × (Fin d × Fin m))) {x : Point d}
    (hU : ∀ k β, ‖U k β x‖ ≤ C) :
    ‖columnProduct U D x‖ ≤ (Real.sqrt ((d : ℝ) * (m : ℝ)) *
      ((d : ℝ) * (m : ℝ))) * C * ‖D x‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin d × Fin m, (((d : ℝ) * (m : ℝ)) * C * ‖D x‖) ^ 2 := by
      refine Finset.sum_le_sum fun ⟨i, α⟩ _ => ?_
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      change |∑ k, ∑ β, D x (i, (k, β)) * U k β x α| ≤ _
      calc
        _ ≤ ∑ k, ∑ β, |D x (i, (k, β)) * U k β x α| :=
          (Finset.abs_sum_le_sum_abs ..).trans
            (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs ..)
        _ ≤ ∑ _k : Fin d, ∑ _β : Fin m, C * ‖D x‖ := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul, mul_comm C]
          have hd := PiLp.norm_apply_le (D x) (i, (k, β))
          have hu := (PiLp.norm_apply_le (U k β x) α).trans (hU k β)
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hd)
            (by simpa only [Real.norm_eq_abs] using hu) (abs_nonneg _) (norm_nonneg _)
        _ = _ := by simp; ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) * m)]
      ring

private theorem bulk_derivative_diff {Ω : Domain d} {u₀ : Field d m} {f : FluxField d m}
    {ε M B : ℝ} (hs : SmoothNear (closure Ω.interior) u₀)
    (hf : BdrySmoothingBounds Ω ε M u₀ f) (h₂ : LpBound 2 (bulk Ω) (hessian u₀) B) :
    normLp 2 (bulk Ω) (fderiv ℝ (f - gradVec u₀)) ≤
      M + ‖(pack : (Point d →L[ℝ] Value m) →L[ℝ] _)‖ * B := by
  let μ := bulk Ω
  have hdf : MemLp (fderiv ℝ f) 2 μ :=
    (mem_two hf.2.2.2.1).mono_measure Measure.restrict_le_self
  have hcl : ∀ᵐ x ∂μ, x ∈ closure Ω.interior :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem (μ := volume) (isClosed_closure (s := Ω.interior)).measurableSet)
  have hEq : fderiv ℝ (f - gradVec u₀) =ᵐ[μ] fderiv ℝ f - fderiv ℝ (gradVec u₀) := by
    filter_upwards [hcl] with x hx
    exact fderiv_sub (hf.1.differentiable (by simp) x)
      ((smoothAt (grad_smooth hs) hx).differentiableAt (by simp))
  have hg := pack_derivative_lp hs (mem_two h₂)
  have hnorm {v w : Point d → Point d →L[ℝ] Vec (Fin d × Fin m)}
      (h : v =ᵐ[μ] w) : normLp 2 μ v = normLp 2 μ w :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (p := exponent 2) h)
  rw [hnorm hEq]
  calc
    _ ≤ normLp 2 μ (fderiv ℝ f) + normLp 2 μ (fderiv ℝ (gradVec u₀)) := lp_sub hdf
    _ ≤ _ := add_le_add ((restrict_lp (mem_two hf.2.2.2.1)).trans hf.2.2.2.1.2)
      (hg.2.trans (mul_le_mul_of_nonneg_left h₂.2
        (norm_nonneg (pack : (Point d →L[ℝ] Value m) →L[ℝ] _))))

private theorem norm_weight {Ω : Domain d} {E : Type*} [NormedAddCommGroup E]
    {v : Point d → E} (hv : MemLp v 2 (surface Ω)) {c : ℝ} (hc : 0 ≤ c) :
    normLp 2 (surface Ω) (c • fun x => ‖v x‖) = c * normLp 2 (surface Ω) v := by
  simp only [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc,
    lpNorm_norm hv.aestronglyMeasurable]

private theorem corrected_lp {Ω : Domain d} {u u₀ : Field d m} {U : Corrector d m}
    {f : FluxField d m} {K₁ K₂ B₀ B₁ B₂ : ℝ}
    (hu : SmoothNear (closure Ω.interior) u) (hu₀ : SmoothNear (closure Ω.interior) u₀)
    (hU : ∀ k β, SmoothNear (closure Ω.interior) (U k β)) (hf : ContDiff ℝ ∞ f)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hshift : ∀ k β x, x ∈ boundary Ω →
      ‖gradVec (bdryShift U k β) x‖ ≤ K₁ ∧ ‖bdryShift U k β x‖ ≤ K₂)
    (hw : LpBound 2 (surface Ω) (gradVec (bdryExpansion u u₀ U f)) B₀)
    (hg : LpBound 2 (surface Ω) (f - gradVec u₀) B₁)
    (hD : LpBound 2 (surface Ω) (pack ∘ fderiv ℝ f) B₂) :
    LpBound 2 (surface Ω) (gradVec u - bdryApply (fun k β => gradVec (U k β)) (gradVec u₀))
      (B₀ + ((d : ℝ) * m * K₁) * B₁ +
        ((Real.sqrt ((d : ℝ) * m) * ((d : ℝ) * m)) * K₂) * B₂) := by
  let σ := surface Ω
  let W := gradVec (bdryExpansion u u₀ U f)
  let g := gradVec u₀
  let D := pack ∘ fderiv ℝ f
  let C₁ := (d : ℝ) * (m : ℝ) * K₁
  let C₂ := (Real.sqrt ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ))) * K₂
  let X : Point d → ℝ := fun x => ‖W x‖
  let Y : Point d → ℝ := C₁ • fun x => ‖(f - g) x‖
  let Z : Point d → ℝ := C₂ • fun x => ‖D x‖
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hX : MemLp X 2 σ := (mem_two hw).norm
  have hY : MemLp Y 2 σ := (mem_two hg).norm.const_smul C₁
  have hZ : MemLp Z 2 σ := (mem_two hD).norm.const_smul C₂
  let r := gradVec u - bdryApply (fun k β => gradVec (U k β)) g
  have hcont (v : Field d m) (h : SmoothNear (closure Ω.interior) v) :
      ContinuousOn (gradVec v) (boundary Ω) :=
    (smooth_continuous (grad_smooth h)).mono frontier_subset_closure
  have hr : ContinuousOn r (boundary Ω) := by
    refine (hcont u hu).sub ?_
    exact continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun β _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).continuous.comp_continuousOn
        (hcont u₀ hu₀)).smul (hcont (U k β) (hU k β))
  have hb : ∀ᵐ x ∂σ, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have hmeas : AEStronglyMeasurable r σ :=
    hr.aestronglyMeasurable (isClosed_frontier (s := Ω.interior)).measurableSet
  have hpoint : ∀ᵐ x ∂σ, ‖r x‖ ≤ 1 * ‖(X + Y + Z) x‖ := by
    filter_upwards [hb] with x hx
    have hx' := frontier_subset_closure hx
    have hdiff (v : Field d m) (hv : SmoothNear (closure Ω.interior) v) :
        DifferentiableAt ℝ v x := (smoothAt hv hx').differentiableAt (by simp)
    change ‖(gradVec u - bdryApply (fun k β => gradVec (U k β)) g) x‖ ≤ _
    rw [correction_identity (hdiff u hu) (hdiff u₀ hu₀) (hf.differentiable (by simp) x)
      (fun k β => hdiff (U k β) (hU k β))]
    have hy := apply_norm (f := f - g) (fun k β => (hshift k β x hx).1)
    have hz := column_norm hK₂ D (fun k β => (hshift k β x hx).2)
    have hpos : 0 ≤ (X + Y + Z) x := by
      change 0 ≤ ‖W x‖ + C₁ * ‖(f - g) x‖ + C₂ * ‖D x‖
      positivity
    rw [one_mul, Real.norm_of_nonneg hpos]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl hy)) hz)
  have hLp := lp_dominated hmeas ((hX.add hY).add hZ) zero_le_one hpoint
  refine ⟨hLp.1, ?_⟩
  have hXnorm : normLp 2 σ X = normLp 2 σ W := lpNorm_norm (mem_two hw).aestronglyMeasurable _
  calc
    _ ≤ normLp 2 σ (X + Y + Z) := by simpa only [one_mul] using hLp.2
    _ ≤ normLp 2 σ X + normLp 2 σ Y + normLp 2 σ Z :=
      (lp_add (hX.add hY)).trans (add_le_add (lp_add hX) le_rfl)
    _ ≤ _ := by
      rw [hXnorm, norm_weight (mem_two hg) hC₁, norm_weight (mem_two hD) hC₂]
      exact add_le_add (add_le_add hw.2 (mul_le_mul_of_nonneg_left hg.2 hC₁))
        (mul_le_mul_of_nonneg_left hD.2 hC₂)

end ExpansionTraceEstimate

open ExpansionEstimate ExpansionTraceEstimate

/-- Global H² at scale ε followed by three multiplicative trace estimates.
PROOF §5.3 and KLS L2217–2225. -/
public theorem BdryExpansionTrace.of_inputs (equation : BdryExpansionEquation.Stmt)
    (residual : BdryResidualBounds.Stmt) (dirichletFlux : BdryDirichletFluxTest.Stmt)
    (neumannFlux : BdryNeumannFluxTest.Stmt) (hH2 : GlobalSmoothH2.Stmt)
    (trace : DomainTrace.Stmt) (dirichletRem : BdryDirichletRemainder.Stmt)
    (neumannRem : BdryNeumannRemainder.Stmt) (smoothing : BdrySmoothGradient.Stmt) :
    BdryExpansionTrace.Stmt := by
  intro d m Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  have energy : BdryExpansionEnergy.Stmt :=
    BdryExpansionEnergy.of_inputs equation residual dirichletFlux neumannFlux
  obtain ⟨CE, hCE, energyBound⟩ := energy Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  obtain ⟨CH, hCH, hessianBound⟩ :=
    hessian_expansion hH2 energy equation residual (Ω := Ω) hd hA hH hAs hχ hΦ
  obtain ⟨C₀, hC₀, hessian₀⟩ := homogenized_hessian hH2 smoothing Ω H ell₀ hd hH
  obtain ⟨CK, hCK, shift⟩ := shift_bound (Ω := Ω) dirichletRem neumannRem hd hA hAs hχ hΦ
  obtain ⟨CT, hCT, traceBound⟩ := trace Ω hd
  let P₀ := ‖(pack : (Point d →L[ℝ] Value m) →L[ℝ] _)‖
  let P₁ := ‖(pack : (Point d →L[ℝ] Vec (Fin d × Fin m)) →L[ℝ] _)‖
  let Q := (d : ℝ) * (m : ℝ)
  let S := Real.sqrt (2 * CT)
  let CW := CE + P₀ * CH
  let CG := 1 + P₀ * C₀
  let C := CH + S * (CW + Q * CK * CG + (Real.sqrt Q * Q) * CK * P₁)
  have hP₀ : 0 ≤ P₀ := norm_nonneg (pack : (Point d →L[ℝ] Value m) →L[ℝ] _)
  have hP₁ : 0 ≤ P₁ := norm_nonneg (pack : (Point d →L[ℝ] Vec (Fin d × Fin m)) →L[ℝ] _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hCW : 0 ≤ CW := by dsimp [CW]; positivity
  have hCG : 1 ≤ CG := le_add_of_nonneg_right (mul_nonneg hP₀ hC₀.le)
  have hCg0 : 0 ≤ CG := zero_le_one.trans hCG
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε M bc U F u u₀ f hp hf
  have ⟨hε, hε₁, hF, hu, hu₀, hU⟩ := hp
  let w := bdryExpansion u u₀ U f
  let W := gradVec w
  let g := gradVec u₀
  let D : Point d → Vec (Fin d × (Fin d × Fin m)) := pack ∘ fderiv ℝ f
  let N := normLp 2 (bulk Ω) F
  let T := M + N
  let L := bdryLog ε
  let B := L ^ 2 * T
  have hL : 1 ≤ L := log_one_le hε hε₁
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hL2 : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hL)]
  have hM := (lp_nonneg _ _).trans hf.2.2.1.2
  have hN : 0 ≤ N := lp_nonneg _ _
  have hT : 0 ≤ T := add_nonneg hM hN
  have hTB : T ≤ B := le_mul_of_one_le_left hT (hL.trans hL2)
  have hB : 0 ≤ B := hT.trans hTB
  have hw₂ := hessianBound hp hf
  have huet := hessian₀ hF hu₀
  have hWbulk := energyBound ε M bc U F u u₀ f hp hf
  have hw := (equation Ω A H χ U ε bc F u u₀ f hd hAs hp hf.1).1
  have hWder := pack_derivative_lp hw (mem_two hw₂)
  obtain ⟨_, _, hWmem, hWtr⟩ := traceBound W (grad_smooth hw)
  have hW : LpBound 2 (surface Ω) W (S * Real.sqrt ε * (CW * B)) := by
    apply trace_bound hε hε₁ hCT.le (mul_nonneg hCW hB) hWmem hWtr
    · refine hWbulk.2.trans ?_
      change CE * ε * L ^ 2 * T ≤ ε * (CW * B)
      rw [show CE * ε * L ^ 2 * T = ε * (CE * B) by dsimp [B]; ring]
      gcongr
      exact le_add_of_nonneg_right (mul_nonneg hP₀ hCH.le)
    · refine hWder.2.trans ?_
      change P₀ * normLp 2 (bulk Ω) (hessian w) ≤ CW * B
      calc
        _ ≤ P₀ * (CH * L ^ 2 * T) := mul_le_mul_of_nonneg_left hw₂.2 hP₀
        _ = (P₀ * CH) * B := by dsimp [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCE.le) hB
  -- Trace the smoothing discrepancy before multiplying by the bounded corrector gradient.
  obtain ⟨_, _, hgmem, hgtr⟩ := traceBound (f - g)
    (smooth_diff (globalSmoothNear hf.1) (grad_smooth hu₀.1))
  have hg : LpBound 2 (surface Ω) (f - g) (S * Real.sqrt ε * (CG * T)) := by
    apply trace_bound hε hε₁ hCT.le (mul_nonneg hCg0 hT) hgmem hgtr
    · exact hf.2.1.2.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right hN : M ≤ T).trans (le_mul_of_one_le_left hT hCG)) hε.le)
    · refine (bulk_derivative_diff hu₀.1 hf huet).trans ?_
      change M + P₀ * (C₀ * N) ≤ (1 + P₀ * C₀) * T
      have he : (1 + P₀ * C₀) * T = T + P₀ * (C₀ * T) := by ring
      rw [he]
      exact add_le_add (le_add_of_nonneg_right hN)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hM) hC₀.le) hP₀)
  have hf₂bulk := (mem_two hf.2.2.2.2).mono_measure
    (Measure.restrict_le_self (s := Ω.interior))
  have hDder := pack_derivative_lp (Ω := Ω) (globalSmoothNear hf.1) hf₂bulk
  have hdfbulk := (mem_two hf.2.2.2.1).mono_measure
    (Measure.restrict_le_self (s := Ω.interior))
  have hDbulk := pack_bulk (Ω := Ω) (globalSmoothNear hf.1) hdfbulk
  -- The differentiated smoothing term loses ε⁻¹ here and gains ε from the shift.
  obtain ⟨_, _, hDmem, hDtr⟩ := traceBound D (pack_smooth (globalSmoothNear hf.1))
  have hD : LpBound 2 (surface Ω) D (S * Real.sqrt ε * (P₁ * (ε⁻¹ * M))) := by
    apply trace_bound hε hε₁ hCT.le (by positivity) hDmem hDtr
    · refine hDbulk.2.trans ?_
      change P₁ * normLp 2 (bulk Ω) (fderiv ℝ f) ≤ ε * (P₁ * (ε⁻¹ * M))
      rw [show ε * (P₁ * (ε⁻¹ * M)) = P₁ * M by field_simp]
      exact mul_le_mul_of_nonneg_left ((restrict_lp (mem_two hf.2.2.2.1)).trans hf.2.2.2.1.2) hP₁
    · exact hDder.2.trans (mul_le_mul_of_nonneg_left
        ((restrict_lp (mem_two hf.2.2.2.2)).trans hf.2.2.2.2.2) hP₁)
  have hcorrected := corrected_lp hu.1 hu₀.1 (fun k β => (hU k β).1) hf.1
    hCK.le (show 0 ≤ CK * ε * L by positivity)
    (fun k β x hx => (shift hε hε₁ hU k β x (frontier_subset_closure hx)).symm) hW hg hD
  refine ⟨⟨hw₂.1, hw₂.2.trans ?_⟩, ⟨hcorrected.1, hcorrected.2.trans ?_⟩⟩
  · change CH * L ^ 2 * T ≤ C * L ^ 2 * T
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) hT
  · change S * Real.sqrt ε * (CW * B) + (Q * CK) * (S * Real.sqrt ε * (CG * T)) +
      ((Real.sqrt Q * Q) * (CK * ε * L)) * (S * Real.sqrt ε * (P₁ * (ε⁻¹ * M))) ≤
        Real.sqrt ε * (C * L ^ 2 * T)
    have hscale :
        ((Real.sqrt Q * Q) * (CK * ε * L)) * (S * Real.sqrt ε * (P₁ * (ε⁻¹ * M))) =
          ((Real.sqrt Q * Q) * CK) * (S * Real.sqrt ε * (P₁ * (L * M))) := by
      field_simp
    have hLM : L * M ≤ B := mul_le_mul hL2 (le_add_of_nonneg_right hN) hM (sq_nonneg _)
    rw [hscale]
    calc
      _ ≤ S * Real.sqrt ε * (CW * B) + (Q * CK) * (S * Real.sqrt ε * (CG * B)) +
          ((Real.sqrt Q * Q) * CK) * (S * Real.sqrt ε * (P₁ * B)) := by
        gcongr
      _ = Real.sqrt ε * ((S * (CW + Q * CK * CG + (Real.sqrt Q * Q) * CK * P₁)) * B) := by ring
      _ ≤ _ := by
        rw [show C * L ^ 2 * T = C * B by dsimp [B]; ring]
        gcongr
        exact le_add_of_nonneg_left hCH.le

end BoundaryLayers
