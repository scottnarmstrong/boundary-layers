/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Domain
public import BoundaryLayers.Defs.Found.Problems
public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Chart
import BoundaryLayers.Proofs.Expansion.DomainGeometry.Poincare
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The weak solution of the Dirichlet problem in a smooth bounded domain, together with the weak gradient of its
extension by zero. Expansion paper, (I). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

@[expose] public section

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d m : ℕ}

/-- Row `i` of a stacked gradient, as a continuous linear map. -/
def rowL (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => vec fun α => w (i, α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem rowL_gradVec (i : Fin d) (φ : Field d m) (x : Point d) :
    rowL i (gradVec φ x) = derivCoord i φ x := rfl

theorem rowL_apply (i : Fin d) (G : FluxField d m) (x : Point d) :
    rowL i (G x) = fluxRow G i x := rfl

theorem contDiff_derivCoord {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (derivCoord i φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_derivCoord {φ : Field d m} (hφ : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (derivCoord i φ) :=
  hφ.fderiv_apply (𝕜 := ℝ) (basis i)

theorem tsupport_derivCoord_subset (φ : Field d m) (i : Fin d) :
    tsupport (derivCoord i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ (basis i)

theorem contDiff_gradVec {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradVec φ) := by
  refine (contDiff_piLp 2).2 fun p => ?_
  exact (contDiff_piLp 2).1 (contDiff_derivCoord hφ p.1) p.2

theorem hasCompactSupport_gradVec {φ : Field d m} (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradVec φ) := by
  refine HasCompactSupport.intro hφ.isCompact fun x hx => ?_
  have h : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  ext p
  simp [gradVec, vec, derivCoord, h]

theorem gradVec_eq_zero_of_notMem {φ : Field d m} {x : Point d} (hx : x ∉ tsupport φ) :
    gradVec φ x = 0 := by
  have h : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  ext p
  simp [gradVec, vec, derivCoord, h]

theorem memLp_test {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 volume :=
  hφ.continuous.memLp_of_hasCompactSupport hc

theorem memLp_gradVec_test {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (gradVec φ) 2 volume :=
  (contDiff_gradVec hφ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_gradVec hc)

/-- Integration by parts for two compactly supported smooth fields. -/
theorem integral_inner_derivCoord {φ ψ : Field d m} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (_hψc : HasCompactSupport ψ) (i : Fin d) :
    ∫ x, inner ℝ (φ x) (derivCoord i ψ x) = -∫ x, inner ℝ (derivCoord i φ x) (ψ x) := by
  have hint : ∀ {f g : Field d m}, Continuous f → Continuous g → HasCompactSupport f →
      Integrable (fun x => inner ℝ (f x) (g x)) volume := fun hf hg hfc =>
    (hf.inner hg).integrable_of_hasCompactSupport
      (hfc.mono fun x hx h => hx (by simp [h]))
  exact integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := basis i) (f := φ) (g := ψ) (f' := fderiv ℝ φ) (g' := fderiv ℝ ψ)
    (hint (contDiff_derivCoord hφ i).continuous hψ.continuous
      (hasCompactSupport_derivCoord hφc i))
    (hint hφ.continuous (contDiff_derivCoord hψ i).continuous hφc)
    (hint hφ.continuous hψ.continuous hφc)
    (fun x _ => (hφ.differentiable (by simp) x).hasFDerivAt)
    (fun x _ => (hψ.differentiable (by simp) x).hasFDerivAt)

private theorem tendsto_integral_inner {f : ℕ → Point d → Value m} {g h : Point d → Value m}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => ∫ x, inner ℝ (f n x) (h x)) atTop (𝓝 (∫ x, inner ℝ (g x) (h x))) := by
  have key : ∀ {u : Point d → Value m} (hu : MemLp u 2 volume),
      inner ℝ (hu.toLp u) (hh.toLp h) = ∫ x, inner ℝ (u x) (h x) := by
    intro u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hh.toLp h))
  rw [key hg] at h
  exact h.congr fun n => key (hf n)

theorem integrable_inner_of_memLp {μ : Measure (Point d)} {f g : Point d → Value m}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The extension by zero of an energy solution. -/
theorem exists_weak (Ω : SmoothDomain d) (hd : 2 ≤ d) {ell : ℝ} {B : Coeff d m}
    (hB : Elliptic ell B) (hBs : SmoothCoeffNear (closure Ω.interior) B) {G : Field d m}
    (hG : SmoothNear (closure Ω.interior) G) :
    ∃ (w : Field d m) (W : FluxField d m), MemLp w 2 volume ∧ MemLp W 2 volume ∧
      (∀ x ∉ Ω.interior, w x = 0) ∧ (∀ x ∉ Ω.interior, W x = 0) ∧
      (∀ (i : Fin d) (ψ : Field d m), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, inner ℝ (w x) (derivCoord i ψ x) = -∫ x, inner ℝ (fluxRow W i x) (ψ x)) ∧
      ∀ φ : Field d m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω.interior →
        Integrable (gradientPair B W (gradVec φ)) (volume.restrict Ω.interior) ∧
        ∫ x in Ω.interior, gradientPair B W (gradVec φ) x =
          ∫ x in Ω.interior, inner ℝ (G x) (φ x) := by
  have hΩ := isOpen_interior Ω
  have hΩm : MeasurableSet Ω.interior := hΩ.measurableSet
  have hcl : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  have : IsFiniteMeasure (volume.restrict Ω.interior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Ω.bounded.measure_lt_top⟩
  have hGm : MemLp G 2 (volume.restrict Ω.interior) := by
    obtain ⟨U, _, hsU, hGU⟩ := hG
    obtain ⟨C, hC⟩ := hcl.exists_bound_of_continuousOn (hGU.continuousOn.mono hsU)
    refine MemLp.of_bound
      ((hGU.continuousOn.mono (subset_closure.trans hsU)).aestronglyMeasurable hΩm) C ?_
    exact (ae_restrict_iff' hΩm).2 (Eventually.of_forall fun x hx => hC x (subset_closure hx))
  obtain ⟨M, hM0, hMb⟩ : ∃ M, 0 ≤ M ∧ ScaledCoeffBound 0 1 Ω.interior M B := by
    have h : ∀ t : Fin d × Fin d × Fin m × Fin m, ∃ C,
        ∀ x ∈ closure Ω.interior, ‖B x t.1 t.2.1 t.2.2.1 t.2.2.2‖ ≤ C := by
      intro t
      obtain ⟨U, _, hsU, hBU⟩ := hBs t.1 t.2.1 t.2.2.1 t.2.2.2
      exact hcl.exists_bound_of_continuousOn (hBU.continuousOn.mono hsU)
    choose C hC using h
    refine ⟨∑ t, |C t|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    intro i j α β k hk x hx
    obtain rfl : k = 0 := by omega
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact ((hC (i, j, α, β) x (subset_closure hx)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun t => |C t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  -- Poincare's inequality for test functions
  obtain ⟨CP, hCP, hP⟩ := Expansion.DomainPoincare.proof Ω hd
  obtain ⟨p, hp⟩ : (frontier Ω.interior).Nonempty := by
    have : Nontrivial (Point d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    exact nonempty_frontier_iff.2 ⟨Ω.nonempty, fun h =>
      NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)⟩
  obtain ⟨s, hs, hsub⟩ : ∃ s > 0, Ω.interior ⊆ ball p s := by
    obtain ⟨r, hr⟩ := Ω.bounded.subset_ball p
    exact ⟨max r 1, lt_max_of_lt_right one_pos, hr.trans (ball_subset_ball (le_max_left _ _))⟩
  have hinter : Ω.interior ∩ ball p s = Ω.interior := inter_eq_left.2 hsub
  set P := CP * s with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hzero : ∀ φ : Field d m, tsupport φ ⊆ Ω.interior → ∀ x ∉ Ω.interior,
      φ x = 0 ∧ gradVec φ x = 0 := fun φ h x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun hc => hx (h hc),
      gradVec_eq_zero_of_notMem fun hc => hx (h hc)⟩
  have hpoin : ∀ φ : Field d m, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω.interior →
      lpNorm φ 2 (volume.restrict Ω.interior) ≤
        P * lpNorm (gradVec φ) 2 (volume.restrict Ω.interior) := by
    intro φ hφ hsupp
    have h := hP (m := m) p hp s hs φ ⟨univ, isOpen_univ, subset_univ _, hφ.contDiffOn⟩ (fun x hx =>
      (hzero φ hsupp x fun hc => by
        have h2 : x ∈ frontier Ω.interior := hx.1
        rw [hΩ.frontier_eq] at h2
        exact h2.2 hc).1)
    rw [hinter] at h
    have h2 := h.2
    simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using h2
  -- the energy solution
  set ℓ : Field d m → ℝ := fun φ => ∫ x in Ω.interior, inner ℝ (G x) (φ x) with hℓ
  set K : ℝ := lpNorm G 2 (volume.restrict Ω.interior) * P with hK
  have hK0 : 0 ≤ K := mul_nonneg lpNorm_nonneg hP0
  have htest : ∀ φ : Field d m, EnergyTest .dirichlet Ω.interior φ →
      MemLp φ 2 (volume.restrict Ω.interior) ∧
      Integrable (fun x => inner ℝ (G x) (φ x)) (volume.restrict Ω.interior) := by
    intro φ hφ
    have h := (memLp_test hφ.1 hφ.2.1).restrict Ω.interior
    exact ⟨h, integrable_inner_of_memLp hGm h⟩
  have hload : BoundedEnergyLoad .dirichlet Ω.interior ℓ K := by
    refine ⟨fun u v hu hv => ?_, fun a u _ => ?_, fun u hu => ?_⟩
    · simp only [hℓ, Pi.add_apply, inner_add_right]
      exact integral_add (htest u hu).2 (htest v hv).2
    · simp only [hℓ, Pi.smul_apply, real_inner_smul_right]
      exact integral_const_mul _ _
    · have hu2 := (htest u hu).1
      have h1 : |ℓ u| ≤ lpNorm G 2 (volume.restrict Ω.interior) *
          lpNorm u 2 (volume.restrict Ω.interior) := by
        have h := abs_real_inner_le_norm (hGm.toLp G) (hu2.toLp u)
        rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm] at h
        refine le_of_eq_of_le ?_ h
        rw [L2.inner_def]
        refine congrArg abs (integral_congr_ae ?_)
        filter_upwards [hGm.coeFn_toLp, hu2.coeFn_toLp] with x h1 h2
        rw [h1, h2]
      refine h1.trans ?_
      rw [hK, mul_assoc, normLp, exponent, ENNReal.ofReal_ofNat]
      exact mul_le_mul_of_nonneg_left (hpoin u hu.1 (hu.2.2 rfl)) lpNorm_nonneg
  obtain ⟨W₀, ⟨⟨hW₀, hcl₀⟩, heq⟩, -, -⟩ := EnergySolve.proof Ω.interior .dirichlet B ell M K hΩ hB
    hK0 hBs hMb ℓ hload
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hcl₀
  choose φ hφ hφm hvφ using hv
  have hsupp : ∀ n, tsupport (φ n) ⊆ Ω.interior := fun n => (hφ n).2.2 rfl
  -- extend by zero
  set W : FluxField d m := Ω.interior.indicator W₀ with hWdef
  have hW : MemLp W 2 volume := (memLp_indicator_iff_restrict hΩm).2 hW₀
  have hgm : ∀ n, MemLp (gradVec (φ n)) 2 volume := fun n => memLp_gradVec_test (hφ n).1 (hφ n).2.1
  have hφ2 : ∀ n, MemLp (φ n) 2 volume := fun n => memLp_test (hφ n).1 (hφ n).2.1
  have hind : ∀ {E : Type} [NormedAddCommGroup E] (f : Point d → E), (∀ x ∉ Ω.interior, f x = 0) →
      eLpNorm f 2 (volume.restrict Ω.interior) = eLpNorm f 2 volume := by
    intro E _ f hf
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩm]
    congr 1
    exact indicator_eq_self.2 fun x hx => by
      by_contra h
      exact hx (hf x h)
  have hglim : Tendsto (fun n => (hgm n).toLp _) atTop (𝓝 (hW.toLp W)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have h := hlim
    rw [show v = fun n => (hφm n).toLp (gradVec (φ n)) from funext hvφ,
      Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h
    refine h.congr fun n => ?_
    rw [← hind (gradVec (φ n) - W) fun x hx => by
      simp [(hzero (φ n) (hsupp n) x hx).2, hWdef, hx]]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx
    simp [hWdef, hx]
  have hcau : CauchySeq (fun n => (hφ2 n).toLp (φ n)) := by
    have hg := hglim.cauchySeq
    rw [Metric.cauchySeq_iff] at hg ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / (P + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun a ha b hb => ?_⟩
    have h1 := hN a ha b hb
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm] at h1 ⊢
    have h2 : lpNorm (φ a - φ b) 2 volume ≤ P * lpNorm (gradVec (φ a) - gradVec (φ b)) 2 volume := by
      have hsub' : tsupport (φ a - φ b) ⊆ Ω.interior :=
        (tsupport_sub _ _).trans (union_subset (hsupp a) (hsupp b))
      have hg : gradVec (φ a - φ b) = gradVec (φ a) - gradVec (φ b) := by
        funext x
        ext q
        have ha' := (hφ a).1.differentiable (by simp) x
        have hb' := (hφ b).1.differentiable (by simp) x
        simp [gradVec, vec, derivCoord, fderiv_sub ha' hb']
      have h := hpoin (φ a - φ b) ((hφ a).1.sub (hφ b).1) hsub'
      rw [hg] at h
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← hind (φ a - φ b) fun x hx => by
          simp [(hzero (φ a) (hsupp a) x hx).1, (hzero (φ b) (hsupp b) x hx).1],
        ← hind (gradVec (φ a) - gradVec (φ b)) fun x hx => by
          simp [(hzero (φ a) (hsupp a) x hx).2, (hzero (φ b) (hsupp b) x hx).2],
        toReal_eLpNorm, toReal_eLpNorm]
      exact h
    calc lpNorm (φ a - φ b) 2 volume ≤ P * (ε / (P + 1)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1.le hP0)
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
  obtain ⟨w₁, hw₁⟩ := cauchySeq_tendsto_of_complete hcau
  set w : Field d m := Ω.interior.indicator w₁ with hwdef
  have hw : MemLp w 2 volume := (Lp.memLp w₁).indicator hΩm
  have hφlim : Tendsto (fun n => (hφ2 n).toLp (φ n)) atTop (𝓝 (hw.toLp w)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hw₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    have heq' : φ n - w = Ω.interior.indicator (φ n - (w₁ : Point d → Value m)) := by
      funext x
      by_cases hx : x ∈ Ω.interior
      · simp [hwdef, hx]
      · simp [hwdef, hx, (hzero (φ n) (hsupp n) x hx).1]
    change eLpNorm (φ n - w) 2 volume ≤ _
    rw [heq']
    refine (eLpNorm_indicator_le _ hΩm).trans_eq (eLpNorm_congr_ae ?_)
    filter_upwards [(hφ2 n).coeFn_toLp] with x hx
    simp [hx]
  refine ⟨w, W, hw, hW, fun x hx => indicator_of_notMem hx _, fun x hx => indicator_of_notMem hx _,
    ?_, ?_⟩
  · intro i ψ hψ hψc
    have h1 := tendsto_integral_inner hφ2 hw
      (memLp_test (contDiff_derivCoord hψ i) (hasCompactSupport_derivCoord hψc i)) hφlim
    have hr : ∀ n, MemLp (derivCoord i (φ n)) 2 volume := fun n =>
      (rowL (m := m) i).comp_memLp' (hgm n)
    have hrW : MemLp (fluxRow W i) 2 volume := (rowL (m := m) i).comp_memLp' hW
    have hrlim : Tendsto (fun n => (hr n).toLp _) atTop (𝓝 (hrW.toLp _)) := by
      have h := ((rowL (m := m) i).compLpL 2 (volume : Measure (Point d))).continuous.tendsto
        (hW.toLp W) |>.comp hglim
      have e : ∀ {f : FluxField d m} (hf : MemLp f 2 volume)
          (hf' : MemLp (fun x => rowL i (f x)) 2 volume),
          (rowL (m := m) i).compLpL 2 volume (hf.toLp f) = hf'.toLp _ := by
        intro f hf hf'
        refine Lp.ext ?_
        filter_upwards [(rowL (m := m) i).coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
          hf'.coeFn_toLp] with x h1 h2 h3
        rw [h1, h3, h2]
      rw [e hW hrW] at h
      exact h.congr fun n => e (hgm n) (hr n)
    have h2 := (tendsto_integral_inner hr hrW (memLp_test hψ hψc) hrlim).neg
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (integral_inner_derivCoord (hφ n).1 (hφ n).2.1 hψ hψc i).symm
  · intro χ hχ hχc hχs
    have h := heq χ ⟨hχ, hχc, fun _ => hχs⟩
    have hae : gradientPair B W (gradVec χ) =ᵐ[volume.restrict Ω.interior]
        gradientPair B W₀ (gradVec χ) := by
      filter_upwards [ae_restrict_mem hΩm] with x hx
      simp [gradientPair, actOnGradient, hWdef, hx]
    exact ⟨h.1.congr hae.symm, (integral_congr_ae hae).trans h.2⟩

end BoundaryLayers.DomainElliptic
