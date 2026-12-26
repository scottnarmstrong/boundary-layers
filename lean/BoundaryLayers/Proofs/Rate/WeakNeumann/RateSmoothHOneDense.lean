/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.FlatTests
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Dense smooth tests for the energy class of SLN L611–636.
Contract the closure into the domain, localize there, and use the interior-ball
case of the mollification theorem as in SLN L2100–2109 and L2146–2179. -/

open MeasureTheory Set Filter Function
open scoped ContDiff ENNReal Topology Pointwise

noncomputable section

namespace BoundaryLayers

namespace WeakNeumannAux

variable {d m : ℕ}

public theorem exponentTwo : exponent 2 = 2 := by norm_num [exponent]

public theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

public theorem cutoff {K U : Set (Point d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Point d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨O, hO, hKO, hOV, hOc⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ, hχ, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV
      (s := V) (t := closure O) isClosed_closure hOV
  have hts : tsupport χ = closure V := by rw [tsupport, hs]
  refine ⟨χ, hχ, by rw [HasCompactSupport, hts]; exact hVc, hts ▸ hVU, ?_⟩
  exact Filter.mem_of_superset (hO.mem_nhdsSet.mpr hKO)
    (fun x hx => (hone x).mp (subset_closure hx))

public theorem integrableInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (Point d)} {f g : Point d → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

public theorem integralInnerBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (Point d)} {f g : Point d → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ normLp 2 μ f * normLp 2 μ g := by
  have he : (∫ x, inner ℝ (f x) (g x) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [he, normLp, normLp, exponentTwo, ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

public theorem weakFluxEq (H : Tensor d m) (W : FluxField d m) (φ : Field d m) :
    weakFluxPairing H (fluxRow W) φ = gradientPair (fun _ => H) W (gradVec φ) := by
  funext x
  simp only [weakFluxPairing, gradientPair, PiLp.inner_apply, Fintype.sum_prod_type,
    actOnGradient, gradVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  simp only [fluxRow, vec, WithLp.ofLp_toLp, Real.inner_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

public theorem bulkFinite (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne

public theorem referenceClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

private theorem smoothCutoffProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set (Point d)} {χ : Point d → ℝ} {f : Point d → E}
    (hV : IsOpen V) (hfV : ContDiffOn ℝ ∞ f V)
    (hχ : ContDiff ℝ ∞ χ) (hχV : tsupport χ ⊆ V) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact hχ.contDiffAt.smul (hfV.contDiffAt (hV.mem_nhds hx))
  · have hnot : x ∉ tsupport χ := fun H => hx (hχV H)
    have hn : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

public theorem extendSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Point d)} (hK : IsCompact K) {f : Point d → E} (hf : SmoothNear K f) :
    ∃ g : Point d → E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ K] f := by
  change ∃ V : Set (Point d), IsOpen V ∧ K ⊆ V ∧ ContDiffOn ℝ ∞ f V at hf
  obtain ⟨V, hV, hKV, hfV⟩ := hf
  obtain ⟨χ, hχ, hc, hχV, hχK⟩ := cutoff (d := d) hK hV hKV
  let g : Point d → E := fun x => χ x • f x
  have hg : ContDiff ℝ ∞ g := smoothCutoffProduct (f := f) (χ := χ) hV hfV hχ hχV
  have hgc : HasCompactSupport g := HasCompactSupport.smul_right (f' := f) hc
  have he : g =ᶠ[𝓝ˢ K] f := hχK.mono (fun x hx =>
    (congrArg (fun a : ℝ => a • f x) hx).trans (one_smul ℝ _))
  exact ⟨g, hg, hgc, he⟩

end WeakNeumannAux

open WeakNeumannAux

variable {d m : ℕ}

private def inward (a : Point d) (s : ℝ) (x : Point d) : Point d :=
  (1 - s) • a + s • x

private theorem inward_mem (Ω : Domain d) {a : Point d} (ha : a ∈ Ω.interior)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    MapsTo (inward a s) (closure Ω.interior) Ω.interior := by
  intro x hx
  have h := Ω.convex.combo_interior_closure_mem_interior
    (x := a) (y := x) (a := 1 - s) (b := s)
    (by simpa only [(domainOpen Ω).interior_eq] using ha) hx
    (sub_pos.mpr hs') hs (sub_add_cancel 1 s)
  simpa only [inward, (domainOpen Ω).interior_eq] using h

private theorem inward_map_volume (a : Point d) {s : ℝ} (hs : 0 < s) :
    Measure.map (inward a s) volume =
      ENNReal.ofReal ((s ^ d)⁻¹) • (volume : Measure (Point d)) := by
  change Measure.map ((fun x : Point d => (1 - s) • a + x) ∘ (s • ·)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ hs.ne', Measure.map_smul]
  · simp [measurePreserving_add_left (volume : Measure (Point d)) ((1 - s) • a) |>.map_eq,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _))]
  · fun_prop


private theorem lpNorm_le_of_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {u : Point d → E} {μ : Measure (Point d)} {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm u 2 μ ≤ ENNReal.ofReal C) : normLp 2 μ u ≤ C := by
  change lpNorm u (exponent 2) μ ≤ C
  have he : exponent 2 = 2 := by norm_num [exponent]
  rw [he, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem inward_pullback {E : Type*} [NormedAddCommGroup E]
    {S T : Set (Point d)} (hT : MeasurableSet T) (a : Point d) {s : ℝ}
    (hs : 1 / 2 ≤ s) (hST : MapsTo (inward a s) S T) {f : Point d → E}
    (hf : MemLp f 2 (volume.restrict T)) :
    MemLp (f ∘ inward a s) 2 (volume.restrict S) ∧
      normLp 2 (volume.restrict S) (f ∘ inward a s) ≤
        2 ^ d * normLp 2 (volume.restrict T) f := by
  let c := ENNReal.ofReal ((s ^ d)⁻¹)
  have hs0 : 0 < s := by linarith
  have hcont : Continuous (inward a s) := continuous_const.add (continuous_id.const_smul s)
  have hμ : Measure.map (inward a s) (volume.restrict S) ≤ c • volume.restrict T := by
    rw [← Measure.restrict_smul, ← inward_map_volume a hs0]
    rw [Measure.restrict_map hcont.measurable hT]
    exact Measure.map_mono (Measure.restrict_mono hST le_rfl) hcont.measurable
  have hfmap := (hf.smul_measure (c := c) ENNReal.ofReal_ne_top).mono_measure hμ
  refine ⟨(memLp_map_measure_iff hfmap.aestronglyMeasurable hcont.measurable.aemeasurable).mp hfmap, ?_⟩
  have hc : c ≤ ENNReal.ofReal (2 ^ d) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      (s ^ d)⁻¹ ≤ ((1 / 2 : ℝ) ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs _)
      _ = 2 ^ d := by simp [one_div]
  have hce : c ^ (2 : ENNReal).toReal⁻¹ ≤ ENNReal.ofReal (2 ^ d) := by
    calc
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (2 : ENNReal).toReal⁻¹ :=
        ENNReal.rpow_le_rpow hc (by positivity)
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num)))
          (by norm_num)
      _ = _ := ENNReal.rpow_one _
  have he : exponent 2 = 2 := by norm_num [exponent]
  apply lpNorm_le_of_eLpNorm (mul_nonneg (by positivity) lpNorm_nonneg)
  rw [← eLpNorm_map_measure hfmap.aestronglyMeasurable hcont.measurable.aemeasurable]
  calc
    _ ≤ eLpNorm f 2 (c • volume.restrict T) := eLpNorm_mono_measure _ hμ
    _ = c ^ (2 : ENNReal).toReal⁻¹ * eLpNorm f 2 (volume.restrict T) :=
      by
        rw [eLpNorm_smul_measure_of_ne_top (by norm_num) f c hf.aestronglyMeasurable]
        simp only [smul_eq_mul, ENNReal.toReal_inv, one_div]
    _ ≤ ENNReal.ofReal (2 ^ d * normLp 2 (volume.restrict T) f) := by
      rw [ENNReal.ofReal_mul (by positivity), normLp, he, ofReal_lpNorm hf]
      exact mul_le_mul_left hce _

private def cutFlux (χ : Point d → ℝ) (u : Field d m) (W : FluxField d m) : FluxField d m :=
  fun x => χ x • W x + vec (fun (i, α) => derivCoord i χ x * u x α)

private theorem localized_test {D : Set (Point d)} (hD : IsOpen D)
    {u : Field d m} {W : FluxField d m} (h : HasWeakGradientOn D u W)
    {χ : Point d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ D) (i : Fin d) {φ : Field d m}
    (hφ : EnergyTest .dirichlet univ φ) :
    let f := fun x => inner ℝ (χ x • u x) (derivCoord i φ x)
    let g := fun x => inner ℝ (fluxRow (cutFlux χ u W) i x) (φ x)
    Integrable f volume ∧ Integrable g volume ∧ (∫ x, f x) = -(∫ x, g x) := by
  have hz (x : Point d) (hx : x ∉ D) : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun hm => hx (hχD hm)),
      image_eq_zero_of_notMem_tsupport (fun hm => hx (hχD (tsupport_fderiv_subset ℝ hm)))⟩
  obtain ⟨hu, _, hweak⟩ := h
  obtain ⟨hφs, _, _⟩ := hφ
  let U : Field d m := fun x => χ x • u x
  let Z := cutFlux χ u W
  have hdχ : Continuous (derivCoord i χ) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcχ : HasCompactSupport (derivCoord i χ) := hc.fderiv_apply ℝ (basis i)
  let ψ : Field d m := fun x => χ x • φ x
  have hψ : EnergyTest .dirichlet D ψ := by
    change EnergyTest .dirichlet D (χ • φ)
    exact ⟨hχ.smul hφs, HasCompactSupport.smul_right (f' := φ) hc,
      fun _ => (tsupport_smul_subset_left χ φ).trans hχD⟩
  obtain ⟨ha, hb, hab⟩ := hweak i ψ hψ
  let f := fun x => inner ℝ (U x) (derivCoord i φ x)
  let g := fun x => inner ℝ (fluxRow Z i x) (φ x)
  let k := fun x => inner ℝ (u x) (derivCoord i χ x • φ x)
  have ha' : (fun x => inner ℝ (u x) (derivCoord i ψ x)) = f + k := by
    funext x
    have hder : derivCoord i ψ x = χ x • derivCoord i φ x + derivCoord i χ x • φ x := by
      change fderiv ℝ (χ • φ) x (basis i) = _
      rw [((hχ.differentiable (by simp) x).hasFDerivAt.smul
        (hφs.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [hder, inner_add_right, real_inner_smul_right]
    change _ + k x = inner ℝ (χ x • u x) (derivCoord i φ x) + k x
    rw [real_inner_smul_left]
  have hg' : g = (fun x => inner ℝ (fluxRow W i x) (ψ x)) + k := by
    have hrow (x : Point d) : fluxRow Z i x =
        χ x • fluxRow W i x + derivCoord i χ x • u x := by
      apply WithLp.ofLp_injective 2
      funext α
      rfl
    funext x
    change inner ℝ (fluxRow Z i x) (φ x) =
      inner ℝ (fluxRow W i x) (χ x • φ x) + inner ℝ (u x) (derivCoord i χ x • φ x)
    rw [hrow, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
  have hfD : support f ⊆ D := by
    intro x hx
    by_contra hxd
    exact hx (by simp only [f, U, (hz x hxd).1, zero_smul, inner_zero_left])
  have hgD : support g ⊆ D := by
    intro x hx
    by_contra hxd
    exact hx (by simp only [hg', Pi.add_apply, ψ, k, derivCoord, (hz x hxd).1, (hz x hxd).2,
      zero_apply, zero_smul, inner_zero_right, add_zero])
  have hk : Integrable k (volume.restrict D) := by
    have htest : MemLp (fun x => derivCoord i χ x • φ x) 2 (volume.restrict D) :=
      (hdχ.smul hφs.continuous).memLp_of_hasCompactSupport (HasCompactSupport.smul_right (f' := φ) hcχ)
    exact integrableInner hu htest
  have hf : Integrable f (volume.restrict D) := by
    rw [ha'] at ha
    simpa only [add_sub_cancel_right] using ha.sub hk
  have hg : Integrable g (volume.restrict D) := by rw [hg']; exact hb.add hk
  have hEq : (∫ x in D, f x) = -(∫ x in D, g x) := by
    rw [ha', integral_add' hf hk] at hab
    rw [hg', integral_add' hb hk]
    linarith only [hab]
  have hfI := (integrableOn_iff_integrable_of_support_subset hfD).mp hf
  have hgI := (integrableOn_iff_integrable_of_support_subset hgD).mp hg
  have eqInt (r : Point d → ℝ) (hr : support r ⊆ D) :
      (∫ x in D, r x) = ∫ x, r x := by
    rw [← integral_indicator hD.measurableSet, indicator_eq_self.2 hr]
  rw [eqInt f hfD, eqInt g hgD] at hEq
  exact ⟨hfI, hgI, hEq⟩

private theorem localized_gradient {D K : Set (Point d)} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn D u W) :
    ∃ U : Field d m, ∃ Z : FluxField d m,
      HasWeakGradientOn univ U Z ∧ EqOn U u K ∧ EqOn Z W K ∧
        support U ⊆ D ∧ support Z ⊆ D := by
  obtain ⟨χ, hχ, hc, hχD, hχK⟩ := cutoff hK hD hKD
  let U : Field d m := fun x => χ x • u x
  let Z := cutFlux χ u W
  have hdχ (i : Fin d) : Continuous (derivCoord i χ) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcχ (i : Fin d) : HasCompactSupport (derivCoord i χ) := hc.fderiv_apply ℝ (basis i)
  have hz (x : Point d) (hx : x ∉ D) : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun hm => hx (hχD hm)),
      image_eq_zero_of_notMem_tsupport (fun hm => hx (hχD (tsupport_fderiv_subset ℝ hm)))⟩
  have ui : MemLp (D.indicator u) 2 volume := (memLp_indicator_iff_restrict hD.measurableSet).mpr h.1
  have wi : MemLp (D.indicator W) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr h.2.1
  have χi : MemLp χ ⊤ volume := hχ.continuous.memLp_of_hasCompactSupport hc
  have hU : MemLp U 2 volume := by
    have hmem : MemLp (χ • D.indicator u) 2 volume := χi.smul ui
    refine (memLp_congr_ae (f := χ • D.indicator u) (g := U) (Eventually.of_forall (fun x => ?_))).mp hmem
    by_cases hx : x ∈ D
    · simp [U, hx]
    · simp [U, hx, (hz x hx).1]
  have hZ : MemLp Z 2 volume := by
    have hmem : MemLp (χ • D.indicator W) 2 volume := χi.smul wi
    have hcorr : MemLp (fun x => vec (fun (i, α) =>
        derivCoord i χ x * D.indicator u x α)) 2 volume := by
      apply MemLp.of_eval_piLp
      rintro ⟨i, α⟩
      have hdi : MemLp (derivCoord i χ) ⊤ volume := (hdχ i).memLp_of_hasCompactSupport (hcχ i)
      exact hdi.mul (ui.eval_piLp α)
    refine (memLp_congr_ae (g := Z) (Eventually.of_forall (fun x => ?_))).mp (hmem.add hcorr)
    by_cases hx : x ∈ D
    · simp [Z, cutFlux, hx]
    · simp [Z, cutFlux, derivCoord, hx, (hz x hx).1, (hz x hx).2, vec]
  refine ⟨U, Z, ⟨by simpa using hU, by simpa using hZ, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i φ hφ
    simpa only [Measure.restrict_univ] using localized_test hD h hχ hc hχD i hφ
  · intro x hx
    have h1 : χ x = 1 := subset_of_mem_nhdsSet hχK hx
    simp [U, h1]
  · intro x hx
    have h1 : χ =ᶠ[𝓝 x] fun _ => 1 := mem_nhdsSet_iff_forall.mp hχK x hx
    have hd0 : fderiv ℝ χ x = 0 :=
      h1.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).fderiv
    simp [Z, cutFlux, h1.eq_of_nhds, hd0, derivCoord, vec, Pi.zero_def]
  · intro x hx
    by_contra hxd
    exact hx (by simp [U, (hz x hxd).1])
  · intro x hx
    by_contra hxd
    exact hx (by simp [Z, cutFlux, derivCoord, (hz x hxd).1, (hz x hxd).2, vec, Pi.zero_def])

private theorem restrictLocalized {S : Set (Point d)} (hS : MeasurableSet S)
    {U : Field d m} {Z : FluxField d m} (h : HasWeakGradientOn univ U Z)
    (hu : support U ⊆ S) (hz : support Z ⊆ S) : HasWeakGradientOn S U Z := by
  have hU : MemLp U 2 volume := by simpa only [Measure.restrict_univ] using h.1
  have hZ : MemLp Z 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
  refine ⟨hU.mono_measure Measure.restrict_le_self, hZ.mono_measure Measure.restrict_le_self, ?_⟩
  intro i φ hφ
  have ht : EnergyTest .dirichlet univ φ := ⟨hφ.1, hφ.2.1, fun _ => subset_univ _⟩
  obtain ⟨hUi, hZi, he⟩ := h.2.2 i φ ht
  rw [Measure.restrict_univ] at hUi hZi he
  have eqInt (f : Point d → ℝ) (hf : support f ⊆ S) : (∫ x in S, f x) = ∫ x, f x := by
    rw [← integral_indicator hS, indicator_eq_self.2 hf]
  refine ⟨hUi.mono_measure Measure.restrict_le_self, hZi.mono_measure Measure.restrict_le_self, ?_⟩
  rw [eqInt, eqInt, he]
  · intro x hx
    by_contra hxs
    have hz0 : Z x = 0 := notMem_support.mp (fun hm => hxs (hz hm))
    have hrow : fluxRow Z i x = 0 := by
      apply WithLp.ofLp_injective 2
      funext α
      change Z x (i, α) = (0 : Value m) α
      rw [hz0]
      rfl
    exact hx (by change inner ℝ (fluxRow Z i x) (φ x) = 0; rw [hrow, inner_zero_left])
  · intro x hx
    by_contra hxs
    exact hx (by
      change inner ℝ (U x) (derivCoord i φ x) = 0
      rw [notMem_support.mp (fun hm => hxs (hu hm)), inner_zero_left])

private theorem continuous_pullback_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Point d)} [IsFiniteMeasure μ] (a : Point d)
    (g : BoundedContinuousFunction (Point d) E) {s b : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 1)) (hb₀ : ∀ j, 0 ≤ b j) (hb₁ : ∀ j, b j ≤ 1) :
    Tendsto (fun j => normLp 2 μ (b j • (g ∘ inward a (s j)) - (g : Point d → E))) atTop
      (𝓝 0) := by
  let F : ℕ → Point d → E := fun j x => b j • g (inward a (s j) x) - g x
  have hF (j : ℕ) : Continuous (F j) := by
    have hi : Continuous (inward a (s j)) := continuous_const.add
      (continuous_id.const_smul (s j))
    exact ((g.continuous.comp hi).const_smul (b j)).sub g.continuous
  have hn (j : ℕ) (x : Point d) : ‖F j x‖ ≤ 2 * ‖g‖ := by
    calc
      _ ≤ ‖b j • g (inward a (s j) x)‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ 2 * ‖g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hb₀ j), two_mul]
        exact add_le_add ((mul_le_mul_of_nonneg_right (hb₁ j) (norm_nonneg _)).trans
          (by simpa only [one_mul] using g.norm_coe_le_norm (inward a (s j) x)))
          (g.norm_coe_le_norm x)
  have hlim (x : Point d) : Tendsto (fun j => F j x) atTop (𝓝 0) := by
    have hx : Tendsto (fun j => inward a (s j) x) atTop (𝓝 x) := by
      simpa [inward] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).smul
        (tendsto_const_nhds (x := a)) |>.add (hs.smul (tendsto_const_nhds (x := x)))
    have hgc : Tendsto g (𝓝 x) (𝓝 (g x)) := g.continuous.continuousAt
    simpa [F] using (hb.smul (hgc.comp hx)).sub (tendsto_const_nhds (x := g x))
  have hi : Tendsto (fun j => ∫ x, ‖F j x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun j x => ‖F j x‖ ^ 2) (f := fun _ => 0) (fun _ => (2 * ‖g‖) ^ 2)
      (fun j => ((hF j).norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hn j x) _))
      (Eventually.of_forall (fun x => by simpa using (hlim x).norm.pow 2))
    simpa only [integral_zero] using hdom
  have hc : Continuous (fun t : ℝ => t ^ (2 : ℝ)⁻¹) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  have hroot := (hc.continuousAt (x := 0)).tendsto.comp hi
  have hformula (j : ℕ) : normLp 2 μ (F j) = (∫ x, ‖F j x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [normLp, exponentTwo, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hF j).aestronglyMeasurable]
    norm_num [Real.rpow_two]
  change Tendsto (fun j => normLp 2 μ (F j)) atTop (𝓝 0)
  simpa only [Function.comp_def, id, ← hformula, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    using hroot

private theorem inward_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Domain d) {a : Point d} (ha : a ∈ Ω.interior)
    {s b : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1)) (hs₀ : ∀ j, 1 / 2 ≤ s j)
    (hs₁ : ∀ j, s j < 1) (hb : Tendsto b atTop (𝓝 1))
    (hb₀ : ∀ j, 0 ≤ b j) (hb₁ : ∀ j, b j ≤ 1)
    {f : Point d → E} (hf : MemLp f 2 (bulk Ω)) :
    Tendsto (fun j => normLp 2 (bulk Ω) (b j • (f ∘ inward a (s j)) - f)) atTop
      (𝓝 0) := by
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  let C : ℝ := 2 ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmaps (j : ℕ) : MapsTo (inward a (s j)) Ω.interior Ω.interior :=
    fun _ hx => inward_mem Ω ha (by linarith [hs₀ j]) (hs₁ j) (subset_closure hx)
  have pull (j : ℕ) {u : Point d → E} (hu : MemLp u 2 (bulk Ω)) :
      MemLp (b j • (u ∘ inward a (s j))) 2 (bulk Ω) ∧
        normLp 2 (bulk Ω) (b j • (u ∘ inward a (s j))) ≤ C * normLp 2 (bulk Ω) u := by
    obtain ⟨hm, hl⟩ := inward_pullback (domainOpen Ω).measurableSet a (hs₀ j) (hmaps j) hu
    refine ⟨hm.const_smul _, ?_⟩
    rw [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (hb₀ j)]
    exact ((mul_le_mul_of_nonneg_right (hb₁ j) lpNorm_nonneg).trans_eq (one_mul _)).trans hl
  refine tendsto_order.mpr ⟨fun l hl => Eventually.of_forall (fun _ => hl.trans_le lpNorm_nonneg),
    fun ε hε => ?_⟩
  let η := ε / (4 * (C + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨g, hgerr, hg⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num) ((ENNReal.ofReal_pos.mpr hη).ne')
  have hfg : normLp 2 (bulk Ω) (f - (g : Point d → E)) ≤ η := lpNorm_le_of_eLpNorm hη.le hgerr
  have hgf : normLp 2 (bulk Ω) ((g : Point d → E) - f) ≤ η :=
    (lpNorm_sub_comm (g : Point d → E) f _ _).trans_le hfg
  filter_upwards [(continuous_pullback_limit (μ := bulk Ω) a g hs hb hb₀ hb₁).eventually (gt_mem_nhds
    (show 0 < ε / 2 by positivity))] with j hj
  let P : (Point d → E) → (Point d → E) := fun u => b j • (u ∘ inward a (s j))
  have hP : P f - P g = P (f - (g : Point d → E)) := by
    funext x
    exact (smul_sub _ _ _).symm
  have hsmall := (pull j (hf.sub hg)).2.trans (mul_le_mul_of_nonneg_left hfg hC)
  have htriangle :=
    lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := f) (pull j hf).1 (pull j hg).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have htriangle' :=
    lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := f) (pull j hg).1 hg
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change lpNorm (P f - f) 2 (bulk Ω) ≤
    lpNorm (P f - P g) 2 (bulk Ω) + lpNorm (P g - f) 2 (bulk Ω) at htriangle
  change lpNorm (P g - f) 2 (bulk Ω) ≤
    lpNorm (P g - (g : Point d → E)) 2 (bulk Ω) + lpNorm ((g : Point d → E) - f) 2 (bulk Ω) at htriangle'
  simp only [hP, ← exponentTwo] at htriangle
  simp only [← exponentTwo] at htriangle'
  have hηeq : (C + 1) * η = ε / 4 := by
    dsimp [η]
    field_simp
  change normLp 2 (bulk Ω) (P g - (g : Point d → E)) < ε / 2 at hj
  change normLp 2 (bulk Ω) (P f - f) < ε
  change normLp 2 (bulk Ω) (P (f - g)) ≤ C * η at hsmall
  unfold normLp at hgf hj hsmall ⊢
  have hηmul : C * η + η = ε / 4 := by linarith
  linarith

public theorem lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {p : ℝ≥0∞} {u v : Point d → E} (h : u =ᵐ[μ] v) :
    lpNorm u p μ = lpNorm v p μ := congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private theorem inward_gradient {v : Field d m} (hv : ContDiff ℝ ∞ v)
    (a : Point d) (s : ℝ) : gradVec (v ∘ inward a s) = s • (gradVec v ∘ inward a s) := by
  funext x
  have hD : HasFDerivAt (inward a s) (s • ContinuousLinearMap.id ℝ (Point d)) x :=
    ((hasFDerivAt_id x).const_smul s).const_add ((1 - s) • a)
  have he := ((hv.differentiable (by simp) (inward a s x)).hasFDerivAt.comp x hD).fderiv
  apply WithLp.ofLp_injective 2
  funext ⟨i, α⟩
  simp [gradVec, vec, derivCoord, he]

private theorem smoothApprox {q : ℕ}
    (Ω : Domain (q + 1)) (u : Field (q + 1) m) (W : FluxField (q + 1) m)
    (h : HasWeakGradientOn Ω.interior u W) :
    ∀ δ > 0, ∃ v : Field (q + 1) m, ContDiff ℝ ∞ v ∧ MemLp v 2 (bulk Ω) ∧
      MemLp (gradVec v) 2 (bulk Ω) ∧ normLp 2 (bulk Ω) (v - u) < δ ∧
      normLp 2 (bulk Ω) (gradVec v - W) < δ := by
  intro δ hδ
  obtain ⟨a, ha⟩ := Ω.nonempty
  let s : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have hs : Tendsto s atTop (𝓝 1) := by
    have h₁ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub h₁
  have hs₀ (j : ℕ) : 1 / 2 ≤ s j := by
    dsimp [s]
    have h : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have hs₁ (j : ℕ) : s j < 1 := by
    exact sub_lt_self _ (by positivity)
  have hc := inward_limit Ω ha hs hs₀ hs₁ (b := fun _ => 1)
    tendsto_const_nhds (fun _ => zero_le_one) (fun _ => le_rfl) h.1
  have hgrad := inward_limit Ω ha hs hs₀ hs₁ hs (fun j => by linarith [hs₀ j])
    (fun j => (hs₁ j).le) h.2.1
  have hδ₂ : 0 < δ / 2 := by positivity
  obtain ⟨j, hj, hj'⟩ := ((hc.eventually (gt_mem_nhds hδ₂)).and
    (hgrad.eventually (gt_mem_nhds hδ₂))).exists
  simp only [one_smul] at hj
  let I := inward a (s j)
  have hI : MapsTo I (closure Ω.interior) Ω.interior :=
    inward_mem Ω ha (by linarith [hs₀ j]) (hs₁ j)
  have hIc : ContDiff ℝ ∞ I := contDiff_const.add (contDiff_id.const_smul _)
  let K := I '' closure Ω.interior
  have hK : IsCompact K :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure).image
      hIc.continuous
  obtain ⟨U, Z, hUZ, hU, hZ, hUs, hZs⟩ := localized_gradient (domainOpen Ω) hK
    (show K ⊆ Ω.interior from image_subset_iff.mpr hI) h
  obtain ⟨r, hr, hball⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point (q + 1))
  let R := r + 1
  let S := Metric.ball (0 : Point (q + 1)) R
  have hrR : r < R := lt_add_one _
  have hΩS : Ω.interior ⊆ S := hball.trans (Metric.ball_subset_ball hrR.le)
  have hUS := restrictLocalized (S := S) measurableSet_ball hUZ
    (hUs.trans hΩS) (hZs.trans hΩS)
  have rimZero {E : Type} [Zero E] {f : Point (q + 1) → E} (hf : support f ⊆ Ω.interior) :
      f =ᵐ[volume.restrict (S \ Metric.closedBall 0 r)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_closedBall)
      (μ := (volume : Measure (Point (q + 1))))] with x hx
    exact notMem_support.mp (fun hm => hx.2 (Metric.ball_subset_closedBall (hball (hf hm))))
  obtain ⟨wseq, wmem, wlim⟩ := FlatWeakTestDensity.proof (q := q) true .conormal R r hr hrR U Z
    (by simpa only [flatRegion, ite_true, univ_inter] using hUS)
    (by intro hf; cases hf)
    (by simpa only [flatRegion, ite_true, univ_inter] using rimZero hUs)
    (by simpa only [flatRegion, ite_true, univ_inter] using rimZero hZs)
  let η := δ / (2 * 2 ^ (q + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨k, hsmall⟩ := (wlim.eventually (gt_mem_nhds hη)).exists
  let w := wseq k
  obtain ⟨hw, _, hwm, hwgm⟩ := wmem k
  simp only [flatRegion, ite_true, univ_inter] at hwm hwgm hsmall
  change normLp 2 (volume.restrict S) (w - U) +
    normLp 2 (volume.restrict S) (gradVec w - Z) < η at hsmall
  let v := w ∘ I
  have pull (E : Type) [NormedAddCommGroup E] {f : Point (q + 1) → E}
      (hf : MemLp f 2 (volume.restrict S)) :
      MemLp (f ∘ I) 2 (bulk Ω) ∧
        normLp 2 (bulk Ω) (f ∘ I) ≤ 2 ^ (q + 1) * normLp 2 (volume.restrict S) f :=
    inward_pullback (S := Ω.interior) (T := S) measurableSet_ball a (hs₀ j)
      (fun _ hx => hΩS (hI (subset_closure hx))) hf
  have htest := (pull _ hwm).1
  have hvg : gradVec v = s j • (gradVec w ∘ I) := inward_gradient hw.1 a (s j)
  have htestG : MemLp (gradVec v) 2 (bulk Ω) := hvg ▸ (pull _ hwgm).1.const_smul _
  have hvalAE : (U ∘ I) =ᵐ[bulk Ω] (u ∘ I) :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono (fun x hx =>
      hU (mem_image_of_mem I (subset_closure hx)))
  have hgradAE : (Z ∘ I) =ᵐ[bulk Ω] (W ∘ I) :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono (fun x hx =>
      hZ (mem_image_of_mem I (subset_closure hx)))
  have hn : 0 ≤ s j := by linarith [hs₀ j]
  have h1 : normLp 2 (bulk Ω) (v - U ∘ I) ≤ 2 ^ (q + 1) * normLp 2 (volume.restrict S) (w - U) :=
    (pull _ (hwm.sub hUS.1)).2
  have h2 : normLp 2 (bulk Ω) (gradVec v - s j • (Z ∘ I)) ≤
      2 ^ (q + 1) * normLp 2 (volume.restrict S) (gradVec w - Z) := by
    rw [hvg, ← smul_sub, normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hn]
    have hp := (pull _ (hwgm.sub hUS.2.1)).2
    exact ((mul_le_mul_of_nonneg_right (hs₁ j).le lpNorm_nonneg).trans_eq (one_mul _)).trans hp
  have huerr : normLp 2 (volume.restrict S) (w - U) < η :=
    lt_of_le_of_lt (le_add_of_nonneg_right lpNorm_nonneg) hsmall
  have hzerr : normLp 2 (volume.restrict S) (gradVec w - Z) < η :=
    lt_of_le_of_lt (le_add_of_nonneg_left lpNorm_nonneg) hsmall
  have hηeq : (2 : ℝ) ^ (q + 1) * η = δ / 2 := by
    dsimp [η]
    field_simp
  have hsum1 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := u)
    htest (pull _ hUS.1).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsum2 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := W)
    htestG ((pull _ hUS.2.1).1.const_smul (s j)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨v, hw.1.comp hIc, htest, htestG, ?_, ?_⟩
  · change normLp 2 (bulk Ω) (u ∘ I - u) < δ / 2 at hj
    simp only [normLp, exponentTwo] at hj h1 ⊢
    rw [← lpNorm_congr_ae (hvalAE.sub (EventuallyEq.rfl : u =ᵐ[bulk Ω] u))] at hj
    have hh := mul_lt_mul_of_pos_left huerr (show 0 < (2 : ℝ) ^ (q + 1) by positivity)
    simp only [normLp, exponentTwo] at hh
    change lpNorm (v - u) 2 (bulk Ω) ≤ _ at hsum1
    linarith
  · change normLp 2 (bulk Ω) (s j • (W ∘ I) - W) < δ / 2 at hj'
    have he : (s j • (Z ∘ I)) =ᵐ[bulk Ω] s j • (W ∘ I) :=
      hgradAE.mono (fun _ hh => congrArg (s j • ·) hh)
    simp only [normLp, exponentTwo] at hj' h2 ⊢
    rw [← lpNorm_congr_ae (he.sub (EventuallyEq.rfl : W =ᵐ[bulk Ω] W))] at hj'
    have hh := mul_lt_mul_of_pos_left hzerr (show 0 < (2 : ℝ) ^ (q + 1) by positivity)
    simp only [normLp, exponentTwo] at hh
    linarith

/-- Smooth approximation in both the field and its supplied weak gradient. -/
public theorem RateSmoothHOneDense.proof : RateSmoothHOneDense.Stmt := by
  intro d m Ω u W hd h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  choose v hv hv₂ hvG hu hW using fun j => smoothApprox Ω u W h (δ j) (hδ j)
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨v, fun j => ⟨hv j, hv₂ j, hvG j⟩,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun j => (hu j).le) hlim,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun j => (hW j).le) hlim⟩

end BoundaryLayers
