/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Weak transport with a constant volume Jacobian. SLN L6336–6358 gives the
affine coefficient and source transformation. The graph shear adds the
divergence-free columns of the shear. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

private theorem sum_coord_basis (x : Point d) : (∑ j, x j • basis j) = x := by
  simpa [basis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x

private theorem deriv_linear_combination (f : Field d m) (x v : Point d) :
    (∑ j, v j • derivCoord j f x) = fderiv ℝ f x v := by
  simp only [derivCoord, ← map_smul, ← map_sum, sum_coord_basis]

private theorem deriv_comp_column {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : Point d) :
    (∑ j, derivCoord i e z j • derivCoord j (φ ∘ e.symm) (e z)) =
      derivCoord i φ z := by
  rw [deriv_linear_combination]
  have hd := ((hφ.comp hΨ).differentiable (by simp) (e z)).hasFDerivAt.comp z
    ((hΦ.differentiable (by simp) z).hasFDerivAt)
  have hcomp : (φ ∘ e.symm) ∘ e = φ := by ext x α; simp
  rw [hcomp] at hd
  exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) hd.fderiv.symm

private theorem chart_column_contDiff {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d)) (i j : Fin d) :
    ContDiff ℝ ∞ (fun x => derivCoord i e (e.symm x) j) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    ((((ContinuousLinearMap.apply ℝ (Point d) (basis i)).contDiff.comp
      (hΦ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω)))).comp hΨ))
  simpa [derivCoord, Function.comp_def] using h

private theorem deriv_test_column_sum {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    (hdiv : ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0)
    {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (z : Point d) :
    (∑ j, derivCoord j (fun x => derivCoord i e (e.symm x) j • φ (e.symm x)) (e z)) =
      derivCoord i φ z := by
  let v := fun j (x : Point d) => derivCoord i e (e.symm x) j
  have hv (j : Fin d) : ContDiff ℝ ∞ (v j) := chart_column_contDiff hΦ hΨ i j
  have hd (j : Fin d) :
      derivCoord j (fun x => v j x • φ (e.symm x)) (e z) =
        derivCoord j (v j) (e z) • φ z + v j (e z) • derivCoord j (φ ∘ e.symm) (e z) := by
    have hc := (((hv j).differentiable (by simp) (e z)).hasFDerivAt.smul
      (((hφ.comp hΨ).differentiable (by simp) (e z)).hasFDerivAt))
    have he := congrArg (fun L : Point d →L[ℝ] Value m => L (basis j)) hc.fderiv
    change derivCoord j (fun x => v j x • φ (e.symm x)) (e z) = _ at he
    simpa [derivCoord, Function.comp_def, add_comm] using he
  change (∑ j, derivCoord j (fun x => v j x • φ (e.symm x)) (e z)) = _
  have hz : (∑ j, derivCoord j (v j) (e z)) = 0 := hdiv i (e z)
  simp only [hd, Finset.sum_add_distrib, ← Finset.sum_smul, hz, zero_smul, zero_add]
  simpa [v] using deriv_comp_column hΦ hΨ hφ i z

private theorem transported_test {e : Point d ≃ₜ Point d}
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {bc : BoundaryCondition} {T : Set (Point d)} {φ : Field d m}
    (hφ : EnergyTest bc T φ) : EnergyTest bc (e '' T) (φ ∘ e.symm) := by
  refine ⟨hφ.1.comp hΨ, hφ.2.1.comp_homeomorph e.symm, fun hbc x hx => ?_⟩
  rw [tsupport_comp_eq_preimage] at hx
  exact ⟨e.symm x, hφ.2.2 hbc hx, e.apply_symm_apply x⟩

private theorem map_patch_integral {e : Point d ≃ₜ Point d} {S : Set (Point d)}
    {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e (volume.restrict S) =
      ENNReal.ofReal c • volume.restrict (e '' S)) (f : Point d → ℝ) :
    (∫ z in S, f (e z)) = c * ∫ x in e '' S, f x := by
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  rw [← he.integral_map f, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul]

private theorem map_patch_memLp {e : Point d ≃ₜ Point d} {S : Set (Point d)}
    {c : ℝ} (hmap : Measure.map e (volume.restrict S) =
      ENNReal.ofReal c • volume.restrict (e '' S))
    {F : Type*} [NormedAddCommGroup F] {f : Point d → F} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict (e '' S))) :
    MemLp (f ∘ e) p (volume.restrict S) := by
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  apply he.memLp_map_measure_iff.mp
  rw [hmap]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem weakGradient_restrict {S T : Set (Point d)} (hT : MeasurableSet T)
    (hST : S ⊆ T) {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn T u W) : HasWeakGradientOn S u W := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono_set _ hST),
    h.2.1.mono_measure (Measure.restrict_mono_set _ hST), fun i φ hφ => ?_⟩
  obtain ⟨hL, hR, heq⟩ := h.2.2 i φ ⟨hφ.1, hφ.2.1, fun hb => (hφ.2.2 hb).trans hST⟩
  refine ⟨hL.mono_measure (Measure.restrict_mono_set _ hST),
    hR.mono_measure (Measure.restrict_mono_set _ hST), ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (f := fun x => inner ℝ (u x) (derivCoord i φ x)),
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (f := fun x => inner ℝ (fluxRow W i x) (φ x))]
  · exact heq
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hφ.2.2 rfl hm)), inner_zero_right]
  · intro x hx
    simp [derivCoord, fderiv_of_notMem_tsupport ℝ (fun hm => hx.2 (hφ.2.2 rfl hm))]

private theorem weakGradient_congr {S : Set (Point d)} (hS : MeasurableSet S)
    {u v : Field d m} {V W : FluxField d m} (hu : EqOn u v S) (hW : EqOn W V S)
    (h : HasWeakGradientOn S u W) : HasWeakGradientOn S v V := by
  have hv : u =ᵐ[volume.restrict S] v := (ae_restrict_mem hS).mono hu
  have hw : W =ᵐ[volume.restrict S] V := (ae_restrict_mem hS).mono hW
  refine ⟨MemLp.ae_eq hv h.1, MemLp.ae_eq hw h.2.1, fun i φ hφ => ?_⟩
  obtain ⟨hL, hR, heq⟩ := h.2.2 i φ hφ
  have hA : (fun x => inner ℝ (u x) (derivCoord i φ x)) =ᵐ[volume.restrict S]
      (fun x => inner ℝ (v x) (derivCoord i φ x)) := hv.mono fun x hx => by dsimp; rw [hx]
  have hB : (fun x => inner ℝ (fluxRow W i x) (φ x)) =ᵐ[volume.restrict S]
      (fun x => inner ℝ (fluxRow V i x) (φ x)) := hw.mono fun x hx => by simp [fluxRow, hx]
  exact ⟨hL.congr hA, hR.congr hB, by
    rwa [← integral_congr_ae hA, ← integral_congr_ae hB]⟩

private theorem pullGradient_memLp {S : Set (Point d)} (hS : MeasurableSet S)
    {e : Point d ≃ₜ Point d} (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    {C : ℝ} (hC : ∀ z ∈ S, ‖fderiv ℝ e z‖ ≤ C)
    {W : FluxField d m} (hW : MemLp (W ∘ e) 2 (volume.restrict S)) :
    MemLp (patchPullGradient e W) 2 (volume.restrict S) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  let v := fun (ij : Fin d × Fin m) (j : Fin d) (z : Point d) =>
    derivCoord ij.1 e z j * W (e z) (j, ij.2)
  have hv (ij : Fin d × Fin m) (j : Fin d) :
      MemLp (fun z => v ij j z) 2 (volume.restrict S) := by
    have hcont : Continuous (fun z => derivCoord ij.1 e z j) := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Point d) (basis ij.1)).continuous.comp
          (hΦ.continuous_fderiv (by simp)))
      simpa [derivCoord, Function.comp_def] using hc
    refine hW.of_le_mul (c := C)
      (hcont.aestronglyMeasurable.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (j, ij.2)).continuous.comp_aestronglyMeasurable
          hW.aestronglyMeasurable)) ((ae_restrict_mem hS).mono fun z hz => ?_)
    change ‖derivCoord ij.1 e z j * W (e z) (j, ij.2)‖ ≤ C * ‖W (e z)‖
    rw [norm_mul]
    refine mul_le_mul ?_ (PiLp.norm_apply_le _ _) (norm_nonneg _) ?_
    · refine (PiLp.norm_apply_le _ _).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      simpa [basis, PiLp.norm_single] using hC z hz
    · exact (norm_nonneg _).trans (hC z hz)
  have hsum : MemLp (fun z => ∑ ij, (∑ j, v ij j z) • b ij) 2 (volume.restrict S) := by
    apply memLp_finsetSum
    intro ij _
    have hscalar : MemLp (fun z => ∑ j, v ij j z) 2 (volume.restrict S) :=
      memLp_finsetSum Finset.univ fun j _ => hv ij j
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b ij)).comp_memLp' hscalar
  convert hsum using 1
  funext z
  exact (b.sum_repr (patchPullGradient e W z)).symm

private theorem chart_column_test {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {S : Set (Point d)} {φ : Field d m} (hφ : EnergyTest .dirichlet S φ)
    (i j : Fin d) :
    EnergyTest .dirichlet (e '' S) (fun x => derivCoord i e (e.symm x) j • φ (e.symm x)) := by
  have hψ : EnergyTest .dirichlet (e '' S) (φ ∘ e.symm) := transported_test hΨ hφ
  let v : Point d → ℝ := fun x => derivCoord i e (e.symm x) j
  change EnergyTest .dirichlet (e '' S) (v • (φ ∘ e.symm))
  refine ⟨(chart_column_contDiff hΦ hΨ i j).smul hψ.1, ?_, ?_⟩
  · exact HasCompactSupport.smul_left (f := v) hψ.2.1
  · intro _
    exact (tsupport_smul_subset_right v (φ ∘ e.symm)).trans (hψ.2.2 rfl)

private theorem weakGradient_pull {S : Set (Point d)} (hS : MeasurableSet S)
    {e : Point d ≃ₜ Point d} (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {C c : ℝ} (hC : ∀ z ∈ S, ‖fderiv ℝ e z‖ ≤ C) (hc : 0 < c)
    (hmap : Measure.map e (volume.restrict S) =
      ENNReal.ofReal c • volume.restrict (e '' S))
    (hdiv : ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0)
    {u : Field d m} {W : FluxField d m} (h : HasWeakGradientOn (e '' S) u W) :
    HasWeakGradientOn S (u ∘ e) (patchPullGradient e W) := by
  refine ⟨map_patch_memLp hmap h.1, pullGradient_memLp hS hΦ hC (map_patch_memLp hmap h.2.1),
    fun i φ hφ => ?_⟩
  let ψ : Field d m := φ ∘ e.symm
  let v := fun (j : Fin d) (x : Point d) => derivCoord i e (e.symm x) j
  have htest (j : Fin d) : EnergyTest .dirichlet (e '' S) (fun x => v j x • ψ x) :=
    chart_column_test hΦ hΨ hφ i j
  let L := fun (j : Fin d) (x : Point d) => inner ℝ (u x) (derivCoord j (fun y => v j y • ψ y) x)
  let R := fun (j : Fin d) (x : Point d) => inner ℝ (fluxRow W j x) (v j x • ψ x)
  have htest' (j : Fin d) : Integrable (L j) (volume.restrict (e '' S)) ∧
      Integrable (R j) (volume.restrict (e '' S)) ∧
      (∫ x in e '' S, L j x) = -(∫ x in e '' S, R j x) :=
    h.2.2 j (fun x => v j x • ψ x) (htest j)
  have hL : ∀ j, Integrable (L j) (volume.restrict (e '' S)) := fun j => (htest' j).1
  have hR : ∀ j, Integrable (R j) (volume.restrict (e '' S)) := fun j => (htest' j).2.1
  have hsumL : (fun z => ∑ j, L j (e z)) =
      (fun z => inner ℝ (u (e z)) (derivCoord i φ z)) := by
    funext z
    simp only [L, ← inner_sum]
    exact congrArg (inner ℝ (u (e z))) (deriv_test_column_sum hΦ hΨ hdiv hφ.1 i z)
  have hsumR : (fun z => ∑ j, R j (e z)) =
      (fun z => inner ℝ (fluxRow (patchPullGradient e W) i z) (φ z)) := by
    have hrow (z : Point d) :
        fluxRow (patchPullGradient e W) i z =
          ∑ j, derivCoord i e z j • fluxRow W j (e z) := by
      ext α
      change _ = (EuclideanSpace.proj (𝕜 := ℝ) α) (∑ j, derivCoord i e z j • fluxRow W j (e z))
      simp only [map_sum, map_smul]
      rfl
    funext z
    rw [hrow, sum_inner]
    simp only [R, v, ψ, Function.comp_apply, e.symm_apply_apply, real_inner_smul_right,
      real_inner_smul_left]
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hInt (f : Point d → ℝ) (hf : Integrable f (volume.restrict (e '' S))) :
      Integrable (fun z => f (e z)) (volume.restrict S) := by
    apply he.integrable_map_iff.mp
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hIL := fun j => hInt (L j) (hL j)
  have hIR := fun j => hInt (R j) (hR j)
  have hIL' : Integrable (fun z => ∑ j, L j (e z)) (volume.restrict S) :=
    integrable_finsetSum Finset.univ fun j _ => hIL j
  have hIR' : Integrable (fun z => ∑ j, R j (e z)) (volume.restrict S) :=
    integrable_finsetSum Finset.univ fun j _ => hIR j
  refine ⟨hsumL ▸ hIL', hsumR ▸ hIR', ?_⟩
  have hintegralL :
      (∫ z in S, ∑ j, L j (e z)) = ∑ j, ∫ z in S, L j (e z) :=
    integral_finsetSum Finset.univ (fun j _ => hIL j)
  have hintegralR :
      (∫ z in S, ∑ j, R j (e z)) = ∑ j, ∫ z in S, R j (e z) :=
    integral_finsetSum Finset.univ (fun j _ => hIR j)
  change (∫ z in S, inner ℝ (u (e z)) (derivCoord i φ z)) =
    -(∫ z in S, inner ℝ (fluxRow (patchPullGradient e W) i z) (φ z))
  rw [← hsumL, ← hsumR, hintegralL, hintegralR, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (∫ x in e '' S, L j x) = -(∫ x in e '' S, R j x) := (htest' j).2.2
  rw [map_patch_integral hc hmap (L j), map_patch_integral hc hmap (R j), hj, mul_neg]



private theorem inner_flux_eq_sum (U V : Vec (Fin d × Fin m)) :
    inner ℝ U V = ∑ i, ∑ α, U (i, α) * V (i, α) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    mul_comm]

/-- Apply the chart derivative to the spatial slot of the test pairing. -/
public theorem patchPullFlux_pair {a : ℝ} {Φ Ψ : Point d → Point d}
    (G : FluxField d m) (z : Point d) {V V' : Vec (Fin d × Fin m)}
    (hV : ∀ j α, (∑ i, derivCoord j Ψ (Φ z) i * V' (i, α)) = V (j, α)) :
    inner ℝ (patchPullFlux a Φ Ψ G z) V' = a ^ 2 * inner ℝ (G (Φ z)) V := by
  simp only [inner_flux_eq_sum, patchPullFlux]
  change (∑ i, ∑ α, (a ^ 2 * ∑ j, derivCoord j Ψ (Φ z) i * G (Φ z) (j, α)) * V' (i, α)) = _
  calc
    _ = a ^ 2 * ∑ i, ∑ α, ∑ j,
        G (Φ z) (j, α) * (derivCoord j Ψ (Φ z) i * V' (i, α)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext α
      congr 1
      funext j
      ring
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      simp_rw [show ∀ α : Fin m, (∑ i : Fin d, ∑ j : Fin d,
        G (Φ z) (j, α) * (derivCoord j Ψ (Φ z) i * V' (i, α))) =
          ∑ j : Fin d, G (Φ z) (j, α) * V (j, α) by
        intro α
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hV]]
      rw [Finset.sum_comm]

/-- The inverse derivative acts in both spatial slots of the coefficient. -/
public theorem patchPullCoeff_action {a : ℝ} {Φ Ψ : Point d → Point d}
    (A : Coeff d m) (W' : FluxField d m) (W : FluxField d m) (z : Point d)
    (hW : ∀ l β, (∑ j, derivCoord l Ψ (Φ z) j * W' z (j, β)) = W (Φ z) (l, β)) :
    actOnGradient (patchPullCoeff a Φ Ψ A) W' z =
      patchPullFlux a Φ Ψ (actOnGradient A W) z := by
  ext ⟨i, α⟩
  change (∑ j, ∑ β, (a ^ 2 * ∑ k, ∑ l, derivCoord k Ψ (Φ z) i *
    A (Φ z) k l α β * derivCoord l Ψ (Φ z) j) * W' z (j, β)) =
      a ^ 2 * ∑ k, derivCoord k Ψ (Φ z) i * ∑ l, ∑ β, A (Φ z) k l α β * W (Φ z) (l, β)
  let Q := fun i j => derivCoord j Ψ (Φ z) i
  calc
    _ = a ^ 2 * ∑ j, ∑ β, ∑ k, ∑ l,
        Q i k * (A (Φ z) k l α β * (Q j l * W' z (j, β))) := by
      simp only [Q, Finset.mul_sum, Finset.sum_mul]
      congr 1
      funext j
      congr 1
      funext β
      congr 1
      funext k
      congr 1
      funext l
      ring
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      calc
        _ = ∑ β, ∑ k, ∑ l, ∑ j,
            Q i k * (A (Φ z) k l α β * (Q j l * W' z (j, β))) := by
          apply Finset.sum_congr rfl
          intro β _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
        _ = _ := by
          have hQ (l : Fin d) (β : Fin m) :
              (∑ j, Q j l * W' z (j, β)) = W (Φ z) (l, β) := hW l β
          simp_rw [← Finset.mul_sum, hQ]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm

private theorem coordinate_chain {e : Point d ≃ₜ Point d}
    (hE : ContDiff ℝ ∞ (e.symm : Point d → Point d)) {φ : Field d m}
    (hφ : ContDiff ℝ ∞ φ) (j : Fin d) (z : Point d) :
    derivCoord j (φ ∘ e.symm) (e z) =
      ∑ i, derivCoord j e.symm (e z) i • derivCoord i φ z := by
  have hd := ((hφ.differentiable (by simp) (e.symm (e z))).hasFDerivAt.comp (e z)
    ((hE.differentiable (by simp) (e z)).hasFDerivAt)).fderiv
  have hcoord (v : Point d) : (∑ i, v i • basis i) = v := by
    simpa [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [derivCoord]
  rw [hd, ContinuousLinearMap.comp_apply, e.symm_apply_apply]
  simp_rw [← map_smul]
  rw [← map_sum, hcoord]

private theorem derivative_inverse_coordinate {e : Point d ≃ₜ Point d}
    (he : ContDiff ℝ ∞ (e : Point d → Point d))
    (hE : ContDiff ℝ ∞ (e.symm : Point d → Point d)) (z : Point d) (l k : Fin d) :
    ∑ j, derivCoord l e.symm (e z) j * derivCoord j e z k = if k = l then 1 else 0 := by
  have hd := ((he.differentiable (by simp) (e.symm (e z))).hasFDerivAt.comp (e z)
    ((hE.differentiable (by simp) (e z)).hasFDerivAt)).fderiv
  have hid : e ∘ e.symm = (id : Point d → Point d) := by funext x; simp
  rw [hid, fderiv_id, e.symm_apply_apply] at hd
  have hcoord (v : Point d) : (∑ i, v i • basis i) = v := by
    simpa [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have h := congrArg (fun T : Point d →L[ℝ] Point d => EuclideanSpace.proj k (T (basis l))) hd.symm
  change EuclideanSpace.proj k (fderiv ℝ e z (derivCoord l e.symm (e z))) =
    EuclideanSpace.proj k (basis l) at h
  rw [← hcoord (derivCoord l e.symm (e z)), map_sum, map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change (∑ i, derivCoord l e.symm (e z) i * derivCoord i e z k) = (basis l : Point d) k at h
  simpa [basis, PiLp.single_apply, eq_comm] using h

/-- The pulled gradient and the derivative of a physical test cancel the corresponding
inverse Jacobians in the coefficient pairing. -/
public theorem patchPullCoeff_pair {e : Point d ≃ₜ Point d}
    (he : ContDiff ℝ ∞ (e : Point d → Point d))
    (hE : ContDiff ℝ ∞ (e.symm : Point d → Point d)) {φ : Field d m}
    (hφ : ContDiff ℝ ∞ φ) (a : ℝ) (A : Coeff d m) (W G : FluxField d m) (z : Point d) :
    gradientPair (patchPullCoeff a e e.symm A) (patchPullGradient e W) (gradVec φ) z =
      a ^ 2 * gradientPair A W (gradVec (φ ∘ e.symm)) (e z) ∧
    inner ℝ (patchPullFlux a e e.symm G z) (gradVec φ z) =
      a ^ 2 * inner ℝ (G (e z)) (gradVec (φ ∘ e.symm) (e z)) := by
  have hV (j : Fin d) (α : Fin m) :
      ∑ i, derivCoord j e.symm (e z) i * gradVec φ z (i, α) =
        gradVec (φ ∘ e.symm) (e z) (j, α) := by
    change (∑ i, derivCoord j e.symm (e z) i * derivCoord i φ z α) =
      derivCoord j (φ ∘ e.symm) (e z) α
    have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) α) (coordinate_chain hE hφ j z)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact h.symm
  have hW (l : Fin d) (β : Fin m) :
      (∑ j, derivCoord l e.symm (e z) j * patchPullGradient e W z (j, β)) = W (e z) (l, β) := by
    change (∑ j, derivCoord l e.symm (e z) j * ∑ k, derivCoord j e z k * W (e z) (k, β)) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, derivative_inverse_coordinate he hE, ite_mul, one_mul, zero_mul]
    simp
  refine ⟨?_, patchPullFlux_pair G z hV⟩
  unfold gradientPair
  rw [patchPullCoeff_action A _ W z hW]
  exact patchPullFlux_pair (actOnGradient A W) z hV

private theorem patchIntegral_pull {e : Point d ≃ₜ Point d} {S T : Set (Point d)}
    {c a : ℝ} (hc : 0 < c) (hT : MeasurableSet T) (hST : e '' S ⊆ T)
    (hmap : Measure.map e (volume.restrict S) =
      ENNReal.ofReal c • volume.restrict (e '' S))
    {f F : Point d → ℝ} (hf : Integrable f (volume.restrict T))
    (hzero : ∀ x ∈ T \ e '' S, f x = 0) (hF : ∀ z, F z = a * f (e z)) :
    Integrable F (volume.restrict S) ∧ (∫ z in S, F z) = (a * c) * ∫ x in T, f x := by
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hcomp : Integrable (fun z => f (e z)) (volume.restrict S) := by
    apply he.integrable_map_iff.mp
    rw [hmap]
    exact (hf.mono_measure (Measure.restrict_mono_set _ hST)).smul_measure ENNReal.ofReal_ne_top
  rw [show F = (fun z => a * f (e z)) from funext hF]
  exact ⟨hcomp.const_mul _, by
    rw [integral_const_mul, map_patch_integral hc hmap,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST hzero, mul_assoc]⟩

private theorem weakEquation_pull_identity {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {c a : ℝ} (hc : 0 < c) {D H : Set (Point d)} (hD : MeasurableSet D) {b : Point d} {r : ℝ}
    (hB : e '' Metric.ball 0 2 ⊆ Metric.ball b r)
    (hside : ∀ z ∈ Metric.ball 0 2, e z ∈ D ↔ z ∈ H)
    (hmap : Measure.map e (volume.restrict (H ∩ Metric.ball 0 2)) =
      ENNReal.ofReal c • volume.restrict (e '' (H ∩ Metric.ball 0 2)))
    {bc : BoundaryCondition} {A : Coeff d m} {f u : Field d m} {G W : FluxField d m}
    (h : PatchWeakEquation bc D b r A f G u W)
    {φ : Field d m} (hφ : EnergyTest bc H φ) (hφB : tsupport φ ⊆ Metric.ball 0 2) :
    let T' := H ∩ Metric.ball 0 2
    let A' := patchPullCoeff a e e.symm A
    let W' := patchPullGradient e W
    let f' := fun z => a ^ 2 • f (e z)
    let G' := patchPullFlux a e e.symm G
    Integrable (gradientPair A' W' (gradVec φ)) (volume.restrict T') ∧
    Integrable (fun x => inner ℝ (f' x) (φ x)) (volume.restrict T') ∧
    Integrable (fun x => inner ℝ (G' x) (gradVec φ x)) (volume.restrict T') ∧
    (∫ x in T', gradientPair A' W' (gradVec φ) x) = volumeLoad T' f' G' φ := by
  dsimp
  let ψ : Field d m := φ ∘ e.symm
  let T := D ∩ Metric.ball b r
  let S := H ∩ Metric.ball (0 : Point d) 2
  have hsupp : tsupport ψ ⊆ e '' tsupport φ := by
    rw [show ψ = φ ∘ e.symm by rfl, tsupport_comp_eq_preimage]
    exact fun x hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩
  have hψ : EnergyTest bc D ψ := by
    have hψ' : EnergyTest bc (e '' H) ψ := transported_test hΨ hφ
    refine ⟨hψ'.1, hψ'.2.1, fun hbc x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsupp hx
    exact (hside z (hφB hz)).2 (hφ.2.2 hbc hz)
  have hψB : tsupport ψ ⊆ Metric.ball b r :=
    (hsupp.trans (image_mono hφB)).trans hB
  have hST : e '' S ⊆ T := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨(hside z hz.2).2 hz.1, hB ⟨z, hz.2, rfl⟩⟩
  have hout (x : Point d) (hx : x ∈ T \ e '' S) : x ∉ tsupport ψ := by
    intro hxs
    obtain ⟨z, hz, rfl⟩ := hsupp hxs
    exact hx.2 ⟨z, ⟨(hside z (hφB hz)).1 hx.1.1, hφB hz⟩, rfl⟩
  have hgrad0 (x : Point d) (hx : x ∈ T \ e '' S) : gradVec ψ x = 0 := by
    ext ⟨i, α⟩
    simp [gradVec, derivCoord, vec, fderiv_of_notMem_tsupport ℝ (hout x hx)]
  obtain ⟨hL, hf, hG, hEQ⟩ := h.2.2 ψ hψ hψB
  have hT : MeasurableSet T := hD.inter Metric.isOpen_ball.measurableSet
  have hL' := patchIntegral_pull hc hT hST hmap hL
    (fun x hx => by simp [gradientPair, hgrad0 x hx])
    (fun z => (patchPullCoeff_pair hΦ hΨ hφ.1 a A W G z).1)
  have hf' := patchIntegral_pull (a := a ^ 2) hc hT hST hmap hf
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hout x hx), inner_zero_right])
    (F := fun z => inner ℝ (a ^ 2 • f (e z)) (φ z))
    (fun z => by simp [ψ, real_inner_smul_left])
  have hG' := patchIntegral_pull hc hT hST hmap hG
    (fun x hx => by simp [hgrad0 x hx])
    (fun z => (patchPullCoeff_pair hΦ hΨ hφ.1 a A W G z).2)
  refine ⟨hL'.1, hf'.1, hG'.1, ?_⟩
  unfold volumeLoad at hEQ ⊢
  rw [hL'.2, hf'.2, hG'.2, hEQ, mul_add]

/-- Transport the weak equation and its full-ball Dirichlet extension through a
constant-Jacobian chart with divergence-free derivative columns. -/
public theorem patchWeakEquation_pull {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {c a C : ℝ} (hc : 0 < c) {D H : Set (Point d)}
    (hD : MeasurableSet D) (hH : MeasurableSet H) {b : Point d} {r : ℝ}
    (hB : e '' Metric.ball 0 2 ⊆ Metric.ball b r)
    (hside : ∀ z ∈ Metric.ball 0 2, e z ∈ D ↔ z ∈ H)
    (hC : ∀ z ∈ Metric.ball 0 2, ‖fderiv ℝ e z‖ ≤ C)
    (hmap : ∀ S : Set (Point d), MeasurableSet S → Measure.map e (volume.restrict S) =
      ENNReal.ofReal c • volume.restrict (e '' S))
    (hdiv : ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0)
    {bc : BoundaryCondition} {A : Coeff d m} {f u : Field d m} {G W : FluxField d m}
    (h : PatchWeakEquation bc D b r A f G u W) :
    PatchWeakEquation bc H 0 2 (patchPullCoeff a e e.symm A) (fun z => a ^ 2 • f (e z))
      (patchPullFlux a e e.symm G) (u ∘ e) (patchPullGradient e W) := by
  have hball : MeasurableSet (Metric.ball (0 : Point d) 2) := Metric.isOpen_ball.measurableSet
  have hS := hH.inter hball
  refine ⟨?_, ?_, fun φ hφ hφB =>
    weakEquation_pull_identity hΦ hΨ hc hD hB hside (hmap _ hS) h hφ hφB⟩
  · apply weakGradient_pull hS hΦ hΨ (fun z hz => hC z hz.2) hc (hmap _ hS) hdiv
    apply weakGradient_restrict (hD.inter Metric.isOpen_ball.measurableSet) _ h.1
    rintro x ⟨z, hz, rfl⟩
    exact ⟨(hside z hz.2).2 hz.1, hB ⟨z, hz.2, rfl⟩⟩
  · intro hbc
    have hext := weakGradient_pull hball hΦ hΨ hC hc (hmap _ hball) hdiv
      (weakGradient_restrict Metric.isOpen_ball.measurableSet hB (h.2.1 hbc))
    refine weakGradient_congr hball (fun z hz => ?_) (fun z hz => ?_) hext
    · by_cases hzH : z ∈ H <;>
        simp [Function.comp_apply, hzH, show (e z ∈ D) ↔ z ∈ H from hside z hz]
    · by_cases hzH : z ∈ H
      · have hzD := (hside z hz).2 hzH
        ext ⟨i, α⟩
        simp [patchPullGradient, hzD, hzH]
      · have hzD := (hside z hz).not.mpr hzH
        ext ⟨i, α⟩
        simp [patchPullGradient, hzD, hzH, vec]

end BoundaryLayers
