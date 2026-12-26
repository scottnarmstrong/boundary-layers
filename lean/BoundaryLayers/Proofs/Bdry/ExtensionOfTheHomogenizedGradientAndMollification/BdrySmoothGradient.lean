/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Statements.Found.Trace
public import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.FixedDomain
import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.WeakTranslation
import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.KernelDerivative
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Rowwise extension and mollification for PROOF §5. The error estimate is
SLN L2146–2179. One derivative is transferred to the extension and one
derivative lands on the kernel, as in the scaling at SLN L2140–2143. -/

open MeasureTheory Set Function Filter ContinuousLinearMap
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

namespace BdrySmoothing

variable {d m : ℕ}

private theorem relax_bound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {a b : ℝ} (hf : LpBound 2 μ f a) (h : a ≤ b) :
    LpBound 2 μ f b :=
  ⟨hf.1, hf.2.trans h⟩

private theorem restrict_bound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ ν : Measure X} {f : X → F} {B : ℝ} (h : ν ≤ μ) (hf : LpBound 2 μ f B) :
    LpBound 2 ν f B := by
  refine ⟨hf.1.mono_measure h, ?_⟩
  exact (ENNReal.toReal_mono hf.1.eLpNorm_lt_top.ne (eLpNorm_mono_measure f h)).trans hf.2

private theorem replace_bound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {B : ℝ} (h : f =ᵐ[μ] g) (hf : LpBound 2 μ f B) :
    LpBound 2 μ g B := by
  refine ⟨hf.1.ae_eq h, ?_⟩
  unfold normLp
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h]
  exact hf.2

private theorem sum_bound {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {s : Finset ι} {f : ι → X → F} {B : ι → ℝ}
    (h : ∀ i ∈ s, LpBound 2 μ (f i) (B i)) :
    LpBound 2 μ (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  have hm (i : ι) (hi : i ∈ s) := (h i hi).1
  exact ⟨memLp_finsetSum' _ hm,
    (lpNorm_sum_le hm (by norm_num [exponent])).trans (Finset.sum_le_sum fun i hi => (h i hi).2)⟩

private theorem convolve_norm_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ContDiffBump (0 : Point d)) {f : Point d → F} (hf : MemLp f 2 volume) :
    LpBound 2 volume (convolve b f) (normLp 2 volume f) := by
  have h := convolve_bound b hf
  exact ⟨by simpa [exponent] using h.1,
    by simpa [normLp, exponent, toReal_eLpNorm] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne h.2⟩

private theorem mollified_row_bounds :
    ∃ C > 0, ∀ {a : ℝ} (ha : 0 < a) (E : Field d m) (W : FluxField d m),
      HasWeakGradientOn univ E W →
      let S := normLp 2 volume E + normLp 2 volume W
      let u := convolve (bump d a ha) E
      ContDiff ℝ ∞ u ∧ LpBound 2 volume (u - E) (a * (C * S)) ∧
        LpBound 2 volume u (C * S) ∧ LpBound 2 volume (fderiv ℝ u) (C * S) ∧
        LpBound 2 volume (iteratedFDeriv ℝ 2 u) (a⁻¹ * (C * S)) := by
  obtain ⟨K, hK, hker⟩ := fderiv_convolve_bound d
  let U := ‖gradUnpack (d := d) (m := m)‖
  have hU : 0 ≤ U := norm_nonneg (gradUnpack (d := d) (m := m))
  let C := (1 + U) * (1 + K)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; nlinarith only [hU, hK.le, mul_nonneg hU hK.le]
  have hCU : U ≤ C := by dsimp [C]; nlinarith only [hU, hK.le, mul_nonneg hU hK.le]
  have hCUK : U * K ≤ C := by dsimp [C]; nlinarith only [hU, hK.le]
  refine ⟨C, hC, ?_⟩
  intro a ha E W h
  let S := normLp 2 volume E + normLp 2 volume W
  let b := bump d a ha
  let u := convolve b E
  have hE : MemLp E 2 volume := by simpa only [Measure.restrict_univ] using h.1
  have hW : MemLp W 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
  have hu : ContDiff ℝ ∞ u := convolve_smooth b hE
  have hWs : ContDiff ℝ ∞ (convolve b W) := convolve_smooth b hW
  have hEn : 0 ≤ normLp 2 volume E := lpNorm_nonneg
  have hWn : 0 ≤ normLp 2 volume W := lpNorm_nonneg
  have hES : normLp 2 volume E ≤ S := le_add_of_nonneg_right hWn
  have hWS : normLp 2 volume W ≤ S := le_add_of_nonneg_left hEn
  have hdu : fderiv ℝ u = gradUnpack ∘ convolve b W := by
    rw [← convolve_weak_gradient h b]
    exact funext fun x => (unpack_gradient u x).symm
  have hDu := lpBound_comp (gradUnpack (d := d) (m := m)) (convolve_norm_bound b hW)
  rw [← hdu] at hDu
  have hDWs := hker ha hW
  have hsecond (x : Point d) :
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ U * ‖fderiv ℝ (convolve b W) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1) (f := u), norm_iteratedFDeriv_one, hdu,
      fderiv_comp x gradUnpack.differentiableAt (hWs.differentiable (by simp) x),
      gradUnpack.fderiv]
    exact opNorm_comp_le _ _
  have hsecond_norm := lpBound_of_norm_le
    (hu.continuous_iteratedFDeriv (by simp : (2 : ℕ) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable
    (by simpa [exponent] using hDWs.1) hU (ae_of_all _ hsecond)
  change ContDiff ℝ ∞ u ∧ LpBound 2 volume (u - E) (a * (C * S)) ∧
    LpBound 2 volume u (C * S) ∧ LpBound 2 volume (fderiv ℝ u) (C * S) ∧
    LpBound 2 volume (iteratedFDeriv ℝ 2 u) (a⁻¹ * (C * S))
  refine ⟨hu, relax_bound (convolve_weak_error ha h) ?_,
    relax_bound (convolve_norm_bound b hE) ?_, relax_bound hDu ?_, relax_bound hsecond_norm ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hCU hWS hWn hC.le) ha.le
  · exact hES.trans (le_mul_of_one_le_left (add_nonneg hEn hWn) hC₁)
  · exact mul_le_mul hCU hWS hWn hC.le
  · calc
      _ ≤ U * (a⁻¹ * K * normLp 2 volume W) := mul_le_mul_of_nonneg_left hDWs.2 hU
      _ = a⁻¹ * ((U * K) * normLp 2 volume W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hCUK hWS hWn hC.le) (inv_nonneg.mpr ha.le)

private def putRow (i : Fin d) : Value m →L[ℝ] Vec (Fin d × Fin m) := by
  classical
  exact (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun (j, α) => if j = i then EuclideanSpace.proj α else 0)

private theorem putRow_apply (i j : Fin d) (v : Value m) (α : Fin m) :
    putRow i v (j, α) = if j = i then v α else 0 := by
  classical
  by_cases h : j = i <;> simp [putRow, h]

private theorem sum_putRow (v : Fin d → Value m) (j : Fin d) (α : Fin m) :
    (∑ i, putRow i (v i)) (j, α) = v j α := by
  classical
  change EuclideanSpace.proj (𝕜 := ℝ) (j, α) (∑ i, putRow i (v i)) = _
  rw [map_sum]
  change (∑ i, putRow i (v i) (j, α)) = _
  simp only [putRow_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem row_reassemble (G : FluxField d m) (x : Point d) :
    ∑ i, putRow i (fluxRow G i x) = G x := by
  ext ⟨j, α⟩
  exact sum_putRow (fun i => fluxRow G i x) j α

private theorem assemble_rows {v : Fin d → Field d m} (hs : ∀ i, ContDiff ℝ ∞ (v i))
    {μ : Measure (Point d)} {B : ℝ} {n : ℕ}
    (h : ∀ i, LpBound 2 μ (iteratedFDeriv ℝ n (v i)) B) :
    LpBound 2 μ (iteratedFDeriv ℝ n (fun x => ∑ i, putRow i (v i x)))
      ((∑ i : Fin d, ‖putRow (m := m) i‖) * B) := by
  let f (i : Fin d) : FluxField d m := (putRow i) ∘ v i
  have hfs (i : Fin d) : ContDiff ℝ n (f i) :=
    (putRow i).contDiff.comp ((hs i).of_le (by simp))
  change LpBound 2 μ (iteratedFDeriv ℝ n (fun x => ∑ i, f i x)) _
  rw [iteratedFDeriv_sum (u := Finset.univ) (fun i _ => hfs i), Finset.sum_mul]
  apply sum_bound
  intro i _
  have hn : MemLp (iteratedFDeriv ℝ n (v i)) 2 μ := by simpa [exponent] using (h i).1
  have hp (x : Point d) : ‖iteratedFDeriv ℝ n (f i) x‖ ≤
      ‖putRow (m := m) i‖ * ‖iteratedFDeriv ℝ n (v i) x‖ := by
    change ‖iteratedFDeriv ℝ n (putRow i ∘ v i) x‖ ≤ _
    have hvi : ContDiffAt ℝ n (v i) x := ((hs i).of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    rw [(putRow i).iteratedFDeriv_comp_left hvi le_rfl]
    exact (putRow i).norm_compContinuousMultilinearMap_le _
  exact relax_bound (lpBound_of_norm_le (hfs i).continuous_iteratedFDeriv'.aestronglyMeasurable
    hn (norm_nonneg _) (ae_of_all _ hp)) (mul_le_mul_of_nonneg_left (h i).2 (norm_nonneg _))

private theorem row_h1_norm {Ω : Domain d} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) {B : ℝ}
    (hg : LpBound 2 (bulk Ω) (gradVec u) B)
    (hh : LpBound 2 (bulk Ω) (hessian u) B) (i : Fin d) :
    normLp 2 (bulk Ω) (derivCoord i u) + normLp 2 (bulk Ω) (gradVec (derivCoord i u)) ≤
      (‖rowMap (m := m) i‖ + ‖gradPack (d := d) (m := m)‖ *
        ‖ContinuousLinearMap.apply ℝ (Value m) (basis i)‖) * B := by
  have hfirst := lpBound_comp (rowMap (m := m) i) hg
  let A := ContinuousLinearMap.apply ℝ (Value m) (basis i)
  have hn : 0 ≤ ‖gradPack (d := d) (m := m)‖ * ‖A‖ :=
    mul_nonneg (norm_nonneg (gradPack (d := d) (m := m))) (norm_nonneg A)
  have hsm : SmoothNear (closure Ω.interior) (gradVec (derivCoord i u)) := by
    obtain ⟨V, hVo, hV, hvs⟩ := smoothCoord hu i
    exact ⟨V, hVo, hV, gradPack.contDiff.comp_contDiffOn (hvs.fderiv_of_isOpen hVo (by simp))⟩
  have hpt : ∀ᵐ x ∂bulk Ω, ‖gradVec (derivCoord i u) x‖ ≤
      (‖gradPack (d := d) (m := m)‖ * ‖A‖) * ‖hessian u x‖ := by
    obtain ⟨V, hVo, hV, hvs⟩ := hu
    obtain ⟨ρ, hρ, hd, _⟩ := Ω.definingFunction
    have hopen : IsOpen Ω.interior := by rw [hd]; exact isOpen_lt hρ.continuous continuous_const
    change ∀ᵐ x ∂volume.restrict Ω.interior, _
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hsx := hvs.contDiffAt (hVo.mem_nhds (hV (subset_closure hx)))
    have hsx' : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hsx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    change ‖gradPack (fderiv ℝ (A ∘ fderiv ℝ u) x)‖ ≤ _
    rw [fderiv_comp x A.differentiableAt hsx', A.fderiv, hessian,
      ← norm_iteratedFDeriv_fderiv (n := 1) (f := u), norm_iteratedFDeriv_one]
    exact (gradPack.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
        (norm_nonneg (gradPack (d := d) (m := m)))).trans_eq
        (mul_assoc _ _ _).symm)
  have hlast := lpBound_of_norm_le (smooth_memLp hsm).aestronglyMeasurable
    (by simpa [exponent] using hh.1) hn hpt
  change normLp 2 (bulk Ω) (rowMap i ∘ gradVec u) +
    normLp 2 (bulk Ω) (gradVec (derivCoord i u)) ≤ _
  rw [add_mul]
  exact add_le_add hfirst.2 (hlast.2.trans
    (mul_le_mul_of_nonneg_left hh.2 hn))

private theorem first_to_iterated {v : Field d m} (hs : ContDiff ℝ ∞ v)
    {B : ℝ} (h : LpBound 2 volume (fderiv ℝ v) B) :
    LpBound 2 volume (iteratedFDeriv ℝ 1 v) B := by
  have hmem : MemLp (fderiv ℝ v) 2 volume := by simpa [exponent] using h.1
  have hb := lpBound_of_norm_le (hs.continuous_iteratedFDeriv
    (by simp : (1 : ℕ) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable hmem zero_le_one
    (ae_of_all _ fun x => by rw [norm_iteratedFDeriv_one, one_mul])
  rw [one_mul] at hb
  exact relax_bound hb h.2

private theorem iterated_to_first {v : FluxField d m} (hs : ContDiff ℝ ∞ v)
    {B : ℝ} (h : LpBound 2 volume (iteratedFDeriv ℝ 1 v) B) :
    LpBound 2 volume (fderiv ℝ v) B := by
  have hm : MemLp (iteratedFDeriv ℝ 1 v) 2 volume := by simpa [exponent] using h.1
  have hb := lpBound_of_norm_le (hs.continuous_fderiv (by simp)).aestronglyMeasurable hm
    zero_le_one (ae_of_all _ fun x => by rw [norm_iteratedFDeriv_one, one_mul])
  rw [one_mul] at hb
  exact relax_bound hb h.2

end BdrySmoothing

open BdrySmoothing

/-- Construct the smoothed comparison gradient from fixed-domain energy, H², and extension. -/
public theorem BdrySmoothGradient.of_inputs
    (h2 : GlobalSmoothH2.Stmt) (extend : SmoothH1Extend.Stmt) :
    BdrySmoothGradient.Stmt := by
  classical
  intro d m Ω H ell hd he
  obtain ⟨Ch, hCh, hh⟩ := fixed_domain_bounds h2 Ω H ell hd he
  obtain ⟨Ce, hCe, hExt⟩ := extend Ω hd
  obtain ⟨Cs, hCs, hSmooth⟩ := mollified_row_bounds (d := d) (m := m)
  let K (i : Fin d) := ‖rowMap (m := m) i‖ + ‖gradPack (d := d) (m := m)‖ *
    ‖ContinuousLinearMap.apply ℝ (Value m) (basis i)‖
  have hK (i : Fin d) : 0 ≤ K i := by dsimp [K]; positivity
  let K₁ := 1 + ∑ i, K i
  have hK₁ : 0 < K₁ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hK i)
  let P := ∑ i : Fin d, ‖putRow (m := m) i‖
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C := (1 + P) * (Cs * (Ce * (K₁ * Ch)))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a bc F u ha _ hF hu
  obtain ⟨hFm, hG, hH⟩ := hh bc F u hF hu
  let M := normLp 2 (bulk Ω) F
  have hM : 0 ≤ M := lpNorm_nonneg
  let V := K₁ * (Ch * M)
  let Ebound := Ce * V
  let R := Cs * Ebound
  have hR : 0 ≤ R := by dsimp [R, Ebound, V]; positivity
  have hExtRows (i : Fin d) : ∃ (E : Field d m) (W : FluxField d m),
      HasWeakGradientOn univ E W ∧ EqOn E (derivCoord i u) Ω.interior ∧
      normLp 2 volume E + normLp 2 volume W ≤ Ebound := by
    obtain ⟨_, _, E, W, hw, heq, _, hab⟩ := hExt (derivCoord i u) (smoothCoord hu.1 i)
    have hrow := row_h1_norm hu.1 hG hH i
    have hKle : K i ≤ K₁ := (Finset.single_le_sum (fun j _ => hK j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨E, W, hw, heq, hab.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (hrow.trans (mul_le_mul_of_nonneg_right hKle (by positivity))) hCe.le
  choose E W hWE hEq hNorm using hExtRows
  let b := bump d a ha
  let v : Fin d → Field d m := fun i => convolve b (E i)
  have hr (i : Fin d) : ContDiff ℝ ∞ (v i) ∧
      LpBound 2 volume (v i - E i) (a * R) ∧ LpBound 2 volume (v i) R ∧
      LpBound 2 volume (fderiv ℝ (v i)) R ∧
      LpBound 2 volume (iteratedFDeriv ℝ 2 (v i)) (a⁻¹ * R) := by
    obtain ⟨hs, herror, hval, hder, hsec⟩ := hSmooth ha (E i) (W i) (hWE i)
    have h := mul_le_mul_of_nonneg_left (hNorm i) hCs.le
    exact ⟨hs, relax_bound herror (mul_le_mul_of_nonneg_left h ha.le), relax_bound hval h,
      relax_bound hder h, relax_bound hsec (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le))⟩
  let f : FluxField d m := fun x => ∑ i, putRow i (v i x)
  have hsum : f = ∑ i, putRow i ∘ v i :=
    funext fun x => (Finset.sum_apply x Finset.univ (fun i => putRow i ∘ v i)).symm
  have hfs : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => ∑ i : Fin d, ((putRow i) ∘ v i) x)
    exact ContDiff.sum (fun i _ => (putRow i).contDiff.comp (hr i).1)
  refine ⟨hFm, f, ?_, ?_⟩
  · intro i
    have hEL : MemLp (E i) 2 volume := by simpa only [Measure.restrict_univ] using (hWE i).1
    have heq : bdryMollify a (E i) = v i := by
      funext x
      simp only [bdryMollify, mollifier_eq_bump ha]
      rfl
    refine ⟨E i, W i, hWE i, hEq i, ?_, ?_⟩
    · intro x
      rw [mollifier_eq_bump ha]
      exact convolve_integrable b hEL x
    · rw [heq]
      funext x
      ext α
      exact sum_putRow (fun j => v j x) i α
  have hsize : P * R ≤ C * M := by
    have hr' : C * M = (1 + P) * R := by dsimp [C, R, Ebound, V]; ring
    rw [hr']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hR
  have hvalue : LpBound 2 volume f (P * R) := by
    rw [hsum]
    change LpBound 2 volume _ ((∑ i : Fin d, ‖putRow (m := m) i‖) * R)
    rw [Finset.sum_mul]
    exact sum_bound fun i _ => lpBound_comp (putRow i) (hr i).2.2.1
  have herror : LpBound 2 (bulk Ω) (f - gradVec u) (P * (a * R)) := by
    let err := fun i => putRow i ∘ (v i - E i)
    have hErr (i : Fin d) := lpBound_comp (putRow i)
      (restrict_bound (show bulk Ω ≤ volume from Measure.restrict_le_self) (hr i).2.1)
    have hsumErr : LpBound 2 (bulk Ω) (∑ i, err i) (P * (a * R)) := by
      change LpBound 2 (bulk Ω) _ ((∑ i : Fin d, ‖putRow (m := m) i‖) * (a * R))
      rw [Finset.sum_mul]
      exact sum_bound fun i _ => hErr i
    apply replace_bound _ hsumErr
    obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
    have hopen : IsOpen Ω.interior := by rw [hD]; exact isOpen_lt hρ.continuous continuous_const
    change ∀ᵐ x ∂volume.restrict Ω.interior, _
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hxrow (i : Fin d) : E i x = fluxRow (gradVec u) i x := hEq i hx
    have hxsum : (∑ i, err i) x = (f - gradVec u) x := by
      simp only [Finset.sum_apply, err, comp_apply, Pi.sub_apply, map_sub, hxrow,
        Finset.sum_sub_distrib, row_reassemble]
      rfl
    exact hxsum
  have hone := iterated_to_first hfs (assemble_rows (fun i => (hr i).1)
    (fun i => first_to_iterated (hr i).1 (hr i).2.2.2.1))
  have htwo := assemble_rows (fun i => (hr i).1) (fun i => (hr i).2.2.2.2)
  refine ⟨hfs, relax_bound herror ?_, relax_bound hvalue hsize,
    relax_bound hone hsize, relax_bound htwo ?_⟩
  · calc
      P * (a * R) = a * (P * R) := by ring
      _ ≤ a * (C * M) := mul_le_mul_of_nonneg_left hsize ha.le
  · calc
      P * (a⁻¹ * R) = a⁻¹ * (P * R) := by ring
      _ ≤ a⁻¹ * (C * M) := mul_le_mul_of_nonneg_left hsize (inv_nonneg.mpr ha.le)

end BoundaryLayers
