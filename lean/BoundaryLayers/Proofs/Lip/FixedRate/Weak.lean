/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Proofs.Lip.FixedRate.WeakLimits
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Lip.Cutoff.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
/-! Fixed-cutoff approximation for the bulk and boundary estimates of
SLN L2872–2888 and L3547–3557. The boundary derivative is kept in the
surface integration identity for the tangential gradient in SZ17 L1140–1154. -/
open MeasureTheory Set Filter Finset
open scoped BigOperators ContDiff ENNReal Topology
noncomputable section
namespace BoundaryLayers
open FixedRate
public theorem LipFixedL2Rate.of_inputs (hJet : RateCoefficientFinite.Stmt)
    (hSolve : SmoothEnergySolution.Stmt) (hHess : GlobalSmoothH2.Stmt) : LipFixedL2Rate.Stmt := by
  intro d m Ω ell ell₀ A H χ Φ hd hA hH hAs hχ hΦ
  obtain ⟨C, hC, h⟩ := smooth_estimates hJet LipCoefficientRescale.proof LipCutoffRate.proof LocalizedVolumeLoad.proof hSolve
    SmoothLocalEnergy.proof ConvexMeanPoincare.proof CapZeroPoincare.proof DomainTrace.proof hHess
    Ω ell ell₀ A H χ Φ hd hA hH hAs hχ hΦ
  obtain ⟨J, hJ, hj⟩ := deriv_bound d m
  obtain ⟨T, hT, ht⟩ := trace_norm DomainTrace.proof Ω hd
  obtain ⟨P, hP, hp⟩ := surface_limit (m := m) SurfaceGreen.proof Ω hd
  let K := T * (1 + J) * C
  let N := T * (1 + ‖pack d m‖) * C
  have hK : 0 < K := by dsimp [K]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  let B₀ := 8 * (2 * C + K + P * N)
  refine ⟨B₀, by dsimp [B₀]; positivity, fun ε hε hε₁ => ?_⟩
  obtain ⟨ζ, hζs, hζ0, hsmooth⟩ := h ε hε hε₁
  let μ := bulk Ω
  let σ := surface Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  have : IsFiniteMeasure σ := finite_surface Ω hd
  refine ⟨ζ, hζs, hζ0, ?_⟩
  intro bc F hF hmean
  obtain ⟨f, hf, hfs, hsumF, hfB⟩ := source_series Ω bc F hF hmean
  let b (j : ℕ) := 4 * normLp 2 μ F * (1 / 2 : ℝ) ^ j
  let M := 8 * normLp 2 μ F
  have hb : HasSum b M := by
    convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).mul_left (4 * normLp 2 μ F) using 1
    unfold M
    ring
  have hm : 0 ≤ M := mul_nonneg (by norm_num) lpNorm_nonneg
  have choose_smooth (j : ℕ) := hsmooth bc (f j) 0 (smooth_global (hfs j).1)
    (smooth_global contDiff_const) (hfs j).2
  have hzero : normLp 2 (bulk Ω) (0 : FluxField d m) = 0 := lpNorm_zero _ _
  have hdZ : normLp 2 (bulk Ω) (fderiv ℝ (0 : FluxField d m)) = 0 := by
    simp [normLp, show (0 : FluxField d m) = fun _ => 0 from rfl]
  dsimp only at choose_smooth
  simp only [hzero, hdZ, add_zero] at choose_smooth
  choose u v hu hv hn hc he hsurf hub hvb hug hvg huh hvh using choose_smooth
  let R := C * Real.sqrt ε
  have hR : 0 ≤ R := mul_nonneg hC.le (Real.sqrt_nonneg ε)
  let z (j : ℕ) := lipCellTerm χ ε ζ (gradVec (v j))
  let e (j : ℕ) := gradVec (u j - v j - z j)
  have hz (j : ℕ) := smooth_cell (ε := ε) hχ hζs (smooth_grad (hv j).1)
  have hUL (j : ℕ) : MemLp (u j) 2 μ := by simpa only [exponent_two] using (hub j).1
  have hVL (j : ℕ) : MemLp (v j) 2 μ := by simpa only [exponent_two] using (hvb j).1
  have hU (j : ℕ) : MemLp (gradVec (u j)) 2 μ := by simpa only [exponent_two] using (hug j).1
  have hV (j : ℕ) : MemLp (gradVec (v j)) 2 μ := by simpa only [exponent_two] using (hvg j).1
  have hE (j : ℕ) : MemLp (e j) 2 μ := by simpa only [e, z, exponent_two] using (he j).1
  obtain ⟨U, hUs, _⟩ := series_limit hUL (hb.mul_left C)
    (fun j => (hub j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le))
  obtain ⟨V, hVs, _⟩ := series_limit hVL (hb.mul_left C)
    (fun j => (hvb j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le))
  obtain ⟨W, hWs, _⟩ := series_limit hU (hb.mul_left C)
    (fun j => (hug j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le))
  obtain ⟨Y, hYs, _⟩ := series_limit hV (hb.mul_left C)
    (fun j => (hvg j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le))
  obtain ⟨E, hEs, hEn⟩ := series_limit hE (hb.mul_left R)
    (fun j => (he j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hR))
  have value_deriv (w : ℕ → Field d m) (hw : ∀ j, SmoothNear (closure Ω.interior) (w j))
      (hw₀ : ∀ j, normLp 2 μ (w j) ≤ C * normLp 2 μ (f j))
      (hw₁ : ∀ j, normLp 2 μ (gradVec (w j)) ≤ C * normLp 2 μ (f j)) :
      (∀ j, MemLp (w j) 2 σ) ∧
      (∀ j, normLp 2 σ (w j) ≤ K * b j) ∧
      ∀ j, normLp 2 μ (fderiv ℝ (w j)) ≤ (J * C) * b j := by
    have hder (j : ℕ) : normLp 2 μ (fderiv ℝ (w j)) ≤ (J * C) * b j := by
      have h := norm_le hJ.le (bulk_mem Ω (smooth_deriv (hw j))).aestronglyMeasurable
        (smooth_mem Ω (smooth_grad (hw j))) (Eventually.of_forall fun x => hj (fderiv ℝ (w j) x))
      refine h.trans (mul_le_mul_of_nonneg_left ((hw₁ j).trans
        (mul_le_mul_of_nonneg_left (hfB j) hC.le)) hJ.le |>.trans_eq ?_)
      ring
    refine ⟨fun j => (ht (w j) (hw j)).1, fun j => ?_, hder⟩
    refine (ht (w j) (hw j)).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add ((hw₀ j).trans
        (mul_le_mul_of_nonneg_left (hfB j) hC.le)) (hder j)) hT.le).trans_eq ?_)
    unfold K
    ring
  obtain ⟨huT, huTb, huDb⟩ := value_deriv u (fun j => (hu j).1) (fun j => (hub j).2) (fun j => (hug j).2)
  obtain ⟨hvT, hvTb, hvDb⟩ := value_deriv v (fun j => (hv j).1) (fun j => (hvb j).2) (fun j => (hvg j).2)
  obtain ⟨t, hts, _⟩ := series_limit huT (hb.mul_left K) huTb
  obtain ⟨s, hss, hsn⟩ := series_limit hvT (hb.mul_left K) hvTb
  have hdu j := bulk_mem Ω (smooth_deriv (hu j).1)
  have hdv j := bulk_mem Ω (smooth_deriv (hv j).1)
  obtain ⟨Du, hDus, _⟩ := series_limit hdu (hb.mul_left (J * C)) huDb
  obtain ⟨Dv, hDvs, _⟩ := series_limit hdv (hb.mul_left (J * C)) hvDb
  have hgt (j : ℕ) := ht (gradVec (v j)) (smooth_grad (hv j).1)
  have hgtB (j : ℕ) : normLp 2 σ (gradVec (v j)) ≤ N * b j := by
    have hh : MemLp (hessian (v j)) 2 μ := by simpa only [exponent_two] using (hvh j).1
    have hgd := grad_deriv_norm Ω (hv j).1 hh
    have hh' := (hvh j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le)
    refine (hgt j).2.trans ((mul_le_mul_of_nonneg_left
      (add_le_add ((hvg j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hC.le))
        (hgd.trans (mul_le_mul_of_nonneg_left hh' (norm_nonneg (pack d m))))) hT.le).trans_eq ?_)
    unfold N
    ring
  obtain ⟨G, hGs, hGn⟩ := series_limit (fun j => (hgt j).1) (hb.mul_left N) hgtB
  have hsurfH := hp (fun j => (hv j).1) hvT (fun j => (hgt j).1) hss hGs
  have hval := (difference_series hUL hVL hUs hVs).norm_le_of_bounded (hb.mul_left R)
    (fun j => (norm_toLp ((hUL j).sub (hVL j))).trans_le
      ((hc j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hR)))
  have htr := (difference_series huT hvT hts hss).norm_le_of_bounded (hb.mul_left R)
    (fun j => (norm_toLp ((huT j).sub (hvT j))).trans_le
      ((hsurf j).2.trans (mul_le_mul_of_nonneg_left (hfB j) hR)))
  obtain ⟨Q, hQc, hQ⟩ := cell_map hχ ε hζs
  have hae : ∀ᵐ x ∂μ, x ∈ Ω.interior := ae_restrict_mem (referenceOpen Ω).measurableSet
  obtain ⟨L, hL⟩ := multiplication_on_lp Ω.bounded.isCompact_closure
    (hae.mono (fun _ hx => subset_closure hx)) Q hQc
  have hZAe : (L Y : Field d m) =ᵐ[μ] lipCellTerm χ ε ζ Y :=
    (hL Y).mono fun x hx => hx.trans (hQ Y x)
  have hZval : MemLp (lipCellTerm χ ε ζ Y) 2 μ :=
    (memLp_congr_ae hZAe).mp (Lp.memLp (L Y))
  have hZE : L Y = hZval.toLp (lipCellTerm χ ε ζ Y) :=
    Lp.ext (hZAe.trans hZval.coeFn_toLp.symm)
  have hcell j : (smooth_mem Ω (hz j)).toLp (z j) = L ((hV j).toLp (gradVec (v j))) := by
    apply Lp.ext
    filter_upwards [(smooth_mem Ω (hz j)).coeFn_toLp, hL ((hV j).toLp (gradVec (v j))),
      (hV j).coeFn_toLp] with x hx hy hz'
    exact hx.trans ((hQ (gradVec (v j)) x).symm.trans (by rw [hy, hz']))
  have hzsum := hYs.mapL L
  rw [hZE] at hzsum
  have hzsum' := hzsum.congr_fun hcell
  let Z := W - Y - E
  have hzgrad j : (smooth_mem Ω (smooth_grad (hz j))).toLp (gradVec (z j)) =
      (hU j).toLp (gradVec (u j)) - (hV j).toLp (gradVec (v j)) - (hE j).toLp (e j) := by
    rw [← MemLp.toLp_sub (hU j) (hV j), ← MemLp.toLp_sub ((hU j).sub (hV j)) (hE j)]
    apply toLp_eq_ae
    filter_upwards [hae] with x hx
    have hx' := subset_closure hx
    change gradVec (z j) x = gradVec (u j) x - gradVec (v j) x - e j x
    have hs := gradient_sub (point_diff (smooth_sub (hu j).1 (hv j).1) hx') (point_diff (hz j) hx')
    have hs' := gradient_sub (point_diff (hu j).1 hx') (point_diff (hv j).1 hx')
    change e j x = gradVec (u j - v j) x - gradVec (z j) x at hs
    rw [hs, hs', sub_sub_cancel]
  have hzs := (hWs.sub hYs).sub hEs
  simp_rw [← hzgrad] at hzs
  have hzweak := sum_weak Ω (fun j => smooth_weak Ω hd (hz j)) hZval (Lp.memLp Z)
    hzsum' ((Lp.toLp_coeFn Z (Lp.memLp Z)).symm ▸ hzs)
  have hbound : R * M ≤ B₀ * Real.sqrt ε * normLp 2 μ F := by
    have h := mul_nonneg (Real.sqrt_nonneg ε) (show 0 ≤ normLp 2 μ F from lpNorm_nonneg)
    dsimp [R, M, B₀]
    nlinarith only [mul_nonneg (show 0 ≤ C + K + P * N by positivity) h]
  have hbound₂ : 2 * (R * M) ≤ B₀ * Real.sqrt ε * normLp 2 μ F := by
    have h := mul_nonneg (Real.sqrt_nonneg ε) (show 0 ≤ normLp 2 μ F from lpNorm_nonneg)
    dsimp [R, M, B₀]
    nlinarith only [mul_nonneg (show 0 ≤ K + P * N by positivity) h]
  have hsurface := (norm_difference t s).trans_le htr
  refine ⟨U, V, t, s, W, Y, Z,
    sum_local Ω (fun j => (hu j).2.1) hUL hU hUs hWs,
    sum_local Ω (fun j => (hv j).2.1) hVL hV hVs hYs,
    energy_limit Ω bc (oscillating A ε) (oscillating_smooth hAs ε _) hf hF hU hsumF hWs
      (fun j => (hu j).2.2.2),
    energy_limit Ω bc (fun _ => H) (fun _ _ _ _ => smooth_global contDiff_const)
      hf hF hV hsumF hYs (fun j => (hv j).2.2.2),
    fun hb => ⟨weak_mean hUL hUs (fun j => (hn j hb).1), weak_mean hVL hVs (fun j => (hn j hb).2)⟩,
    sum_trace Ω (fun j => (hu j).1) hUL huT hdu hUs hts hDus,
    sum_trace Ω (fun j => (hv j).1) hVL hvT hdv hVs hss hDvs, hzweak, ?_⟩
  refine ⟨⟨by simp only [exponent_two]; exact (Lp.memLp U).sub (Lp.memLp V),
    ((norm_difference U V).trans_le hval).trans hbound⟩, ?_,
    ⟨by simp only [exponent_two]; exact (Lp.memLp t).sub (Lp.memLp s), hsurface.trans hbound⟩,
    ?_, ?_⟩
  · have hmem := ((Lp.memLp W).sub (Lp.memLp Y)).sub (Lp.memLp Z)
    refine ⟨by simpa only [exponent_two] using hmem, ?_⟩
    rw [← norm_toLp hmem, MemLp.toLp_sub ((Lp.memLp W).sub (Lp.memLp Y)) (Lp.memLp Z),
      MemLp.toLp_sub (Lp.memLp W) (Lp.memLp Y), Lp.toLp_coeFn, Lp.toLp_coeFn,
      Lp.toLp_coeFn, show W - Y - Z = E from sub_sub_cancel _ _]
    exact hEn.trans hbound
  · obtain ⟨hm, hn⟩ := centered_bound Ω ((Lp.memLp t).sub (Lp.memLp s))
    exact ⟨hm, (hn.trans (mul_le_mul_of_nonneg_left hsurface (by norm_num))).trans hbound₂⟩
  · obtain ⟨hsM, G', hG', hG'M, hB⟩ := hsurfH
    refine ⟨hsM, G', hG', hG'M, hB.trans ?_⟩
    have he := add_le_add hsn (mul_le_mul_of_nonneg_left hGn hP.le)
    exact he.trans (by
      have h' := mul_nonneg hC.le hm
      dsimp [B₀, M] at h' ⊢
      nlinarith only [h'])
end BoundaryLayers
