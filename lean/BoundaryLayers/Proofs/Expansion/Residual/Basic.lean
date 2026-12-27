/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.Stages.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Composition
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
public import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic

/-! Bounds for functions of `x` which are obtained from two-scale functions, layer fields and cut-offs, with the
derivatives measured in units of `ε`. Expansion paper, Section 8. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology Nat

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## Smoothness near a set -/

public theorem smoothNear_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S T : Set E} {u : E → F} (hu : SmoothNear S u) (h : T ⊆ S) : SmoothNear T u := by
  obtain ⟨U, hU, hSU, h1⟩ := hu
  exact ⟨U, hU, h.trans hSU, h1⟩

public theorem smoothNear_singleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} {u : E → F} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) {x : E} (hx : x ∈ U) :
    SmoothNear {x} u :=
  ⟨U, hU, singleton_subset_iff.2 hx, hu⟩

/-! ## The domain and the collar -/

public theorem boundary_nonempty (Ω : SmoothDomain d) (hd : 2 ≤ d) : Ω.boundary.Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Point d) :=
    ⟨⟨basis ⟨0, by omega⟩, 0, fun h => by
      have := congrArg (‖·‖) h
      simp [basis] at this⟩⟩
  refine nonempty_frontier_iff.2 ⟨Ω.nonempty, fun h => ?_⟩
  exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)

public theorem mem_region_iff (hd : 2 ≤ d) (x : Point d) : x ∈ col.region ↔ Ω.dist x < col.radius :=
  mem_thickening_iff_infDist_lt (boundary_nonempty Ω hd)

public theorem region_subset : col.region ⊆ thickening (2 * col.radius) Ω.boundary :=
  thickening_mono (by linarith [col.radius_pos]) _

public theorem isOpen_region : IsOpen col.region := isOpen_thickening

public theorem boundary_subset_region : Ω.boundary ⊆ col.region :=
  self_subset_thickening col.radius_pos _

public theorem dist_eq_depth {x : Point d} (hx : x ∈ col.region) (hc : x ∈ closure Ω.interior) :
    Ω.dist x = col.depth x :=
  col.dist_eq_depth (region_subset hx) hc

public theorem continuous_dist (Ω : SmoothDomain d) : Continuous Ω.dist := continuous_infDist_pt _

public theorem contDiffOn_depth : ContDiffOn ℝ ∞ col.depth col.region := col.smooth.2.mono region_subset

public theorem contDiffOn_foot : ContDiffOn ℝ ∞ col.foot col.region := col.smooth.1.mono region_subset

/-- The arguments of a layer at the point `x`. -/
@[expose] public def phi (col : Collar Ω) (ε : ℝ) (x : Point d) : Point d × Point d × ℝ :=
  (col.foot x, ε⁻¹ • x, col.depth x / ε)

public theorem contDiffOn_phi (ε : ℝ) : ContDiffOn ℝ ∞ (phi col ε) col.region :=
  contDiffOn_foot.prodMk ((contDiff_const_smul _).contDiffOn.prodMk (contDiffOn_depth.div_const ε))

public theorem phi_mem {ε : ℝ} (hε : 0 < ε) {x : Point d} (hx : x ∈ col.region) (h : 0 ≤ col.depth x) :
    phi col ε x ∈ layerSet col :=
  ⟨boundary_subset_region (col.foot_mem_boundary (region_subset hx)), div_nonneg h hε.le⟩

/-! ## Two-scale functions -/

public theorem eps_derivCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : Point d × Point d → F}
    {ε : ℝ} (hε : ε ≠ 0) {x : Point d} (hh : DifferentiableAt ℝ h (x, ε⁻¹ • x)) (i : Fin d) :
    ε • derivCoord i (fun x => h (x, ε⁻¹ • x)) x =
      fderiv ℝ h (x, ε⁻¹ • x) (0, basis i) + ε • fderiv ℝ h (x, ε⁻¹ • x) (basis i, 0) := by
  have h1 : HasFDerivAt (fun x : Point d => (x, ε⁻¹ • x))
      ((ContinuousLinearMap.id ℝ (Point d)).prod (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).const_smul ε⁻¹)
  have h2 := (hh.hasFDerivAt.comp x h1).fderiv
  have h3 : ((basis i : Point d), ε⁻¹ • basis i) =
      (basis i, (0 : Point d)) + ε⁻¹ • ((0 : Point d), basis i) := by
    simp
  have h4 : derivCoord i (fun x => h (x, ε⁻¹ • x)) x =
      fderiv ℝ h (x, ε⁻¹ • x) (basis i, ε⁻¹ • basis i) := by
    have := congrArg (fun T => T (basis i)) h2
    exact this
  rw [h4, h3, map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul, add_comm]

/-- A two-scale function with slow length `s ≥ ε` gives a function of `x` with length `ε`. -/
public theorem comp_twoScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : Point d × Point d → F}
    {ε s B : ℝ} {r : ℕ} {x : Point d} (hε : 0 < ε) (hs : ε ≤ s)
    (hh : JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => B) h)
    (sh : SmoothNear ({x} ×ˢ univ) h) :
    JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => B) (fun x => h (x, ε⁻¹ • x)) := by
  have hs0 : 0 < s := hε.trans_le hs
  set T : Point d →L[ℝ] Point d × Point d :=
    ((ε / s) • ContinuousLinearMap.id ℝ (Point d)).prod (ContinuousLinearMap.id ℝ (Point d)) with hT
  have hT1 : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul]
    change max ‖(ε / s) • v‖ ‖v‖ ≤ ‖v‖
    refine max_le ?_ le_rfl
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hs0).2 hs)
  set Λ : Point d →L[ℝ] Point d × Point d :=
    (ContinuousLinearMap.id ℝ (Point d)).prod (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)) with hΛ
  have hL : Λ.comp (ε • ContinuousLinearMap.id ℝ (Point d)) = (slowScale d (Point d) s).comp T := by
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · change ε • v = s • ((ε / s) • v)
      rw [smul_smul, mul_div_cancel₀ _ hs0.ne']
    · change ε⁻¹ • (ε • v) = v
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have h1 := (hh.comp_dir_of_norm_le_one T hT1).comp_linear sh Λ _ hL
  exact h1.mono_set fun z hz => ⟨hz, mem_univ _⟩

/-- A derivative in units of `ε`. -/
public theorem eps_deriv_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Point d → F} {ε B : ℝ}
    {r : ℕ} {S : Set (Point d)} (hu : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) (r + 1) S (fun _ => B) u)
    (su : SmoothNear S u) (i : Fin d) :
    JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r S (fun _ => B) (fun x => ε • derivCoord i u x) := by
  have h := hu.fderiv_apply su (basis i)
  have e : (fun z => fderiv ℝ u z ((ε • ContinuousLinearMap.id ℝ (Point d)) (basis i))) =
      fun x => ε • derivCoord i u x := by
    funext z
    simp [derivCoord]
  rw [e] at h
  refine h.mono fun _ _ => le_of_eq ?_
  simp [basis]

/-- Bounds of all `ε ∂_l u` bound the derivatives of `u` of positive order. -/
public theorem of_eps_deriv (d a : ℕ) : ∃ c ≥ (0 : ℝ), ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Point d → F) (ε B : ℝ) (x : Point d), ContDiffAt ℝ ∞ u x → 0 ≤ ε → 0 ≤ B →
    (∀ l, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => B) fun x => ε • derivCoord l u x) →
    SmoothNear {x} u → ∀ i, 1 ≤ i → i ≤ a + 1 → ε ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ c * B := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  refine ⟨JetBound.basisConstant b, zero_le_one.trans (JetBound.one_le_basisConstant b), ?_⟩
  intro F _ _ u ε B x hu hε hB h su i hi hia
  have sv : SmoothNear {x} fun z => u z - u x := by
    obtain ⟨U, hU, hSU, h1⟩ := su
    exact ⟨U, hU, hSU, h1.sub contDiffOn_const⟩
  have h0 : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) 0 {x} (fun _ => B) fun z => u z - u x := by
    refine JetBound.zero_order_iff.2 fun z hz => ?_
    rw [mem_singleton_iff.1 hz, sub_self, norm_zero]
    exact hB
  have h1 : ∀ l, JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => B)
      fun z => fderiv ℝ (fun z => u z - u x) z ((ε • ContinuousLinearMap.id ℝ (Point d)) (b l)) := by
    intro l
    have e : (fun z => fderiv ℝ (fun z => u z - u x) z ((ε • ContinuousLinearMap.id ℝ (Point d)) (b l))) =
        fun x => ε • derivCoord l u x := by
      funext z
      rw [fderiv_sub_const]
      simp [derivCoord, hb, BoundaryLayers.basis]
    rw [e]
    exact h l
  have h2 := JetBound.succ_of_fderiv b h0 h1 sv
  have h3 := (JetBound.smul_id_iff.1 h2) i hia x rfl
  rw [abs_of_nonneg hε] at h3
  have e : iteratedFDeriv ℝ i (fun z => u z - u x) x = iteratedFDeriv ℝ i u x := by
    have e1 : (fun z => u z - u x) = u - fun _ => u x := rfl
    rw [e1, iteratedFDeriv_sub_apply (hu.of_le (by exact_mod_cast le_top)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  rwa [e] at h3

/-! ## Compositions with the collar coordinates -/

private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : E) {i : ℕ} (hi : 1 ≤ i) {ε : ℝ} (hT : ε * ‖T‖ ≤ 1) : ε ^ i * ‖iteratedFDeriv ℝ i T x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have e : fderiv ℝ T = fun _ => T := funext fun _ => T.fderiv
  rw [← norm_iteratedFDeriv_fderiv, e]
  cases n with
  | zero => simpa using hT
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- A layer field, composed with the coordinates of `x`. -/
public theorem layer_comp (col : Collar Ω) (r : ℕ) : ∃ K ≥ (0 : ℝ),
    ∀ (G : LayerField d m) (B : ℝ → ℝ) (lam ε : ℝ), 0 < ε → ε ≤ 1 → ε ≤ lam →
    LayerBound col lam r B G → SmoothNear (layerSet col) G → ∀ x ∈ col.region, 0 ≤ col.depth x →
    JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => K * B (col.depth x / ε))
      (fun x => G (phi col ε x)) := by
  choose Cf hCf using fun i => col.exists_bound_foot i
  choose Cd hCd using fun i => col.exists_bound_depth i
  set D : ℝ := 1 + ∑ i ∈ Finset.range (r + 1), (|Cf i| + |Cd i|) with hD
  have hsum : 0 ≤ ∑ i ∈ Finset.range (r + 1), (|Cf i| + |Cd i|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hD1 : 1 ≤ D := by linarith
  have hCD : ∀ i ≤ r, |Cf i| ≤ D ∧ |Cd i| ≤ D := by
    intro i hi
    have h := Finset.single_le_sum (f := fun i => |Cf i| + |Cd i|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    constructor <;> linarith [abs_nonneg (Cf i), abs_nonneg (Cd i)]
  refine ⟨r ! * D ^ r, by positivity, ?_⟩
  intro G B lam ε hε hε1 hlam hG sG x hx hdx
  have hlam0 : 0 < lam := hε.trans_le hlam
  have sψ : SmoothNear {x} (phi col ε) := smoothNear_singleton isOpen_region (contDiffOn_phi ε) hx
  have hmaps : MapsTo (phi col ε) {x} (layerSet col) := by
    intro z hz
    rw [mem_singleton_iff.1 hz]
    exact phi_mem hε hx hdx
  refine (hG.comp_smooth (L' := ε • ContinuousLinearMap.id ℝ (Point d)) sG sψ hmaps hD1 ?_).mono
    fun z hz => le_of_eq (by rw [mem_singleton_iff.1 hz]; rfl)
  intro i hi hir z hz
  rw [mem_singleton_iff.1 hz]
  set X := (iteratedFDeriv ℝ i (phi col ε) x).compContinuousLinearMap
    fun _ => ε • ContinuousLinearMap.id ℝ (Point d) with hX
  refine ⟨(slowScale d (Point d × ℝ) lam⁻¹).compContinuousMultilinearMap X, ?_, ?_⟩
  · refine ContinuousMultilinearMap.ext fun v => ?_
    change X v = slowScale d (Point d × ℝ) lam (slowScale d (Point d × ℝ) lam⁻¹ (X v))
    refine Prod.ext ?_ rfl
    change (X v).1 = lam • (lam⁻¹ • (X v).1)
    rw [smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
  have hψi : ContDiffAt ℝ i (phi col ε) x :=
    ((contDiffOn_phi ε).contDiffAt (isOpen_region.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hXv : ∀ v, X v = iteratedFDeriv ℝ i (phi col ε) x fun k => ε • v k := fun v => rfl
  have hproj : ∀ {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] (T : Point d × Point d × ℝ →L[ℝ] G')
      (v : Fin i → Point d), ‖T (X v)‖ ≤ (ε ^ i * ‖iteratedFDeriv ℝ i (fun y => T (phi col ε y)) x‖) *
        ∏ k, ‖v k‖ := by
    intro G' _ _ T v
    have e : iteratedFDeriv ℝ i (fun y => T (phi col ε y)) x =
        T.compContinuousMultilinearMap (iteratedFDeriv ℝ i (phi col ε) x) :=
      T.iteratedFDeriv_comp_left hψi le_rfl
    have e2 : T (X v) = iteratedFDeriv ℝ i (fun y => T (phi col ε y)) x fun k => ε • v k := by
      rw [e, hXv]
      rfl
    rw [e2]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    simp only [norm_smul, Real.norm_of_nonneg hε.le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hDi : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have hpow : ε ^ i = ε * ε ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have hfoot : ε ^ i * ‖iteratedFDeriv ℝ i col.foot x‖ ≤ ε * D := by
    rw [hpow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε.le hε1)).trans ?_
    exact (hCf i x hx).trans ((le_abs_self _).trans (hCD i hir).1)
  have hdepth : ε ^ i * ‖iteratedFDeriv ℝ i (fun y => col.depth y / ε) x‖ ≤ D := by
    have e : (fun y => col.depth y / ε) = fun y => ε⁻¹ • col.depth y := by
      funext y
      rw [smul_eq_mul, inv_mul_eq_div]
    have hdi : ContDiffAt ℝ i col.depth x :=
      (contDiffOn_depth.contDiffAt (isOpen_region.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_const_smul_apply' hdi, norm_smul, Real.norm_of_nonneg (by positivity), hpow]
    have : ε * ε ^ (i - 1) * (ε⁻¹ * ‖iteratedFDeriv ℝ i col.depth x‖) =
        ε ^ (i - 1) * ‖iteratedFDeriv ℝ i col.depth x‖ := by
      field_simp
    rw [this]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε.le hε1)).trans ?_
    exact (hCd i x hx).trans ((le_abs_self _).trans (hCD i hir).2)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hP : 0 ≤ ∏ k, ‖v k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  change max ‖lam⁻¹ • (X v).1‖ ‖(X v).2‖ ≤ D ^ i * ∏ k, ‖v k‖
  rw [Prod.norm_def (X v).2]
  refine max_le ?_ (max_le ?_ ?_)
  · have h1 := hproj (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)) v
    change ‖(X v).1‖ ≤ (ε ^ i * ‖iteratedFDeriv ℝ i col.foot x‖) * ∏ k, ‖v k‖ at h1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam0.le)]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hfoot hP))
      (inv_nonneg.2 hlam0.le)).trans ?_
    have : lam⁻¹ * (ε * D * ∏ k, ‖v k‖) = (ε / lam) * (D * ∏ k, ‖v k‖) := by ring
    rw [this]
    refine (mul_le_of_le_one_left (by positivity) ((div_le_one hlam0).2 hlam)).trans ?_
    exact mul_le_mul_of_nonneg_right hDi hP
  · have h1 := hproj ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))) v
    change ‖(X v).2.1‖ ≤
      (ε ^ i * ‖iteratedFDeriv ℝ i (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)) x‖) * ∏ k, ‖v k‖ at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hP)
    refine (norm_iteratedFDeriv_clm_le _ x hi ?_).trans (one_le_pow₀ hD1)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    exact ContinuousLinearMap.norm_id_le
  · have h1 := hproj ((ContinuousLinearMap.snd ℝ (Point d) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))) v
    change ‖(X v).2.2‖ ≤ (ε ^ i * ‖iteratedFDeriv ℝ i (fun y => col.depth y / ε) x‖) * ∏ k, ‖v k‖ at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hdepth.trans hDi) hP)

/-- A cut-off of the depth, measured with a length `w ≥ ε`. -/
public theorem cutoff_comp (col : Collar Ω) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (R : ℝ) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ε w : ℝ), 0 < ε → ε ≤ 1 → ε ≤ w → ∀ x ∈ col.region, |col.depth x / w| ≤ R →
    JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) r {x} (fun _ => C) (fun x => ξ (col.depth x / w)) := by
  choose Cd hCd using fun i => col.exists_bound_depth i
  set D : ℝ := 1 + ∑ i ∈ Finset.range (r + 1), |Cd i| with hD
  have hsum : 0 ≤ ∑ i ∈ Finset.range (r + 1), |Cd i| := Finset.sum_nonneg fun _ _ => by positivity
  have hD1 : 1 ≤ D := by linarith
  have hCD : ∀ i ≤ r, |Cd i| ≤ D := by
    intro i hi
    have h := Finset.single_le_sum (f := fun i => |Cd i|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  have hb : ∀ i, ∃ C : ℝ, ∀ t ∈ Icc (-R) R, ‖iteratedFDeriv ℝ i ξ t‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hξ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose Cξ hCξ using hb
  set Bξ : ℝ := ∑ i ∈ Finset.range (r + 1), |Cξ i| with hBξ
  have hB0 : 0 ≤ Bξ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨r ! * D ^ r * Bξ, by positivity, ?_⟩
  intro ε w hε hε1 hw x hx hR
  have hw0 : 0 < w := hε.trans_le hw
  have hu : JetBound (ContinuousLinearMap.id ℝ ℝ) r (Icc (-R) R) (fun _ => Bξ) ξ := by
    refine JetBound.id_iff.2 fun i hi t ht => (hCξ i t ht).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun i => |Cξ i|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have sψ : SmoothNear {x} fun x => col.depth x / w :=
    smoothNear_singleton isOpen_region (contDiffOn_depth.div_const w) hx
  have hmaps : MapsTo (fun x => col.depth x / w) {x} (Icc (-R) R) := by
    intro z hz
    rw [mem_singleton_iff.1 hz]
    exact abs_le.1 hR
  refine hu.comp_smooth (L' := ε • ContinuousLinearMap.id ℝ (Point d))
    (Stages.smoothNear_of_contDiff hξ) sψ hmaps hD1 ?_
  intro i hi hir z hz
  rw [mem_singleton_iff.1 hz]
  refine ⟨(iteratedFDeriv ℝ i (fun x => col.depth x / w) x).compContinuousLinearMap
    fun _ => ε • ContinuousLinearMap.id ℝ (Point d), ContinuousMultilinearMap.ext fun _ => rfl, ?_⟩
  have e : (fun y => col.depth y / w) = fun y => w⁻¹ • col.depth y := by
    funext y
    rw [smul_eq_mul, inv_mul_eq_div]
  have hdi : ContDiffAt ℝ i col.depth x :=
    (contDiffOn_depth.contDiffAt (isOpen_region.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [norm_compContinuousLinearMap_smul_id, abs_of_pos hε, e, iteratedFDeriv_const_smul_apply' hdi, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hw0.le)]
  have hpow : ε ^ i = ε * ε ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have : ε ^ i * (w⁻¹ * ‖iteratedFDeriv ℝ i col.depth x‖) =
      (ε / w) * (ε ^ (i - 1) * ‖iteratedFDeriv ℝ i col.depth x‖) := by
    rw [hpow]
    ring
  rw [this]
  refine (mul_le_of_le_one_left (by positivity) ((div_le_one hw0).2 hw)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε.le hε1)).trans ?_
  exact ((hCd i x hx).trans ((le_abs_self _).trans (hCD i hir))).trans (le_self_pow₀ hD1 (by omega))

/-! ## Coefficients -/

public theorem coeff_jet {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Coeff d m} (hA : SmoothCoefficients A) {k r : ℕ} {M₀ : ℝ} (hk : CoefficientBound k M₀ A)
    (hr : r ≤ k) (Λ : E →L[ℝ] Point d) (L : V →L[ℝ] E) (hL : ‖Λ.comp L‖ ≤ 1) (S : Set E)
    (i j : Fin d) (α β : Fin m) : JetBound L r S (fun _ => M₀) (fun z => A (Λ z) i j α β) := by
  have h0 : JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => M₀) (fun y => A y i j α β) :=
    JetBound.id_iff.2 fun n hn y _ => CenterGradient.coefficient_bound_all hA hk n (hn.trans hr) y i j α β
  have h1 := h0.comp_dir_of_norm_le_one (Λ.comp L) hL
  rw [ContinuousLinearMap.id_comp] at h1
  have h2 := h1.comp_linear (Stages.smoothNear_of_contDiff (hA.2 i j α β)) Λ L rfl
  exact h2.mono_set fun _ _ => mem_univ _

end BoundaryLayers.Residual
