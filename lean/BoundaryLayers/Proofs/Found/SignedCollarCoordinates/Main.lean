/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Collar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! Signed normal coordinates for PROOF §1.1 and the distance strips of
SLN L2214–2220, with outward normal as in AKMP L515–525. -/

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology ENNReal

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- Differentiate the inverse identity and take its normal component. -/
private theorem parametrization_derivative (Ω : Domain d)
    {V : Set (Point d)} (hV : IsOpen V)
    {t : Point d → ℝ} {p : Point d → Point d}
    (ht : ContDiffOn ℝ ∞ t V) (hp : ContDiffOn ℝ ∞ p V)
    (hfront : MapsTo p V (frontier Ω.interior))
    (hcoord : ∀ x ∈ V, collarPoint Ω.normal (p x) (t x) = x)
    {x : Point d} (hx : x ∈ V) :
    let N := Ω.normal ∘ p
    (∀ v, v = fderiv ℝ p x v -
        (fderiv ℝ t x v • N x + t x • fderiv ℝ N x v)) ∧
      fderiv ℝ t x = -innerSL ℝ (N x) := by
  intro N
  obtain ⟨f, hf, _, hboundary⟩ := Ω.definingFunction
  obtain ⟨U, hUo, hU, hNs⟩ := Ω.smoothNormal
  have hnh := hV.mem_nhds hx
  have htd := (ht.contDiffAt hnh).differentiableAt (by simp)
  have hpd := (hp.contDiffAt hnh).differentiableAt (by simp)
  have hNd : DifferentiableAt ℝ N x :=
    ((hNs.contDiffAt (hUo.mem_nhds (hU (hfront hx)))).differentiableAt
      (by simp)).comp x hpd
  have hunit : ‖N x‖ = 1 := (hboundary _ (hfront hx)).2.1
  have hlevel : (fun y => f (p y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    mem_of_superset hnh fun y hy => (hboundary _ (hfront hy)).1
  have hdf := ((hf.differentiable (by simp) (p x)).hasFDerivAt.comp x
    hpd.hasFDerivAt).congr_of_eventuallyEq hlevel.symm
  have hpperp (v : Point d) : inner ℝ (N x) (fderiv ℝ p x v) = 0 := by
    obtain ⟨c, hc, hcf⟩ := (hboundary _ (hfront hx)).2.2
    have h := DFunLike.congr_fun (hdf.unique (hasFDerivAt_const 0 x)) v
    change fderiv ℝ f (p x) (fderiv ℝ p x v) = 0 at h
    rw [hcf] at h
    exact (mul_eq_zero.mp h).resolve_left hc.ne'
  have hnorm : (fun y => inner ℝ (N y) (N y)) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [hnh] with y hy
    rw [real_inner_self_eq_norm_sq, show ‖N y‖ = 1 from (hboundary _ (hfront hy)).2.1,
      one_pow]
  have hdn := (hNd.hasFDerivAt.inner ℝ hNd.hasFDerivAt).congr_of_eventuallyEq hnorm.symm
  have hNperp (v : Point d) : inner ℝ (N x) (fderiv ℝ N x v) = 0 := by
    have h := DFunLike.congr_fun (hdn.unique (hasFDerivAt_const 1 x)) v
    change inner ℝ (N x) (fderiv ℝ N x v) + inner ℝ (fderiv ℝ N x v) (N x) = 0 at h
    rw [real_inner_comm (N x) (fderiv ℝ N x v)] at h
    linarith
  have hrec : (fun y => p y - t y • N y) =ᶠ[𝓝 x] id :=
    mem_of_superset hnh hcoord
  have hder := (hpd.hasFDerivAt.sub (htd.hasFDerivAt.smul
    hNd.hasFDerivAt)).congr_of_eventuallyEq hrec.symm
  have hvel (v : Point d) : v = fderiv ℝ p x v -
        (fderiv ℝ t x v • N x + t x • fderiv ℝ N x v) := by
    have h := DFunLike.congr_fun (hder.fderiv.symm.trans (fderiv_id)) v
    simpa only [sub_apply, add_apply, smul_apply, smulRight_apply, id_apply, add_comm] using h.symm
  refine ⟨hvel, ?_⟩
  ext v
  have h := congrArg (inner ℝ (N x)) (hvel v)
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hpperp, hNperp, real_inner_self_eq_norm_sq, hunit] at h
  simp only [neg_apply, innerSL_apply_apply]
  linarith

/-- Minimize squared distance along the local retraction onto the frontier. -/
private theorem nearest_normal {B V : Set (Point d)} {p : Point d → Point d}
    (hV : IsOpen V) (hp : ContDiffOn ℝ ∞ p V) (hfront : MapsTo p V B)
    {x y ν : Point d} (hy : y ∈ V) (hpy : p y = y)
    (hmin : infDist x B = dist x y)
    (hproj : ∀ v, fderiv ℝ p y v = v - inner ℝ ν v • ν) :
    y - x = inner ℝ ν (y - x) • ν := by
  have hloc : IsLocalMin (fun z => ‖p z - x‖ ^ 2) y := by
    filter_upwards [hV.mem_nhds hy] with z hz
    have h := infDist_le_dist_of_mem (x := x) (hfront hz)
    rw [hmin] at h
    simpa only [dist_eq_norm, norm_sub_rev x, hpy] using
      pow_le_pow_left₀ dist_nonneg h 2
  have hpd := ((hp.contDiffAt (hV.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt.sub_const x
  have hd := (hasStrictFDerivAt_norm_sq (p y - x)).hasFDerivAt.comp y hpd
  have horth (v : Point d) : inner ℝ (y - x) (fderiv ℝ p y v) = 0 := by
    have h := DFunLike.congr_fun (hd.fderiv.symm.trans hloc.fderiv_eq_zero) v
    simp only [comp_apply, smul_apply, innerSL_apply_apply, zero_apply] at h
    rw [two_smul, hpy] at h
    linarith
  apply ext_inner_right ℝ
  intro v
  have h := horth v
  rw [hproj, inner_sub_right, real_inner_smul_right] at h
  rw [real_inner_smul_left]
  rw [real_inner_comm ν (y - x)] at h
  linarith

private theorem collar_distance {n : Point d → Point d} {y : Point d} {s : ℝ}
    (hn : ‖n y‖ = 1) : dist (collarPoint n y s) y = |s| := by
  rw [dist_eq_norm, show collarPoint n y s - y = -(s • n y) by
    simp [collarPoint], norm_neg, norm_smul, hn, mul_one,
    Real.norm_eq_abs]

private theorem reference_image (Ω : Domain d) {r : ℝ} (hr : 0 < r)
    {V : Set (Point d)} (hV : IsOpen V)
    {t : Point d → ℝ} {p : Point d → Point d}
    (hp : ContDiffOn ℝ ∞ p V)
    (hray : ∀ y ∈ frontier Ω.interior, ∀ s ∈ Ioo (-r) r,
      collarPoint Ω.normal y s ∈ V ∧ p (collarPoint Ω.normal y s) = y ∧
        t (collarPoint Ω.normal y s) = s)
    (hfront : MapsTo p V (frontier Ω.interior))
    (hcoord : ∀ x ∈ V, |t x| < r ∧ collarPoint Ω.normal (p x) (t x) = x)
    (hvel : ∀ y ∈ frontier Ω.interior, ∀ v,
      fderiv ℝ p y v = v - inner ℝ (Ω.normal y) v • Ω.normal y) :
    V = signedCollar Ω.interior r ∧
      ∀ x ∈ V, |t x| = infDist x (frontier Ω.interior) := by
  let B := frontier Ω.interior
  obtain ⟨f, _, _, hboundary⟩ := Ω.definingFunction
  have hunit (y : Point d) (hy : y ∈ B) : ‖Ω.normal y‖ = 1 := (hboundary y hy).2.1
  have hsub : V ⊆ signedCollar Ω.interior r := by
    intro x hx
    have hdist : dist x (p x) = |t x| :=
      (congrArg (dist · (p x)) (hcoord x hx).2).symm.trans (collar_distance (hunit _ (hfront hx)))
    change infEDist x B < ENNReal.ofReal r
    refine (infEDist_le_edist_of_mem (hfront hx)).trans_lt ?_
    rw [edist_dist, hdist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr (hcoord x hx).1
  have hnear (x : Point d) (hx : x ∈ signedCollar Ω.interior r) :
      x ∈ V ∧ |t x| = infDist x B := by
    obtain ⟨z, hz, _⟩ := infEDist_lt_iff.mp hx
    obtain ⟨y, hy, hxy⟩ := isClosed_frontier.exists_infDist_eq_dist ⟨z, hz⟩ x
    have hzero := hray y hy 0 ⟨neg_lt_zero.mpr hr, hr⟩
    simp only [collarPoint, zero_smul, sub_zero] at hzero
    let s := inner ℝ (Ω.normal y) (y - x)
    have hnormal : y - x = s • Ω.normal y :=
      nearest_normal hV hp hfront hzero.1 hzero.2.1 hxy (hvel y hy)
    have heq : collarPoint Ω.normal y s = x := by
      rw [collarPoint, ← hnormal, sub_sub_cancel]
    have hs : |s| = infDist x B := by
      rw [hxy, ← collar_distance (n := Ω.normal) (s := s) (hunit y hy), heq]
    have hs' : |s| < r := by
      exact hs.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hx)
    have hh := hray y hy s (abs_lt.mp hs')
    rw [heq] at hh
    exact ⟨hh.1, hh.2.2 ▸ hs⟩
  exact ⟨Subset.antisymm hsub (fun x hx => (hnear x hx).1),
    fun x hx => (hnear x (hsub hx)).2⟩

private theorem collar_reflection {B V : Set (Point d)} {n p : Point d → Point d}
    {t : Point d → ℝ} {r : ℝ}
    (hray : ∀ y ∈ B, ∀ s ∈ Ioo (-r) r,
      collarPoint n y s ∈ V ∧ p (collarPoint n y s) = y)
    (hcoord : ∀ x ∈ V, p x ∈ B ∧ |t x| < r ∧ x = collarPoint n (p x) (t x)) :
    let F := fun x => (2 : ℝ) • p x - x
    MapsTo F V V ∧ LeftInvOn F F V := by
  intro F
  have hp (x : Point d) (hx : x ∈ V) : F x ∈ V ∧ p (F x) = p x := by
    obtain ⟨hy, ht, he⟩ := hcoord x hx
    have hF : F x = collarPoint n (p x) (-t x) := by
      calc
        _ = (2 : ℝ) • p x - collarPoint n (p x) (t x) :=
          congrArg (fun z => (2 : ℝ) • p x - z) he
        _ = _ := by simp only [collarPoint, neg_smul]; module
    rw [hF]
    exact hray _ hy _ (abs_lt.mp (by rwa [abs_neg]))
  refine ⟨fun x hx => (hp x hx).1, fun x hx => ?_⟩
  change (2 : ℝ) • p (F x) - F x = x
  rw [(hp x hx).2]
  exact sub_sub_cancel _ _

private theorem reflection_det_mul {V : Set (Point d)} (hV : IsOpen V)
    {F : Point d → Point d} (hF : DifferentiableOn ℝ F V)
    (hmaps : MapsTo F V V) (hinv : LeftInvOn F F V)
    {x : Point d} (hx : x ∈ V) :
    |(fderiv ℝ F (F x)).det| * |(fderiv ℝ F x).det| = 1 := by
  have hnh := hV.mem_nhds hx
  have hd (y : Point d) (hy : y ∈ V) := (hF y hy).differentiableAt (hV.mem_nhds hy)
  have hc := ((hd (F x) (hmaps hx)).hasFDerivAt.comp x (hd x hx).hasFDerivAt).congr_of_eventuallyEq
    (show F ∘ F =ᶠ[𝓝 x] id from mem_of_superset hnh hinv).symm
  have he := congrArg ContinuousLinearMap.det (hc.unique (hasFDerivAt_id x))
  change LinearMap.det ((fderiv ℝ F (F x)).toLinearMap.comp (fderiv ℝ F x).toLinearMap) =
    LinearMap.det LinearMap.id at he
  simpa only [LinearMap.det_comp, LinearMap.det_id, abs_mul, abs_one] using congrArg abs he

private theorem inverse_det_bound {a b C : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hb : b ≤ C) (hm : b * a = 1) : C⁻¹ ≤ a :=
  (inv_le_iff_one_le_mul₀' hC).mpr (hm ▸ mul_le_mul_of_nonneg_right hb ha)

private theorem reflection_upper_bounds {K V : Set (Point d)} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) {F : Point d → Point d} (hF : ContDiffOn ℝ ∞ F V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ‖fderiv ℝ F x‖ ≤ C ∧ |(fderiv ℝ F x).det| ≤ C := by
  have hd := (hF.continuousOn_fderiv_of_isOpen hV (by simp)).mono hKV
  obtain ⟨a, ha⟩ := hK.bddAbove_image hd.norm
  obtain ⟨b, hb⟩ := hK.bddAbove_image (continuous_det.comp_continuousOn hd).abs
  refine ⟨max 1 (max a b), le_max_left _ _, fun x hx => ⟨?_, ?_⟩⟩
  · exact (ha ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb ⟨x, hx, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem reference_coordinates (Ω : Domain d) :
    ∃ r > 0, ∃ C : ℝ, 1 ≤ C ∧ ∃ (t : Point d → ℝ) (p : Point d → Point d),
      let V := signedCollar Ω.interior r
      ContDiffOn ℝ ∞ t V ∧ ContDiffOn ℝ ∞ p V ∧
      (∀ y ∈ frontier Ω.interior, ∀ s ∈ Ioo (-r) r,
        collarPoint Ω.normal y s ∈ V ∧ p (collarPoint Ω.normal y s) = y ∧
          t (collarPoint Ω.normal y s) = s) ∧
      (∀ x ∈ V, p x ∈ frontier Ω.interior ∧ |t x| = infDist x (frontier Ω.interior) ∧
        x = collarPoint Ω.normal (p x) (t x) ∧ (x ∈ Ω.interior ↔ 0 < t x) ∧
        fderiv ℝ t x = -innerSL ℝ (Ω.normal (p x))) ∧
      ∀ x ∈ signedCollar Ω.interior (r / 2),
        let L := fderiv ℝ (fun y => (2 : ℝ) • p y - y) x
        ‖L‖ ≤ C ∧ C⁻¹ ≤ |L.det| ∧ |L.det| ≤ C := by
  obtain ⟨r, hr, -, hV, g, hg, hl, hright, hmaps, hsign⟩ := reference_signed_collar Ω
  let B := frontier Ω.interior
  let Φ := fun (yt : Point d × ℝ) => collarPoint Ω.normal yt.1 yt.2
  let V := Φ '' (B ×ˢ Ioo (-r) r)
  let p := Prod.fst ∘ g
  let t := Prod.snd ∘ g
  have hp : ContDiffOn ℝ ∞ p V := contDiff_fst.comp_contDiffOn hg
  have ht : ContDiffOn ℝ ∞ t V := contDiff_snd.comp_contDiffOn hg
  have hfront : MapsTo p V B := fun _ hx => (hmaps hx).1
  have hcoord (x : Point d) (hx : x ∈ V) : |t x| < r ∧ collarPoint Ω.normal (p x) (t x) = x :=
    ⟨abs_lt.mpr (hmaps hx).2, hright hx⟩
  have hray (y : Point d) (hy : y ∈ B) (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      collarPoint Ω.normal y s ∈ V ∧ p (collarPoint Ω.normal y s) = y ∧
        t (collarPoint Ω.normal y s) = s := by
    have h := hl (x := (y, s)) ⟨hy, hs⟩
    exact ⟨⟨(y, s), ⟨hy, hs⟩, rfl⟩, congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hderiv (x : Point d) (hx : x ∈ V) :=
    parametrization_derivative Ω hV ht hp hfront (fun z hz => (hcoord z hz).2) hx
  have hvel (y : Point d) (hy : y ∈ B) (v : Point d) :
      fderiv ℝ p y v = v - inner ℝ (Ω.normal y) v • Ω.normal y := by
    have hy0 := hray y hy 0 ⟨neg_lt_zero.mpr hr, hr⟩
    simp only [collarPoint, zero_smul, sub_zero] at hy0
    have h := (hderiv y hy0.1).1 v
    rw [(hderiv y hy0.1).2] at h
    simp only [Function.comp_apply, hy0.2.1, hy0.2.2, neg_apply, innerSL_apply_apply,
      zero_smul, add_zero, neg_smul] at h
    calc
      _ = (fderiv ℝ p y) v - (-(inner ℝ (Ω.normal y) v • Ω.normal y)) -
          inner ℝ (Ω.normal y) v • Ω.normal y := by abel
      _ = _ := by rw [← h]
  obtain ⟨himage, hdist⟩ := reference_image Ω hr hV hp hray hfront hcoord hvel
  change V = signedCollar Ω.interior r at himage
  let K := cthickening (r / 2) B
  let W := signedCollar Ω.interior (r / 2)
  have hK : IsCompact K :=
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (Ω.bounded.closure.subset frontier_subset_closure)).cthickening
  have hKV : K ⊆ V := himage ▸ cthickening_subset_thickening' hr (half_lt_self hr) B
  have hWK : W ⊆ K := thickening_subset_cthickening _ _
  let F := fun x => (2 : ℝ) • p x - x
  have hF : ContDiffOn ℝ ∞ F V := (hp.const_smul 2).sub contDiff_id.contDiffOn
  obtain ⟨C, hC, hupper⟩ := reflection_upper_bounds hK hV hKV hF
  have hrayW (y : Point d) (hy : y ∈ B) (s : ℝ) (hs : s ∈ Ioo (-(r / 2)) (r / 2)) :
      collarPoint Ω.normal y s ∈ W ∧ p (collarPoint Ω.normal y s) = y := by
    have h := hray y hy s (abs_lt.mp ((abs_lt.mpr hs).trans (half_lt_self hr)))
    have hd := hdist _ h.1
    rw [h.2.2] at hd
    change |s| = (infEDist (collarPoint Ω.normal y s) B).toReal at hd
    have hB : B.Nonempty := ⟨y, hy⟩
    refine ⟨?_, h.2.1⟩
    change infEDist _ B < ENNReal.ofReal (r / 2)
    rw [← ENNReal.ofReal_toReal (infEDist_ne_top hB), ← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr (abs_lt.mpr hs)
  have hcoordW (x : Point d) (hx : x ∈ W) :
      p x ∈ B ∧ |t x| < r / 2 ∧ x = collarPoint Ω.normal (p x) (t x) := by
    have hxV := hKV (hWK hx)
    exact ⟨hfront hxV, (hdist x hxV).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hx),
      (hcoord x hxV).2.symm⟩
  obtain ⟨hFW, hinv⟩ := collar_reflection hrayW hcoordW
  have hW : IsOpen W := isOpen_thickening
  refine ⟨r, hr, C, hC, t, p, himage ▸ ht, himage ▸ hp, himage ▸ hray, ?_, ?_⟩
  · intro x hx
    have hxV : x ∈ V := himage ▸ hx
    refine ⟨hfront hxV, hdist x hxV, (hcoord x hxV).2.symm, ?_, (hderiv x hxV).2⟩
    have h := hsign (g x) (hmaps hxV)
    change collarPoint Ω.normal (p x) (t x) ∈ Ω.interior ↔ 0 < t x at h
    rwa [(hcoord x hxV).2] at h
  · intro x hx
    obtain ⟨hnorm, hdet⟩ := hupper x (hWK hx)
    have hm := reflection_det_mul hW (hF.differentiableOn (by simp) |>.mono (hWK.trans hKV))
      hFW hinv hx
    exact ⟨hnorm, inverse_det_bound (zero_lt_one.trans_le hC) (abs_nonneg _)
      (hupper _ (hWK (hFW hx))).2 hm, hdet⟩

private theorem fderiv_rescaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {x : Point d} (hf : DifferentiableAt ℝ f x)
    {s : ℝ} (hs : s ≠ 0) (z : Point d) (b : E) :
    fderiv ℝ (fun y => s • f (s⁻¹ • (y - z)) + b) (s • x + z) = fderiv ℝ f x := by
  have hE := ((hasFDerivAt_id (𝕜 := ℝ) (s • x + z)).sub_const z).const_smul s⁻¹
  have hbase : s⁻¹ • (s • x + z - z) = x := by simp [smul_smul, hs]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (s⁻¹ • (s • x + z - z)) := by
    rw [hbase]
    exact hf.hasFDerivAt
  have h := (((hf'.comp (s • x + z) hE).const_smul s).add_const b)
  refine h.fderiv.trans ?_
  ext v
  simp [smul_smul, hs]

private theorem half_space_frontier {ν : Point d} (hn : ‖ν‖ = 1) (a : ℝ) :
    frontier (halfSpace ν a) = {x | inner ℝ x ν = a} := by
  let L := innerSL ℝ ν
  have hsurj : Function.Surjective L := by
    intro b
    exact ⟨b • ν, by
      change inner ℝ ν (b • ν) = b
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]⟩
  have hfront := L.frontier_preimage hsurj (Iio a)
  rw [frontier_Iio] at hfront
  simpa only [L, preimage, mem_singleton_iff, mem_Iio, innerSL_apply_apply, halfSpace,
    real_inner_comm ν] using hfront

private theorem half_space_distance {ν : Point d} (hn : ‖ν‖ = 1) (a : ℝ) (x : Point d) :
    infEDist x (frontier (halfSpace ν a)) = ENNReal.ofReal |a - inner ℝ x ν| := by
  let t := a - inner ℝ x ν
  let y := x + t • ν
  have hy : y ∈ frontier (halfSpace ν a) := by
    rw [half_space_frontier hn]
    change inner ℝ (x + t • ν) ν = a
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    exact add_sub_cancel _ _
  refine le_antisymm ?_ (le_infEDist.mpr fun z hz => ?_)
  · have h := infEDist_le_edist_of_mem (x := x) hy
    rwa [edist_dist, dist_comm x, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_eq_abs] at h
  · have h := abs_real_inner_le_norm (z - x) ν
    have hz' : inner ℝ z ν = a := by
      rwa [half_space_frontier hn] at hz
    rw [inner_sub_left, hz', hn, mul_one, ← dist_eq_norm, dist_comm] at h
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal h

private theorem flat_reflection_norm {ν : Point d} (hn : ‖ν‖ = 1) :
    ‖ContinuousLinearMap.id ℝ (Point d) - (2 : ℝ) • (innerSL ℝ ν).smulRight ν‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖v - (2 : ℝ) • (inner ℝ ν v • ν)‖ ≤ 1 * ‖v‖
  rw [one_mul, smul_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_comm ν v]
  ring_nf
  exact le_rfl

/-- Signed depth, footpoint and reflection on a common strip for the fixed-scale class.
The flat model uses the outward unit normal convention of SZ16 L773–778. -/
public theorem SignedCollarCoordinates.proof : SignedCollarCoordinates.Stmt := by
  intro d Ω _
  obtain ⟨r, hr, C, hC, t, p, ht, hp, hray, hcoords, hbounds⟩ := reference_coordinates Ω
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let B := frontier Ω.interior
  let V := signedCollar Ω.interior r
  have hV : IsOpen V := isOpen_thickening
  refine ⟨ρ, C, hρ, hC₀, ?_⟩
  intro D n hD
  let S := signedCollar D ρ
  have hS : IsOpen S := isOpen_thickening
  rcases hD with ⟨s, hs, z, hD, hn⟩ | ⟨ν, hν, a, hD, hn⟩ | hD
  · have hs₀ : 0 < s := zero_lt_one.trans_le hs
    let e : Point d ≃ᵈ Point d := DilationEquiv.smulTorsor z hs₀.ne'
    have hDe : e '' Ω.interior = D := hD.symm
    have hBe : e '' B = frontier D := by
      change e.toHomeomorph '' frontier Ω.interior = frontier D
      rw [e.toHomeomorph.image_frontier, show e.toHomeomorph '' Ω.interior = D from hDe]
    have hyB (y : Point d) (hy : y ∈ B) : e y ∈ frontier D := hBe ▸ mem_image_of_mem e hy
    have hnormal (y : Point d) (hy : y ∈ B) : n (e y) = Ω.normal y := by
      have h := hn (hyB y hy)
      change n (e y) = Ω.normal (e.symm (e y)) at h
      rwa [e.symm_apply_apply] at h
    have hed (x y : Point d) : edist (e x) (e y) = ENNReal.ofReal s * edist x y := by
      change edist (s • x + z) (s • y + z) = _
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
        ← smul_sub, norm_smul, Real.norm_of_nonneg hs₀.le, ENNReal.ofReal_mul hs₀.le]
    have hdist (x : Point d) : infEDist (e x) (frontier D) = ENNReal.ofReal s * infEDist x B := by
      rw [← hBe]
      simp only [infEDist, iInf_image, hed,
        ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hs₀) ENNReal.ofReal_ne_top]
    have hsmall (x : Point d) (hx : e x ∈ S) : x ∈ signedCollar Ω.interior ρ := by
      change _ < ENNReal.ofReal ρ at hx ⊢
      rw [hdist] at hx
      have hscale : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs
      have hle : infEDist x B ≤ ENNReal.ofReal s * infEDist x B :=
        le_mul_of_one_le_left' hscale
      exact hle.trans_lt hx
    have hbig (x : Point d) (hx : e x ∈ S) : x ∈ V :=
      thickening_mono (half_lt_self hr).le _ (hsmall x hx)
    have hback : MapsTo e.symm S V := by
      intro y hy
      exact hbig _ (by simpa only [e.apply_symm_apply] using hy)
    let t' := fun x => s * t (e.symm x)
    let p' := fun x => e (p (e.symm x))
    have hes : ContDiff ℝ ∞ (e.symm : Point d → Point d) :=
      (contDiff_id.sub contDiff_const).const_smul s⁻¹
    have he : ContDiff ℝ ∞ (e : Point d → Point d) :=
      (contDiff_id.const_smul s).add contDiff_const
    have ht' : ContDiffOn ℝ ∞ t' S := (ht.comp hes.contDiffOn hback).const_smul s
    have hp' : ContDiffOn ℝ ∞ p' S := he.comp_contDiffOn (hp.comp hes.contDiffOn hback)
    have hpoint (y : Point d) (hy : y ∈ B) (u : ℝ) :
        collarPoint n (e y) (s * u) = e (collarPoint Ω.normal y u) := by
      change s • y + z - (s * u) • n (e y) = s • (y - u • Ω.normal y) + z
      rw [hnormal y hy, smul_sub, smul_smul]
      abel
    have hray' (y : Point d) (hy : y ∈ frontier D) (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) :
        collarPoint n y u ∈ S ∧ p' (collarPoint n y u) = y ∧ t' (collarPoint n y u) = u := by
      obtain ⟨y₀, hy₀, rfl⟩ := (hBe.symm ▸ hy : y ∈ e '' B)
      have hu₀ : u / s ∈ Ioo (-r) r := by
        apply abs_lt.mp
        rw [abs_div, abs_of_pos hs₀]
        exact ((div_le_self (abs_nonneg u) hs).trans_lt (abs_lt.mpr hu)).trans (half_lt_self hr)
      have hcancel : s * (u / s) = u := by rw [mul_comm, div_mul_cancel₀ _ hs₀.ne']
      have heq : collarPoint n (e y₀) u = e (collarPoint Ω.normal y₀ (u / s)) := by
        simpa only [hcancel] using hpoint y₀ hy₀ (u / s)
      have hnormal' : ‖n (e y₀)‖ = 1 := by
        rw [hnormal y₀ hy₀]
        obtain ⟨_, _, _, hf⟩ := Ω.definingFunction
        exact (hf y₀ hy₀).2.1
      refine ⟨?_, ?_, ?_⟩
      · change infEDist _ _ < ENNReal.ofReal ρ
        refine (infEDist_le_edist_of_mem hy).trans_lt ?_
        rw [edist_dist, collar_distance hnormal']
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr (abs_lt.mpr hu)
      · simp only [heq, p', e.symm_apply_apply, (hray y₀ hy₀ (u / s) hu₀).2.1]
      · simp only [heq, t', e.symm_apply_apply, (hray y₀ hy₀ (u / s) hu₀).2.2, hcancel]
    have hcoords' (x : Point d) (hx : x ∈ S) :
        p' x ∈ frontier D ∧ |t' x| < ρ ∧ x = collarPoint n (p' x) (t' x) ∧
        (x ∈ D ↔ 0 < t' x) ∧ (x ∈ D → t' x = infDist x (frontier D)) ∧
        ‖fderiv ℝ t' x‖ = 1 ∧ ∀ v, fderiv ℝ t' x v = -inner ℝ (n (p' x)) v := by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨hy, hd, heq, hsign, hder⟩ := hcoords x (hbig x hx)
      have hp₀ : p' (e x) = e (p x) := by simp only [p', e.symm_apply_apply]
      have ht₀ : t' (e x) = s * t x := by simp only [t', e.symm_apply_apply]
      have hdist' : |t' (e x)| = infDist (e x) (frontier D) := by
        rw [ht₀, abs_mul, abs_of_pos hs₀, hd]
        change _ = (infEDist (e x) (frontier D)).toReal
        rw [hdist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs₀.le]
        rfl
      have hsign' : e x ∈ D ↔ 0 < t' (e x) := by
        rw [← hDe, e.injective.mem_set_image, hsign, ht₀, mul_pos_iff_of_pos_left hs₀]
      have hder' : fderiv ℝ t' (e x) = -innerSL ℝ (n (p' (e x))) := by
        have hdₜ := (ht.contDiffAt (hV.mem_nhds (hbig x hx))).differentiableAt (by simp)
        rw [hp₀, hnormal _ hy, ← hder]
        change fderiv ℝ (fun y => s * t (s⁻¹ • (y - z))) (s • x + z) = fderiv ℝ t x
        simpa only [smul_eq_mul, add_zero] using fderiv_rescaled hdₜ hs₀.ne' z (0 : ℝ)
      have hunit : ‖n (p' (e x))‖ = 1 := by
        rw [hp₀, hnormal _ hy]
        obtain ⟨_, _, _, hf⟩ := Ω.definingFunction
        exact (hf _ hy).2.1
      refine ⟨hp₀ ▸ hyB _ hy, hdist'.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hx), ?_,
        hsign', fun hxD => (abs_of_pos (hsign'.mp hxD)).symm.trans hdist', ?_, ?_⟩
      · rw [hp₀, ht₀, hpoint _ hy]
        exact congrArg e heq
      · rw [hder', norm_neg, innerSL_apply_norm, hunit]
      · simp only [hder', neg_apply, innerSL_apply_apply, implies_true]
    obtain ⟨hFmaps, hFinv⟩ := collar_reflection
      (fun y hy u hu => ⟨(hray' y hy u hu).1, (hray' y hy u hu).2.1⟩)
      (fun x hx => ⟨(hcoords' x hx).1, (hcoords' x hx).2.1, (hcoords' x hx).2.2.1⟩)
    refine ⟨t', p', hS, ht', hp', hray', hcoords', hFmaps, hFinv, ?_⟩
    intro x hx
    obtain ⟨x, rfl⟩ := e.surjective x
    let F := fun y => (2 : ℝ) • p y - y
    have hconj : (fun y => (2 : ℝ) • p' y - y) =
        fun y => s • F (e.symm y) + z := by
      funext y
      have he₀ : s • e.symm y + z = y := e.apply_symm_apply y
      change (2 : ℝ) • (s • p (e.symm y) + z) - y = s • F (e.symm y) + z
      calc
        _ = (2 : ℝ) • (s • p (e.symm y) + z) - (s • e.symm y + z) :=
          congrArg (fun w => (2 : ℝ) • (s • p (e.symm y) + z) - w) he₀.symm
        _ = _ := by dsimp [F]; module
    have hF : ContDiffOn ℝ ∞ F V := (hp.const_smul 2).sub contDiff_id.contDiffOn
    have hFd := (hF.contDiffAt (hV.mem_nhds (hbig x hx))).differentiableAt (by simp)
    have hder : fderiv ℝ (fun y => (2 : ℝ) • p' y - y) (e x) = fderiv ℝ F x := by
      rw [hconj]
      exact fderiv_rescaled hFd hs₀.ne' z z
    simpa only [hder] using hbounds x (hsmall x hx)
  · subst D
    let t₀ := fun x => a - inner ℝ x ν
    let p₀ := fun x => x + t₀ x • ν
    have ht₀ : ContDiff ℝ ∞ t₀ :=
      contDiff_const.sub (contDiff_id.inner ℝ contDiff_const)
    have hp₀ : ContDiff ℝ ∞ p₀ := contDiff_id.add (ht₀.smul contDiff_const)
    have hn₀ (y : Point d) (hy : y ∈ frontier (halfSpace ν a)) : n y = ν := hn hy
    have hside (x : Point d) : x ∈ halfSpace ν a ↔ 0 < t₀ x := sub_pos.symm
    have hdist (x : Point d) :
        infEDist x (frontier (halfSpace ν a)) = ENNReal.ofReal |t₀ x| :=
      half_space_distance hν a x
    have hmem (x : Point d) : x ∈ S ↔ |t₀ x| < ρ := by
      change infEDist _ _ < ENNReal.ofReal ρ ↔ _
      rw [hdist]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)
    have hfront (x : Point d) : p₀ x ∈ frontier (halfSpace ν a) := by
      rw [half_space_frontier hν]
      change inner ℝ (x + t₀ x • ν) ν = a
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      exact add_sub_cancel _ _
    have hrec (x : Point d) : x = collarPoint n (p₀ x) (t₀ x) := by
      rw [collarPoint, hn₀ _ (hfront x)]
      exact (add_sub_cancel_right _ _).symm
    have hray₀ (y : Point d) (hy : y ∈ frontier (halfSpace ν a))
        (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) :
        collarPoint n y u ∈ S ∧ p₀ (collarPoint n y u) = y ∧ t₀ (collarPoint n y u) = u := by
      have hy' : inner ℝ y ν = a := by rwa [half_space_frontier hν] at hy
      have htu : t₀ (collarPoint n y u) = u := by
        change a - inner ℝ (y - u • n y) ν = u
        rw [hn₀ y hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hy', hν, one_pow, mul_one, sub_sub_cancel]
      refine ⟨(hmem _).mpr ?_, ?_, htu⟩
      · rw [htu]
        exact abs_lt.mpr hu
      · change collarPoint n y u + t₀ (collarPoint n y u) • ν = y
        rw [htu, collarPoint, hn₀ y hy, sub_add_cancel]
    have hdt (x : Point d) : HasFDerivAt t₀ (-innerSL ℝ ν) x := by
      have h := ((innerSL ℝ ν).hasFDerivAt (x := x)).const_sub a
      simpa only [t₀, innerSL_apply_apply, real_inner_comm ν] using h
    let F := fun x => (2 : ℝ) • p₀ x - x
    obtain ⟨hFm, hFi⟩ := collar_reflection
      (fun y hy u hu => ⟨(hray₀ y hy u hu).1, (hray₀ y hy u hu).2.1⟩)
      (fun x hx => ⟨hfront x, (hmem x).mp hx, hrec x⟩)
    have hF : ContDiff ℝ ∞ F := (hp₀.const_smul 2).sub contDiff_id
    have hdf (x : Point d) :
        fderiv ℝ F x = ContinuousLinearMap.id ℝ (Point d) -
          (2 : ℝ) • (innerSL ℝ ν).smulRight ν := by
      have hFeq : F = fun y => y + (2 : ℝ) • (t₀ y • ν) := by
        funext y
        dsimp [F, p₀]
        module
      rw [hFeq]
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).add (((hdt x).smul_const ν).const_smul (2 : ℝ))
      change HasFDerivAt (𝕜 := ℝ) (fun y : Point d => y + (2 : ℝ) • (t₀ y • ν)) _ x at h
      refine h.fderiv.trans ?_
      apply ContinuousLinearMap.ext
      intro v
      change v + (2 : ℝ) • ((-innerSL ℝ ν) v • ν) =
        v - (2 : ℝ) • ((innerSL ℝ ν) v • ν)
      rw [neg_apply, neg_smul, smul_neg, sub_eq_add_neg]
    refine ⟨t₀, p₀, hS, ht₀.contDiffOn, hp₀.contDiffOn, hray₀, ?_, hFm, hFi, ?_⟩
    · intro x hx
      refine ⟨hfront x, (hmem x).mp hx, hrec x, hside x, ?_, ?_, ?_⟩
      · intro hxD
        change t₀ x = (infEDist x (frontier (halfSpace ν a))).toReal
        rw [hdist, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos ((hside x).mp hxD)]
      · rw [(hdt x).fderiv, norm_neg, innerSL_apply_norm, hν]
      · simp only [(hdt x).fderiv, hn₀ _ (hfront x), neg_apply, innerSL_apply_apply, implies_true]
    · intro x hx
      have hmul := reflection_det_mul hS (hF.differentiable (by simp)).differentiableOn hFm hFi hx
      rw [hdf (F x), hdf x] at hmul
      have hab : |(fderiv ℝ F x).det| = 1 := by
        rw [hdf]
        nlinarith [abs_nonneg (ContinuousLinearMap.id ℝ (Point d) -
          (2 : ℝ) • (innerSL ℝ ν).smulRight ν).det]
      change ‖fderiv ℝ F x‖ ≤ C ∧ C⁻¹ ≤ |(fderiv ℝ F x).det| ∧ |(fderiv ℝ F x).det| ≤ C
      exact ⟨(hdf x ▸ flat_reflection_norm hν).trans hC,
        inverse_det_bound hC₀ (abs_nonneg _) (hab.trans_le hC) (by rw [hab, one_mul]), hab.trans_le hC⟩
  · subst D
    have hS₀ : signedCollar (univ : Set (Point d)) ρ = ∅ := by
      change thickening ρ (frontier (univ : Set (Point d))) = ∅
      rw [frontier_univ, thickening_empty]
    exact ⟨fun _ => 0, fun _ => 0, by simp [hS₀, MapsTo]⟩

end BoundaryLayers
