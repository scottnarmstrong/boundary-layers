/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
public import BoundaryLayers.Proofs.Regularity.Series.SmoothSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The Taylor expansion in the radius of the cone at the rational direction itself. -/

open Set Filter
open scoped ContDiff Nat Topology

namespace BoundaryLayers.KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The angles and phases on which the coefficients are defined. -/
@[expose] public def angles (D : ℕ) : Set (Point D × Point (D + 1)) :=
  {θ : Point D | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2} ×ˢ univ

/-- The expansion of `r b(r, θ, y)` at `r = 0`, for a profile with bounded derivatives. -/
public theorem cone_expansion [CompleteSpace W] {b : (ℝ × Point D) × Point (D + 1) → W}
    {β : ℕ → ℝ} (hb : Profile b β) (hper : ∀ z, Periodic fun y => b (z, y)) :
    ∃ Q : ℕ → Point D × Point (D + 1) → W,
      (∀ q, ContDiffOn ℝ ∞ (Q q) (angles D)) ∧ (∀ q θ, Periodic fun y => Q q (θ, y)) ∧
      (∀ x, Q 0 x = 0) ∧
      ∀ l, ∀ x ∈ angles D, ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
        ‖r • b ((r, x.1), x.2) - ∑ q ∈ Finset.range (l + 1), r ^ q • Q q x‖ ≤ β l * r ^ (l + 1) := by
  let X := Point D × Point (D + 1)
  let F : ℝ × X → W := fun z => b ((z.1, z.2.1), z.2.2)
  let Ω : Set (ℝ × X) := Ioi 0 ×ˢ angles D
  have hang : IsOpen (angles D) := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).prod isOpen_univ
  have hΩ : IsOpen Ω := isOpen_Ioi.prod hang
  let I := (LinearIsometryEquiv.prodAssoc ℝ ℝ (Point D) (Point (D + 1))).symm
  have hF_eq : F = b ∘ I := rfl
  have hmaps : MapsTo I Ω (polarDomain (Point D) ×ˢ univ) := fun z hz =>
    ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩
  have hF : ContDiffOn ℝ ∞ F Ω := hb.smooth.comp I.toContinuousLinearEquiv.contDiff.contDiffOn hmaps
  have hFb : ∀ j, ∀ z ∈ Ω, ‖iteratedFDeriv ℝ j F z‖ ≤ β j := by
    intro j z hz
    have h := I.norm_iteratedFDerivWithin_comp_right b isOpen_profileDomain.uniqueDiffOn
      (x := z) (hmaps hz) j
    have hp : IsOpen (I ⁻¹' (polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1))))) :=
      isOpen_profileDomain.preimage I.continuous
    rw [iteratedFDerivWithin_of_isOpen j hp (show z ∈ I ⁻¹' _ from hmaps hz),
      iteratedFDerivWithin_of_isOpen j isOpen_profileDomain (hmaps hz)] at h
    rw [hF_eq, h]
    exact hb.bound j _ (hmaps hz)
  -- the derivatives in the radius
  let g : ℕ → ℝ × X → W := fun m z => iteratedFDeriv ℝ m F z (fun _ => ((1 : ℝ), (0 : X)))
  have hg : ∀ m, ContDiffOn ℝ ∞ (g m) Ω := fun m => eval_contDiffOn hΩ hF m _
  have hgb : ∀ m j, ∀ z ∈ Ω, ‖iteratedFDeriv ℝ j (g m) z‖ ≤ β (m + j) := by
    intro m j z hz
    refine (eval_bound hΩ hF m _ j z hz).trans ?_
    have h1 : ‖((1 : ℝ), (0 : X))‖ = 1 := by simp [Prod.norm_def]
    rw [Finset.prod_const, h1, one_pow, one_mul]
    exact hFb _ z hz
  have hβ : ∀ m j, ∀ x ∈ angles D, 0 ≤ β (m + j) := fun m j x hx =>
    (norm_nonneg _).trans (hgb m j ((1 : ℝ), x) ⟨show (0 : ℝ) < 1 by norm_num, hx⟩)
  have hdiff : ∀ m j, ∀ x ∈ angles D, ∀ r r' : ℝ, 0 < r → 0 < r' →
      ‖iteratedFDeriv ℝ j (g m) (r, x) - iteratedFDeriv ℝ j (g m) (r', x)‖ ≤
        β (m + (j + 1)) * |r - r'| := by
    intro m j x hx r r' hr hr'
    have hconv : Convex ℝ (Ioi (0 : ℝ) ×ˢ ({x} : Set X)) := (convex_Ioi 0).prod (convex_singleton x)
    have hsub : ∀ z ∈ Ioi (0 : ℝ) ×ˢ ({x} : Set X), z ∈ Ω := fun z hz =>
      ⟨hz.1, by rw [mem_singleton_iff.mp hz.2]; exact hx⟩
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ j (g m)) (C := β (m + (j + 1)))
      (fun z hz => (((hg m).contDiffAt (hΩ.mem_nhds (hsub z hz))).iteratedFDeriv_right
        (i := j) (m := ∞) le_rfl).differentiableAt (by simp))
      (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hgb m (j + 1) z (hsub z hz))
      (x := (r', x)) (y := (r, x)) ⟨hr', rfl⟩ ⟨hr, rfl⟩
    have hn : ‖((r, x) : ℝ × X) - (r', x)‖ = |r - r'| := by
      simp [Prod.norm_def]
    rwa [hn] at h
  have hslice : ∀ m j (r : ℝ) (x : X), 0 < r → x ∈ angles D →
      iteratedFDeriv ℝ j (fun y => g m (r, y)) x =
        (iteratedFDeriv ℝ j (g m) (r, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := by
    intro m j r x hr hx
    let L := ContinuousLinearMap.inr ℝ ℝ X
    let G : ℝ × X → W := fun z => g m ((r, 0) + z)
    let Ω' : Set (ℝ × X) := (fun z => (r, 0) + z) ⁻¹' Ω
    have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
    have hG : ContDiffOn ℝ ∞ G Ω' :=
      (hg m).comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
    have hL : IsOpen (L ⁻¹' Ω') := hΩ'.preimage L.continuous
    have he : (r, 0) + L x = (r, x) := by simp [L]
    have htm : L x ∈ Ω' := by
      change (r, 0) + L x ∈ Ω
      rw [he]
      exact ⟨hr, hx⟩
    have h := L.iteratedFDerivWithin_comp_right (f := G) (s := Ω') hG hΩ'.uniqueDiffOn
      hL.uniqueDiffOn (x := x) htm (i := j) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hL (show x ∈ L ⁻¹' Ω' from htm),
      iteratedFDerivWithin_of_isOpen j hΩ' htm] at h
    have hc : (fun y => g m (r, y)) = G ∘ L := by
      funext y
      simp [G, L]
    rw [hc, h, iteratedFDeriv_comp_add_left, he]
  have hsm : ∀ m (r : ℝ), 0 < r → ContDiffOn ℝ ∞ (fun y => g m (r, y)) (angles D) := fun m r hr =>
    (hg m).comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hr, hy⟩
  -- the limits at radius zero
  let ε : ℕ → ℝ := fun n => (1 / 4) * (1 / 2) ^ n
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, |ε (n + 1) - ε n| ≤ ε n := by
    intro n
    have h : ε (n + 1) = ε n / 2 := by
      simp only [ε, pow_succ]
      ring
    rw [h, abs_le]
    constructor <;> linarith [hε n]
  have hεsum : Summable ε := summable_geometric_two.mul_left _
  have hε0 : Tendsto ε atTop (𝓝 0) := hεsum.tendsto_atTop_zero
  let f : ℕ → ℕ → X → W := fun m n x => g m (ε (n + 1), x) - g m (ε n, x)
  let Lim : ℕ → X → W := fun m x => g m (ε 0, x) + ∑' n, f m n x
  have hfsm : ∀ m n, ContDiffOn ℝ ∞ (f m n) (angles D) := fun m n =>
    (hsm m _ (hε _)).sub (hsm m _ (hε _))
  have hfb : ∀ m j n, ∀ x ∈ angles D, ‖iteratedFDeriv ℝ j (f m n) x‖ ≤
      β (m + (j + 1)) * ε n := by
    intro m j n x hx
    have h1 : ContDiffAt ℝ ∞ (fun y => g m (ε (n + 1), y)) x :=
      (hsm m _ (hε _)).contDiffAt (hang.mem_nhds hx)
    have h2 : ContDiffAt ℝ ∞ (fun y => g m (ε n, y)) x :=
      (hsm m _ (hε _)).contDiffAt (hang.mem_nhds hx)
    have hs : iteratedFDeriv ℝ j (f m n) x = iteratedFDeriv ℝ j (fun y => g m (ε (n + 1), y)) x -
        iteratedFDeriv ℝ j (fun y => g m (ε n, y)) x :=
      iteratedFDeriv_sub_apply (h1.of_le (mod_cast le_top)) (h2.of_le (mod_cast le_top))
    rw [hs, hslice m j _ x (hε _) hx, hslice m j _ x (hε _) hx]
    have hc : ∀ P Q : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × X) W,
        P.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ X) -
          Q.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ X) =
        (P - Q).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := fun P Q => by
      ext v
      rfl
    rw [hc]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ X)).trans ?_
    exact (hdiff m j x hx _ _ (hε _) (hε _)).trans
      (mul_le_mul_of_nonneg_left (hεle n) (hβ m (j + 1) x hx))
  have hLsm : ∀ m, ContDiffOn ℝ ∞ (Lim m) (angles D) := by
    intro m
    refine (hsm m _ (hε 0)).add ?_
    exact (Series.smooth_sum_on hang (f := f m) (M := fun j n => β (m + (j + 1)) * ε n) (hfsm m)
      (fun j => hεsum.mul_left _) (fun j n x hx => hfb m j n x hx)).1
  have hlim : ∀ m, ∀ x ∈ angles D, ∀ r : ℝ, 0 < r → ‖g m (r, x) - Lim m x‖ ≤ β (m + 1) * r := by
    intro m x hx r hr
    have hsum : Summable fun n => f m n x := by
      refine (hεsum.mul_left (β (m + (0 + 1)))).of_norm_bounded fun n => ?_
      have h := hfb m 0 n x hx
      rwa [norm_iteratedFDeriv_zero] at h
    have ht : Tendsto (fun n => g m (ε n, x)) atTop (𝓝 (Lim m x)) := by
      have h := hsum.hasSum.tendsto_sum_nat.const_add (g m (ε 0, x))
      refine h.congr fun n => ?_
      rw [Finset.sum_range_sub (fun n => g m (ε n, x))]
      abel
    have hb' : ∀ n, ‖g m (r, x) - g m (ε n, x)‖ ≤ β (m + 1) * |r - ε n| := by
      intro n
      have h := hdiff m 0 x hx r (ε n) hr (hε n)
      have hz : ∀ z w : ℝ × X, ‖iteratedFDeriv ℝ 0 (g m) z - iteratedFDeriv ℝ 0 (g m) w‖ =
          ‖g m z - g m w‖ := by
        intro z w
        rw [iteratedFDeriv_zero_eq_comp]
        simp only [Function.comp_apply]
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      rwa [hz] at h
    have h1 : Tendsto (fun n => ‖g m (r, x) - g m (ε n, x)‖) atTop (𝓝 ‖g m (r, x) - Lim m x‖) :=
      (tendsto_const_nhds.sub ht).norm
    have h2 := ((tendsto_const_nhds (x := r)).sub hε0).abs.const_mul (β (m + 1))
    rw [sub_zero, abs_of_pos hr] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 hb'
  have htay : ∀ p, ∀ x ∈ angles D, ∀ r : ℝ, 0 < r →
      ‖F (r, x) - ∑ m ∈ Finset.range (p + 1), ((m ! : ℝ)⁻¹ * r ^ m) • Lim m x‖ ≤
        β (p + 1) * r ^ (p + 1) := by
    intro p x hx r hr
    have hsl : ContDiffOn ℝ ∞ (fun t => F (t, x)) (Ioi 0) :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun t ht => ⟨ht, hx⟩
    have hder : ∀ m (t : ℝ), 0 < t → iteratedDeriv m (fun t => F (t, x)) t = g m (t, x) := by
      intro m t ht
      rw [iteratedDeriv_eq_iteratedFDeriv, slice_eq hΩ hF t x ⟨ht, hx⟩]
      rfl
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ‖F (r, x) - ∑ m ∈ Finset.range (p + 1), ((m ! : ℝ)⁻¹ * (r - e) ^ m) • g m (e, x)‖ ≤
          β (p + 1) * (r - e) ^ (p + 1) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with e he
      have hsub : Icc e (e + (r - e)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le he.1 ht.1
      have h := taylor_interval isOpen_Ioi hsl (a := e) (T := r - e) (M := β (p + 1))
        (sub_pos.mpr he.2) hsub p (fun t ht => by
          rw [hder _ t (hsub ht)]
          have h := hgb (p + 1) 0 (t, x) ⟨hsub ht, hx⟩
          rwa [norm_iteratedFDeriv_zero] at h)
      rw [add_sub_cancel] at h
      have hs : ∑ i ∈ Finset.range (p + 1), ((i ! : ℝ)⁻¹ * (r - e) ^ i) •
            iteratedDeriv i (fun t => F (t, x)) e =
          ∑ m ∈ Finset.range (p + 1), ((m ! : ℝ)⁻¹ * (r - e) ^ m) • g m (e, x) :=
        Finset.sum_congr rfl fun m _ => by rw [hder m e he.1]
      rwa [hs] at h
    have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hre : Tendsto (fun e : ℝ => r - e) (𝓝[>] 0) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub he0
    have hgl : ∀ m, Tendsto (fun e => g m (e, x)) (𝓝[>] 0) (𝓝 (Lim m x)) := by
      intro m
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun e : ℝ => β (m + 1) * e) (𝓝[>] 0) (𝓝 0) := by
        simpa using he0.const_mul (β (m + 1))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hlim m x hx e he
    refine le_of_tendsto_of_tendsto ?_ ((hre.pow (p + 1)).const_mul (β (p + 1))) hev
    exact (tendsto_const_nhds.sub (tendsto_finsetSum _ fun m _ =>
      ((hre.pow m).const_mul _).smul (hgl m))).norm
  -- periodicity
  have hgper : ∀ m (r : ℝ) (θ : Point D) (y : Point (D + 1)) (z : Fin (D + 1) → ℤ),
      g m (r, (θ, y + lattice z)) = g m (r, (θ, y)) := by
    intro m r θ y z
    let v : ℝ × X := (0, (0, lattice z))
    have hv : (fun w => F (w + v)) = F := by
      funext w
      change b ((w.1 + 0, w.2.1 + 0), w.2.2 + lattice z) = b ((w.1, w.2.1), w.2.2)
      rw [add_zero, add_zero]
      exact hper (w.1, w.2.1) w.2.2 z
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) m v (r, (θ, y))
    rw [hv] at h
    have he : ((r, (θ, y)) : ℝ × X) + v = (r, (θ, y + lattice z)) := by
      change (r + 0, (θ + 0, y + lattice z)) = (r, (θ, y + lattice z))
      rw [add_zero, add_zero]
    rw [he] at h
    simp only [g, h]
  have hLper : ∀ m (θ : Point D) (y : Point (D + 1)) (z : Fin (D + 1) → ℤ),
      Lim m (θ, y + lattice z) = Lim m (θ, y) := by
    intro m θ y z
    simp only [Lim, f, hgper]
  let Q : ℕ → X → W := fun q x => match q with
    | 0 => 0
    | q + 1 => (q ! : ℝ)⁻¹ • Lim q x
  refine ⟨Q, fun q => ?_, fun q θ y z => ?_, fun x => rfl, fun l x hx r hr => ?_⟩
  · cases q with
    | zero => exact contDiffOn_const
    | succ q => exact (hLsm q).const_smul _
  · cases q with
    | zero => rfl
    | succ q => exact congrArg ((q ! : ℝ)⁻¹ • ·) (hLper q θ y z)
  · change ‖r • F (r, x) - _‖ ≤ _
    cases l with
    | zero =>
      have h := hgb 0 0 (r, x) ⟨hr.1, hx⟩
      rw [norm_iteratedFDeriv_zero] at h
      have hg0 : g 0 (r, x) = F (r, x) := iteratedFDeriv_zero_apply _
      rw [hg0] at h
      have hs : ∑ q ∈ Finset.range (0 + 1), r ^ q • Q q x = 0 := by simp [Q]
      rw [hs, sub_zero, norm_smul, Real.norm_of_nonneg hr.1.le, zero_add, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right h hr.1.le
    | succ p =>
      have hs : ∑ q ∈ Finset.range (p + 1 + 1), r ^ q • Q q x =
          r • ∑ m ∈ Finset.range (p + 1), ((m ! : ℝ)⁻¹ * r ^ m) • Lim m x := by
        have h0 : Q 0 x = 0 := rfl
        rw [Finset.sum_range_succ', h0, smul_zero, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        change r ^ (m + 1) • (m ! : ℝ)⁻¹ • Lim m x = _
        rw [smul_smul, smul_smul, pow_succ']
        congr 1
        ring
      rw [hs, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.1.le]
      refine (mul_le_mul_of_nonneg_left (htay p x hx r hr.1) hr.1.le).trans (le_of_eq ?_)
      rw [pow_succ' r (p + 1)]
      ring

end BoundaryLayers.KernelExpansion
