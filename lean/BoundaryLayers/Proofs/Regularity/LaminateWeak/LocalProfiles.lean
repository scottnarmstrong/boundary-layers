/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
public import BoundaryLayers.Proofs.Regularity.LocalForm.Assembly
public import BoundaryLayers.Proofs.Regularity.LocalForm.Base
public import BoundaryLayers.Proofs.Regularity.LocalForm.Centers
public import BoundaryLayers.Proofs.Regularity.LocalForm.FarGeometry
public import BoundaryLayers.Proofs.Regularity.LocalForm.ModeIdentity
public import BoundaryLayers.Proofs.Regularity.LocalForm.Table
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation
import all BoundaryLayers.Proofs.Regularity.LocalForm.Main

/-! The local cone profiles with their dependence on the height of the rational normal. -/

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LaminateWeak

open LocalForm

private theorem profile_estimate {D : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {C : ℕ → ℕ → ℝ} {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K₀ : Point (D + 1) × Point (D + 1) → Vec (I × J)}
    {B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    {K : Point (D + 1) → Point (D + 1) → Vec (I × J)}
    (hK : KernelSeries C e K₀ B K) (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k})
    (j i : ℕ) (hi : i ≤ j) :
    ∀ z ∈ polarDomain (Point D) ×ˢ univ, ‖iteratedFDeriv ℝ i (B k.1) z‖ ≤
      (∑ i ∈ Finset.range (tableRadius (D + 1) j),
        ∑ N ∈ Finset.range (tableRadius (D + 1) j), |C i N|) *
        (‖lattice k.1‖ ^ (D + 4))⁻¹ := by
  intro z hz
  exact (hK.profile_bound k.1 k.2 i (D + 4) z hz).trans
    (mul_le_mul_of_nonneg_right (le_table_sum (D + 1) j C hi (by omega)) (by positivity))

theorem weighted_local_form (D : ℕ) (Ω : Domain (D + 1)) (U : Set (Point D))
    (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ)
    (hchart : BoundaryChart Ω U ψ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (hSU : tsupport φ ⊆ U)
    {C : ℕ → ℕ → ℝ} {I J : Type} [Fintype I] [Fintype J]
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K₀ : Point (D + 1) × Point (D + 1) → Vec (I × J)}
    {B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    {K : Point (D + 1) → Point (D + 1) → Vec (I × J)}
    {g : BoundaryInput (D + 1) J} (he : IsFrame e) (hK : KernelSeries C e K₀ B K)
    (hg : SmoothDatum g) :
    ∃ (T : Set {k : Fin (D + 1) → ℤ // PrimitiveVector k}) (a : T → Point D)
      (L : ℝ) (c M : ℕ → ℝ) (F₀ : Point D → Vec I) (P : T → ℝ × Point D → Vec I),
      (∀ j, 0 ≤ M j) ∧ (∀ i, a i ∈ U ∧ Ω.normal (ψ (a i)) = direction i.1.1) ∧
      (∀ y ∈ tsupport φ, ∀ k, PrimitiveVector k → Ω.normal (ψ y) = direction k →
        ∃ i, i.1.1 = k ∧ a i = y) ∧
      ConeSeries L c a (fun i j => M j * (‖lattice i.1.1‖ ^ (D + 4))⁻¹) F₀ P
        (fun y => φ y • kernelMean K g (Ω.normal (ψ y)) (ψ y)) := by
  classical
  let S := tsupport φ
  let n : Point D → Point (D + 1) := Ω.normal ∘ ψ
  have hS : IsCompact S := hcompact
  have hφS : Function.support φ ⊆ S := subset_tsupport φ
  have hU := hchart.isOpen
  obtain ⟨hn, hinj, hunit, himm⟩ := chartNormal_facts hchart
  change ContDiffOn ℝ ∞ n U at hn
  change InjOn n U at hinj
  change (∀ y ∈ U, ‖n y‖ = 1) at hunit
  change (∀ y ∈ U, Function.Injective (fderiv ℝ n y)) at himm
  obtain ⟨P, δ₀, hP, hPU, hδ₀, hPnear⟩ := compact_centers hU hn hunit himm hS hSU
  obtain ⟨r, hr, hr1, A₁, B₁, C₁, hA₁, hB₁, hC₁, hnear⟩ :=
    near_uniform_geometry hU hn hunit himm hP hPU hφ hS.isClosed hφS
  obtain ⟨δ₁, hδ₁, hsep⟩ :=
    compact_normal_separation hn.continuousOn hinj hP hS hPU hSU (half_pos hr)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hfar⟩ :=
    far_uniform_geometry hU hn hunit (hP.union (isCompact_singleton (x := (0 : Point D)))) hS hSU hφ hφS hr hδ
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, G₀, hG₀x, hG₀w, hG₀q, hG₀v, hG₀s⟩ :=
    base_geometry hU hn hunit hS hSU hφ hφS
  obtain ⟨L₀, hL₀⟩ := hS.bddAbove_image continuous_norm.continuousOn
  let L := L₀ + 1
  have hL (x : Point D) (hx : L ≤ ‖x‖) : x ∉ S := by
    intro hxS
    have hb := hL₀ (mem_image_of_mem _ hxS)
    dsimp [L] at hx
    linarith
  let A := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let T : Set A := {k | direction k.1 ∈ n '' P}
  let w (k : A) := (‖lattice k.1‖ ^ (D + 4))⁻¹
  have hw : Summable w := (summable_height (D + 1)).of_nonneg_of_le
    (fun _ => by positivity) (fun k => by
      change _ ≤ (‖lattice k.1‖ ^ (D + 3))⁻¹
      have hk := Interpolation.one_le_norm_lattice k.2.1
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hk (by omega)))
  have hw0 (k : A) : 0 ≤ w k := by dsimp [w]; positivity
  let c₀ := modeCost A₀ B₀ C₀
  let c₁ := modeCost A₁ B₁ C₁
  let c₂ := modeCost A₂ B₂ (fun _ => 1)
  have hc₀ (j : ℕ) : 0 ≤ c₀ j := modeCost_nonneg j (hA₀ j) (hB₀ j) (hC₀ j)
  have hc₁ (j : ℕ) : 0 ≤ c₁ j := modeCost_nonneg j (hA₁ j) (hB₁ j) (hC₁ j)
  have hc₂ (j : ℕ) : 0 ≤ c₂ j := modeCost_nonneg j (hA₂ j) (hB₂ j) le_rfl
  let c (j : ℕ) := c₀ j + c₁ j + c₂ j
  let m (j : ℕ) := ∑ i ∈ Finset.range (tableRadius (D + 1) j),
    ∑ N ∈ Finset.range (tableRadius (D + 1) j), |C i N|
  let G (j : ℕ) := chartNorm ψ S g j
  have hm (j : ℕ) : 0 ≤ m j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG (j : ℕ) : 0 ≤ G j := chartNorm_nonneg hU hchart.smooth hg hS hSU j
  let M (j : ℕ) := c j * m j * G j
  have hM (j : ℕ) : 0 ≤ M j := by
    have := hc₀ j
    have := hc₁ j
    have := hc₂ j
    have := hm j
    have := hG j
    dsimp [M, c]
    positivity
  have hmP (j : ℕ) (i : ℕ) (hij : i ≤ j) (z) (hz : z ∈ shell (D + 1) ×ˢ univ) :
      ‖iteratedFDeriv ℝ i K₀ z‖ ≤ m j :=
    (hK.bound i z hz).trans (le_table_sum (D + 1) j C hij (Nat.zero_le _))
  obtain ⟨F₀, hF₀, hF₀b, hF₀eq, hF₀zero⟩ := G₀.localize isOpen_univ hU
    (isOpen_lt continuous_const continuous_norm |>.inter (isOpen_lt continuous_norm continuous_const))
    hS hSU (fun j => (hA₀ j).trans' zero_le_one) hB₀ hC₀ hchart.smooth hg hK.smooth hm hmP hG
  let v (x : Point D) (θ : Point (D + 1)) := g (ψ x, θ)
  have hF₀value (x : Point D) :
      F₀ x = φ x • phaseAction (fun θ => K₀ (n x, θ)) (v x) := by
    by_cases hx : x ∈ U
    · have hh := hF₀eq x (by rwa [hG₀v])
      rw [hG₀x, hG₀w, hG₀q] at hh
      exact hh.trans (phaseAction_smul _ _ _)
    · have hxS : x ∉ S := fun h => hx (hSU h)
      rw [hF₀zero x (mem_univ _) (by simpa [hG₀s] using hxS), Function.notMem_support.mp
        (fun h => hxS (hφS h)), zero_smul]
  let F (x : Point D) := φ x • kernelMean K g (n x) (ψ x)
  let cap (k : A) (x : Point D) :=
    φ x • phaseAction (fun θ => capCone (direction k.1) (e k.1) (fun z => B k.1 (z, θ)) (n x)) (v x)
  have hsum (x : Point D) : HasSum (fun k => cap k x) (F x - F₀ x) := by
    change HasSum (fun k => cap k x) (φ x • kernelMean K g (n x) (ψ x) - F₀ x)
    rw [hF₀value, ← smul_sub]
    by_cases hx : x ∈ U
    · exact (hasSum_kernel_phase hK hg (hunit x hx) (x := ψ x)).const_smul (φ x)
    · have hφx : φ x = 0 := Function.notMem_support.mp fun h => hx (hSU (hφS h))
      simp [cap, hφx]
  let a : T → Point D := fun k => center (n := n) (T := P) k
  let a' (k : A) := if h : k ∈ T then a ⟨k, h⟩ else 0
  let t' (k : A) := if k ∈ T then (1 : ℝ) else 0
  have ha' (k : A) : a' k ∈ P ∪ {0} := by
    by_cases hk : k ∈ T
    · exact Or.inl (by simpa [a', hk] using (center_mem (n := n) (T := P) ⟨k, hk⟩))
    · simp [a', hk]
  have ht' (k : A) : t' k ∈ ({0, 1} : Set ℝ) := by by_cases hk : k ∈ T <;> simp [t', hk]
  have hgap (k : A) (x : Point D) (hx : x ∈ S)
      (hz : t' k = 0 ∨ r / 2 ≤ ‖x - a' k‖) : δ ≤ ‖n x - direction k.1‖ := by
    by_cases hk : k ∈ T
    · have hz' : r / 2 ≤ ‖x - a ⟨k, hk⟩‖ := by simpa [t', a', hk] using hz
      have hh := hsep _ (center_mem (n := n) (T := P) ⟨k, hk⟩) x hx hz'
      have heq : n (a ⟨k, hk⟩) = direction k.1 := center_normal (n := n) (T := P) ⟨k, hk⟩
      rw [heq] at hh
      exact (min_le_right _ _).trans hh
    · rw [norm_sub_rev]
      exact (min_le_left _ _).trans (no_center_gap hPnear k.2 hk hx)
  have hfR (k : A) : ∃ R : Point D → Vec I,
      ContDiff ℝ ∞ R ∧
      (∀ j x, ‖iteratedFDeriv ℝ j R x‖ ≤ c₂ j * (m j * w k) * G j) ∧
      ∀ x, R x = (1 - t' k * radialCutoff r (‖x - a' k‖ ^ 2)) • cap k x := by
    obtain ⟨Q, hQx, hQv, hQw, hQq⟩ := hfar _ (ha' k) _ (ht' k) _
      (Series.norm_direction k.2) _ (he k.1) (hgap k)
    obtain ⟨R, hR, hRb, hReq, hR0⟩ := Q.localize isOpen_univ hU
      (isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))) hS hSU
      (fun j => (hA₂ j).trans' zero_le_one) hB₂ (fun _ => le_rfl) hchart.smooth hg
      (hK.profile k.1 k.2) (fun j => mul_nonneg (hm j) (hw0 k)) (profile_estimate hK k) hG
    refine ⟨R, contDiffOn_univ.mp hR, fun j x => hRb j x (mem_univ _), ?_⟩
    apply far_mode_formula hφS hSU hunit (Series.norm_direction k.2) (he k.1) (hK.support k.1 k.2)
    · intro x hx hp hZ
      have hxV : x ∈ Q.valid := by rw [hQv]; exact ⟨hx, hp, hZ⟩
      have hh := hReq x hxV
      rw [hQw, hQq, hQx] at hh
      exact hh
    · intro x hx
      apply hR0 x (mem_univ _)
      intro h
      have hv := Q.suppValid (show x ∈ univ ∩ Q.closedSupport from ⟨mem_univ _, h⟩)
      rw [hQv] at hv
      exact hx hv
  choose R hR hRb hReq using hfR
  have hfB (k : T) : ∃ P' : ℝ × Point D → Vec I,
      ConeProfile (fun j => c₁ j * (m j * w k.1) * G j) P' ∧
      ∀ x, cone (a k) P' x = radialCutoff r (‖x - a k‖ ^ 2) • cap k.1 x := by
    have hka : n (a k) = direction k.1.1 := center_normal (n := n) (T := P) k
    have hke (s : Point D) : ⟪n (a k), e k.1.1 s⟫ = 0 := by rw [hka]; exact he k.1.1 s
    obtain ⟨Q, hQx, hQw, hQq, hvalid, hseg, hQs⟩ :=
      hnear (a k) (center_mem (n := n) (T := P) k) (e k.1.1) hke
    have hpol : IsOpen (polarDomain (Point D)) :=
      isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    obtain ⟨P', hP', hP'b, hP'e, hP'0⟩ := Q.localize hpol hU hpol hS hSU
      (fun j => (hA₁ j).trans' zero_le_one) hB₁ hC₁ hchart.smooth hg
      (hK.profile k.1.1 k.1.2) (fun j => mul_nonneg (hm j) (hw0 k.1)) (profile_estimate hK k.1) hG
    refine ⟨P', ⟨hP', hP'b, ?_⟩, ?_⟩
    · intro z hz hz1
      by_cases hzr : z.1 ≤ r
      · have hh := hP'e z (hvalid z hz hzr)
        rw [hQw] at hh
        have hc0 := radialCutoff_zero hr (pow_le_pow_left₀ hr.le (hr1.trans hz1) 2)
        simpa [nearData, hc0, phaseAction_zero] using hh
      · apply hP'0 z hz
        intro h
        rw [hQs] at h
        exact hzr h.1
    · intro x
      unfold cap
      rw [← hka]
      refine near_mode_formula hU hn (hunit _ (hPU (center_mem k)))
        hke hr (fun z hz hrz => hseg z (hvalid z hz hrz)) ?_ ?_ x
      · intro z hz hrz
        have hh := hP'e z (hvalid z hz hrz)
        rw [hQw, hQq, hQx] at hh
        exact hh
      · intro z hz hrz
        apply hP'0 z hz
        intro h
        rw [hQs] at h
        exact not_le_of_gt hrz h.1
  choose P' hP' hP'eq using hfB
  have hB' (i : T) : ConeProfile (fun j => M j * w i.1) (P' i) := by
    refine ⟨(hP' i).1, ?_, (hP' i).2.2⟩
    intro j z hz
    refine ((hP' i).2.1 j z hz).trans ?_
    have hc : c₁ j ≤ c j := by dsimp [c]; linarith [hc₀ j, hc₂ j]
    calc
      _ ≤ c j * (m j * w i.1) * G j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (mul_nonneg (hm j) (hw0 _))) (hG j)
      _ = _ := by dsimp [M]; ring
  have hF₀b' (j : ℕ) (x : Point D) : ‖iteratedFDeriv ℝ j F₀ x‖ ≤ M j :=
    (hF₀b j x (mem_univ _)).trans (by
      have hc : c₀ j ≤ c j := by dsimp [c]; linarith [hc₁ j, hc₂ j]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hm j)) (hG j))
  have hRb' (j : ℕ) (k : A) (x : Point D) : ‖iteratedFDeriv ℝ j (R k) x‖ ≤ M j * w k := by
    refine (hRb k j x).trans ?_
    have hc : c₂ j ≤ c j := by dsimp [c]; linarith [hc₀ j, hc₁ j]
    calc
      _ ≤ c j * (m j * w k) * G j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (mul_nonneg (hm j) (hw0 _))) (hG j)
      _ = _ := by dsimp [M]; ring
  have hRzero (k : A) (x : Point D) (hx : L ≤ ‖x‖) : R k x = 0 := by
    rw [hReq k x]
    simp [cap, Function.notMem_support.mp (fun h => hL x hx (hφS h))]
  have hparts (k : T) (x : Point D) : cap k.1 x - R k.1 x = cone (a k) (P' k) x := by
    rw [hP'eq k x, hReq k.1 x]
    simp only [t', ite_eq_left k.property, a', dite_eq_left k.property, one_mul, sub_smul, one_smul,
      sub_sub_cancel]
  have hnone (k : A) (hk : k ∉ T) (x : Point D) : cap k x = R k x := by
    simp [hReq k x, t', hk]
  have hcone := assemble_cone_series (T := T) (a := a) (L := L) center_injective hM hw hw0
    (contDiffOn_univ.mp hF₀) hF₀b'
    (fun x hx => hF₀zero x (mem_univ _) (by simpa [hG₀s] using hL x hx))
    hR hRb' hRzero hB' hsum hparts hnone
  refine ⟨T, a, L, _, M, _, P', hM,
    fun i => ⟨hPU (center_mem i), center_normal i⟩, ?_, hcone⟩
  intro y hy k hk hky
  have hmem : (⟨k, hk⟩ : A) ∈ T :=
    hPnear y hy _ (Series.norm_direction hk) (by rw [← hky]; simpa [n] using hδ₀)
  let i : T := ⟨⟨k, hk⟩, hmem⟩
  exact ⟨i, rfl, hinj (hPU (center_mem i)) (hSU hy) ((center_normal i).trans hky.symm)⟩

end BoundaryLayers.LaminateWeak
