/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.Basic

/-! Each term of the expansion is smooth up to the boundary, has the right boundary values, and all its derivatives
are bounded. Expansion paper, Lemma 8.1. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## The pieces -/

public theorem one_le_H {P : Patches d} {q H : ℝ} {J k σ : ℕ} {Hs : ℕ → ℝ}
    (hP : AdmissibleTo col q J k H Hs σ P) (hne : Ω.boundary.Nonempty) (α : Fin P.card) : 1 ≤ H := by
  obtain ⟨Hs', -, h⟩ := hP
  obtain ⟨p, hp⟩ := hne
  have hl := h.birth_le α
  have h1 := h.partition _ hl p hp
  have h2 : ∃ β, P.birth β = P.birth α ∧ P.weight β p ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero (fun β hβ => hc β (Finset.mem_filter.1 hβ).2)] at h1
    exact zero_ne_one h1
  obtain ⟨β, hβ, hw⟩ := h2
  refine le_trans ?_ (h.overlap _ hl p)
  have : 0 < {γ | P.birth γ = P.birth α ∧ p ∈ P.support Ω γ}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨β, hβ, subset_closure ⟨hp, hw⟩⟩
  exact_mod_cast this

public theorem frozenPiece {P : Patches d} {q H : ℝ} {J k σ : ℕ} {Hs : ℕ → ℝ} (hd : 2 ≤ d)
    (hP : AdmissibleTo col q J k H Hs σ P) (hq : q ∈ Ioc (0 : ℝ) 1) (α : Fin P.card) :
    FrozenPiece Ω q (max H 1) σ (P.support Ω α) (P.ref α) (P.scale α) := by
  have hH : max H 1 = H := max_eq_left (one_le_H hP (boundary_nonempty Ω hd) α)
  obtain ⟨Hs', -, h⟩ := hP
  rw [hH]
  exact ⟨hq, closure_minimal (fun p hp => hp.1) isClosed_frontier, isClosed_closure, h.ref_unit α,
    h.scale_mem α, h.ref_close α, h.gap α⟩

open Classical in
/-- The pieces born up to the order `j` which live at `p`. -/
@[expose] public def near (Ω : SmoothDomain d) (P : Patches d) (j : ℕ) (p : Point d) : Finset (Fin P.card) :=
  {α | P.birth α ≤ j ∧ p ∈ P.support Ω α}

public theorem card_near {P : Patches d} {q H : ℝ} {J j k σ : ℕ} {Hs : ℕ → ℝ}
    (hP : AdmissibleTo col q J k H Hs σ P) (hj : j ≤ J) (p : Point d) :
    ((near Ω P j p).card : ℝ) ≤ (j + 1) * H := by
  classical
  obtain ⟨Hs', -, h⟩ := hP
  set s : ℕ → Finset (Fin P.card) := fun l => {α | P.birth α = l ∧ p ∈ P.support Ω α} with hs
  have h1 : near Ω P j p ⊆ (Finset.range (j + 1)).biUnion s := by
    intro α hα
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    simp only [Finset.mem_biUnion, Finset.mem_range, hs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨P.birth α, Nat.lt_succ_of_le hα.1, rfl, hα.2⟩
  have h2 : ∀ l ∈ Finset.range (j + 1), ((s l).card : ℝ) ≤ H := by
    intro l hl
    have h3 := h.overlap l ((Nat.le_of_lt_succ (Finset.mem_range.1 hl)).trans hj) p
    have e : {α | P.birth α = l ∧ p ∈ P.support Ω α} = ((s l : Finset (Fin P.card)) : Set (Fin P.card)) := by
      ext α
      simp [hs]
    rwa [e, Set.ncard_coe_finset] at h3
  calc ((near Ω P j p).card : ℝ) ≤ ∑ l ∈ Finset.range (j + 1), ((s l).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ Finset.range (j + 1), H := Finset.sum_le_sum h2
    _ = (j + 1) * H := by simp

/-- Near a point, only the pieces which live at its foot contribute. -/
public theorem eventually_zero_of_not_mem {S : Set (Point d)} (hS : IsClosed S) {ε : ℝ} (hε : 0 < ε)
    {F : LayerField d m} (hF : IsLayerField col S F) {x : Point d} (hx : x ∈ col.region) (hxi : x ∈ Ω.interior)
    (hn : col.foot x ∉ S) : ∀ᶠ y in 𝓝 x, F (phi col ε y) = 0 := by
  have hc : ContinuousAt col.foot x := (col.contDiffAt_foot (region_subset hx)).continuousAt
  filter_upwards [isOpen_region.mem_nhds hx, (Collar.isOpen_domain Ω).mem_nhds hxi,
    hc.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hn)] with y hy hyi hyS
  have hdy : 0 ≤ col.depth y := by
    rw [← dist_eq_depth hy (subset_closure hyi)]
    exact infDist_nonneg
  refine hF.support _ (phi_mem hε hy hdy) ?_
  change col.foot (col.foot y) ∉ S
  rw [col.foot_foot (region_subset hy)]
  exact hyS

/-! ## Gluing across the collar -/

public theorem glue (hd : 2 ≤ d) {a b w : Field d m}
    (ha : SmoothNear (closure Ω.interior ∩ col.region) a) (hb : SmoothNear (closure Ω.interior) b)
    (hab : ∀ x ∈ Ω.interior, col.radius / 2 < Ω.dist x → x ∈ col.region → a x = b x)
    (haw : ∀ x ∈ closure Ω.interior, x ∈ col.region → a x = w x)
    (hbw : ∀ x ∈ closure Ω.interior, x ∉ col.region → b x = w x) :
    ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧ EqOn V w (closure Ω.interior) := by
  classical
  obtain ⟨Ua, hUa, hSa, ha'⟩ := ha
  obtain ⟨Ub, hUb, hSb, hb'⟩ := hb
  set W : Set (Point d) := Ω.interior ∩ {x | col.radius / 2 < Ω.dist x} with hW
  have hWo : IsOpen W := (Collar.isOpen_domain Ω).inter (isOpen_lt continuous_const (continuous_dist Ω))
  refine ⟨col.region.piecewise a b, ⟨(col.region ∩ Ua) ∪ (W ∩ Ub), (isOpen_region.inter hUa).union (hWo.inter hUb),
    ?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases h : x ∈ col.region
    · exact Or.inl ⟨h, hSa ⟨hx, h⟩⟩
    refine Or.inr ⟨⟨?_, ?_⟩, hSb hx⟩
    · by_contra hi
      refine h (boundary_subset_region ?_)
      change x ∈ frontier Ω.interior
      rw [(Collar.isOpen_domain Ω).frontier_eq]
      exact ⟨hx, hi⟩
    · rw [mem_region_iff hd, not_lt] at h
      exact lt_of_lt_of_le (half_lt_self col.radius_pos) h
  · refine ContDiffOn.union_of_isOpen ?_ ?_ (isOpen_region.inter hUa) (hWo.inter hUb)
    · exact (ha'.mono inter_subset_right).congr fun x hx => piecewise_eq_of_mem _ _ _ hx.1
    · refine (hb'.mono inter_subset_right).congr fun x hx => ?_
      by_cases h : x ∈ col.region
      · rw [piecewise_eq_of_mem _ _ _ h]
        exact hab x hx.1.1 hx.1.2 h
      · rw [piecewise_eq_of_notMem _ _ _ h]
  · intro x hx
    by_cases h : x ∈ col.region
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact haw x hx h
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact hbw x hx h

/-! ## Smoothness -/

section Smooth

variable {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {L : ℕ} {P : Patches d}
  {E : Fields d m P}

public theorem smoothNear_twoScale {h : TwoScale d m} (hh : SmoothNear (Stages.closedSet Ω) h) (ε : ℝ)
    {S : Set (Point d)} (hS : S ⊆ closure Ω.interior) : SmoothNear S fun x => h (x, ε⁻¹ • x) :=
  hh.comp_mapsTo (Stages.smoothNear_of_contDiff (contDiff_id.prodMk (contDiff_const_smul _)))
    fun _ hx => ⟨hS hx, mem_univ _⟩

public theorem contDiffAt_twoScale {h : TwoScale d m} (hh : SmoothNear (Stages.closedSet Ω) h) (ε : ℝ)
    {x : Point d} (hx : x ∈ Ω.interior) : ContDiffAt ℝ ∞ (fun x => h (x, ε⁻¹ • x)) x :=
  Stages.smoothNear_contDiffAt (smoothNear_twoScale hh ε subset_closure) hx

public theorem smoothNear_layer {F : LayerField d m} (hF : SmoothNear (layerSet col) F) (hε : 0 < ε) :
    SmoothNear (closure Ω.interior ∩ col.region) fun x => F (phi col ε x) := by
  refine hF.comp_mapsTo ⟨col.region, isOpen_region, inter_subset_right, contDiffOn_phi ε⟩ fun x hx => ?_
  refine phi_mem hε hx.2 ?_
  rw [← dist_eq_depth hx.2 hx.1]
  exact infDist_nonneg

public theorem smoothNear_cut (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (w : ℝ) (S : Set (Point d))
    (hS : S ⊆ col.region) : SmoothNear S fun x => φ (col.depth x / w) :=
  ⟨col.region, isOpen_region, hS, hφ.comp_contDiffOn (contDiffOn_depth.div_const w)⟩

/-- `(1 - η(δ/ε)) K(x, x/ε)` is smooth up to the boundary. -/
public theorem smooth_tail (hd : 2 ≤ d) {K : TwoScale d m} (hK : SmoothNear (Stages.closedSet Ω) K) (hε : 0 < ε)
    (hεr : ε ≤ col.radius / 4) :
    ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧
      EqOn V (fun x => (1 - col.η (Ω.dist x / ε)) • K (x, ε⁻¹ • x)) (closure Ω.interior) := by
  refine glue (col := col) hd (a := fun x => (1 - col.η (col.depth x / ε)) • K (x, ε⁻¹ • x))
    (b := fun x => K (x, ε⁻¹ • x)) ?_ (smoothNear_twoScale hK ε subset_rfl) ?_ ?_ ?_
  · exact (smoothNear_cut (fun t => 1 - col.η t) (contDiff_const.sub col.smooth_cutoffs.2.2) ε _
      inter_subset_right).bilinear (smoothNear_twoScale hK ε inter_subset_left) (ContinuousLinearMap.lsmul ℝ ℝ)
  · intro x hx h1 h2
    have : col.η (col.depth x / ε) = 0 := by
      refine col.η_spec.2 _ ?_
      rw [← dist_eq_depth h2 (subset_closure hx), le_div_iff₀ hε]
      linarith [col.radius_pos]
    simp only [this, sub_zero, one_smul]
  · intro x hx h
    simp only [dist_eq_depth h hx]
  · intro x hx h
    rw [mem_region_iff hd, not_lt] at h
    have : col.η (Ω.dist x / ε) = 0 := by
      refine col.η_spec.2 _ ?_
      rw [le_div_iff₀ hε]
      linarith [col.radius_pos]
    simp only [this, sub_zero, one_smul]

public theorem smooth_term (hd : 2 ≤ d) (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε L P E)
    (hε : 0 < ε) (hεr : ε ≤ col.radius / 4) {j : ℕ} (hj : j ≤ L)
    (hZ : ∀ α, P.birth α ≤ j → SmoothNear (layerSet col) (E.Z α j)) :
    ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧ EqOn V (term col ε P E j) (closure Ω.interior) := by
  have hK1 := Stages.smoothNear_K hχ hE (n := j) (by omega)
  have hK2 := Stages.smoothNear_K hχ hE (n := j + 1) (by omega)
  have hv := hE.bulk_smooth j hj
  refine glue (col := col) hd (a := fun x => E.v j x + col.η (col.depth x / ε) • E.K j (x, ε⁻¹ • x) +
      (1 - col.η (col.depth x / ε)) • E.K (j + 1) (x, ε⁻¹ • x) +
      col.ζ (col.depth x / 1) • ∑ α with P.birth α ≤ j, E.Z α j (phi col ε x))
    (b := fun x => E.v j x + E.K (j + 1) (x, ε⁻¹ • x)) ?_ ?_ ?_ ?_ ?_
  · refine Stages.smoothNear_add (Stages.smoothNear_add (Stages.smoothNear_add
      (smoothNear_mono hv inter_subset_left) ?_) ?_) ?_
    · exact (smoothNear_cut col.η col.smooth_cutoffs.2.2 ε _ inter_subset_right).bilinear
        (smoothNear_twoScale hK1 ε inter_subset_left) (ContinuousLinearMap.lsmul ℝ ℝ)
    · exact (smoothNear_cut (fun t => 1 - col.η t) (contDiff_const.sub col.smooth_cutoffs.2.2) ε _
        inter_subset_right).bilinear (smoothNear_twoScale hK2 ε inter_subset_left) (ContinuousLinearMap.lsmul ℝ ℝ)
    · refine (smoothNear_cut col.ζ col.smooth_cutoffs.1 1 _ inter_subset_right).bilinear ?_
        (ContinuousLinearMap.lsmul ℝ ℝ)
      exact SmoothNear.finset_sum _ fun α hα => smoothNear_layer (hZ α (Finset.mem_filter.1 hα).2) hε
  · exact Stages.smoothNear_add hv (smoothNear_twoScale hK2 ε subset_rfl)
  · intro x hx h1 h2
    have hdx := dist_eq_depth h2 (subset_closure hx)
    have h3 : col.η (col.depth x / ε) = 0 := by
      refine col.η_spec.2 _ ?_
      rw [← hdx, le_div_iff₀ hε]
      linarith [col.radius_pos]
    have h4 : col.ζ (col.depth x / 1) = 0 := by
      refine col.ζ_spec.2 _ ?_
      rw [div_one, ← hdx]
      exact h1.le.trans (le_abs_self _)
    simp only [h3, h4, zero_smul, add_zero, sub_zero, one_smul]
  · intro x hx h
    simp only [term, dist_eq_depth h hx, div_one, phi]
  · intro x hx h
    rw [mem_region_iff hd, not_lt] at h
    have h3 : col.η (Ω.dist x / ε) = 0 := by
      refine col.η_spec.2 _ ?_
      rw [le_div_iff₀ hε]
      linarith [col.radius_pos]
    have h4 : col.ζ (Ω.dist x) = 0 := by
      refine col.ζ_spec.2 _ ?_
      exact (by linarith [col.radius_pos] : col.radius / 2 ≤ Ω.dist x).trans (le_abs_self _)
    simp only [term, h3, h4, zero_smul, add_zero, sub_zero, one_smul]

/-- The boundary values of the terms. -/
public theorem term_boundary (hE : IsExpansion col A χ f g ε L P E) {q H : ℝ} {k σ : ℕ} {Hs : ℕ → ℝ}
    (hP : AdmissibleTo col q L k H Hs σ P) {j : ℕ} (hj : j ≤ L) {p : Point d} (hp : p ∈ Ω.boundary) :
    term col ε P E j p = if j = 0 then g (p, ε⁻¹ • p) else 0 := by
  obtain ⟨Hs', -, h⟩ := hP
  have hr : p ∈ col.region := boundary_subset_region hp
  have hd0 : Ω.dist p = 0 := infDist_zero_of_mem hp
  have hf : col.foot p = p := col.foot_of_mem_boundary hp
  have h1 : col.η (0 / ε) = 1 := col.η_spec.1 _ (by simp)
  have h2 : col.ζ 0 = 1 := col.ζ_spec.1 _ (by simpa using by linarith [col.radius_pos])
  have hZ : ∀ α, P.birth α ≤ j → E.Z α j (p, ε⁻¹ • p, 0 / ε) =
      (if j = P.birth α then P.weight α p •
        ((if j = 0 then g (p, ε⁻¹ • p) else 0) - E.K j (p, ε⁻¹ • p)) else 0) -
      E.b α j (p, ε⁻¹ • p) := by
    intro α hα
    have hl := hE.layer α j hj hα
    rw [zero_div, hl.remainder, hl.trace p hr, hf]
    simp
  have hsum : ∑ α with P.birth α ≤ j, E.Z α j (p, ε⁻¹ • p, 0 / ε) =
      ((if j = 0 then g (p, ε⁻¹ • p) else 0) - E.K j (p, ε⁻¹ • p)) - E.v j p := by
    rw [Finset.sum_congr rfl fun α hα => hZ α (Finset.mem_filter.1 hα).2, Finset.sum_sub_distrib,
      hE.bulk_trace j hj p hp]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_filter]
    have e : (Finset.univ.filter fun α => P.birth α ≤ j ∧ j = P.birth α) =
        Finset.univ.filter fun α => P.birth α = j := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [e, ← Finset.sum_smul, h.partition j hj p hp, one_smul]
  simp only [term, hd0, hf, h1, h2, one_smul, sub_self, zero_smul, add_zero]
  rw [hsum]
  abel

end Smooth

/-! ## Bounds with the weight of the gradient -/

/-- The value is bounded by `Θ`, and the derivatives, in units of `ε`, by `Θ ε / (ε + δ)`. -/
public structure Good (ε δ : ℝ) (a : ℕ) (Θ : ℝ) (u : Field d m) (x : Point d) : Prop where
  smooth : ContDiffAt ℝ ∞ u x
  value : ‖u x‖ ≤ Θ
  deriv : ∀ i, 1 ≤ i → i ≤ a → ε ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ Θ * (ε / (ε + δ))

variable {ε δ Θ Θ' : ℝ} {a : ℕ} {u v : Field d m} {x : Point d}

public theorem Good.mono (h : Good ε δ a Θ u x) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΘ : Θ ≤ Θ') : Good ε δ a Θ' u x :=
  ⟨h.smooth, h.value.trans hΘ, fun i hi hia => (h.deriv i hi hia).trans
    (mul_le_mul_of_nonneg_right hΘ (div_nonneg hε (add_nonneg hε hδ)))⟩

public theorem Good.congr (h : Good ε δ a Θ u x) (e : v =ᶠ[𝓝 x] u) : Good ε δ a Θ v x :=
  ⟨h.smooth.congr_of_eventuallyEq e, by rw [e.eq_of_nhds]; exact h.value,
    fun i hi hia => by rw [(e.iteratedFDeriv ℝ i).eq_of_nhds]; exact h.deriv i hi hia⟩

public theorem Good.zero (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΘ : 0 ≤ Θ) : Good ε δ a Θ (0 : Field d m) x := by
  refine ⟨contDiffAt_const, by simpa using hΘ, fun i hi _ => ?_⟩
  rw [show (0 : Field d m) = fun _ => (0 : Value m) from rfl, iteratedFDeriv_const_of_ne (by omega)]
  simp only [Pi.zero_apply, norm_zero, mul_zero]
  exact mul_nonneg hΘ (div_nonneg hε (add_nonneg hε hδ))

public theorem Good.add (h : Good ε δ a Θ u x) (h' : Good ε δ a Θ' v x) (hε : 0 ≤ ε) :
    Good ε δ a (Θ + Θ') (u + v) x := by
  refine ⟨h.smooth.add h'.smooth, (norm_add_le _ _).trans (add_le_add h.value h'.value), fun i hi hia => ?_⟩
  have hi' : ((i : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDeriv_add_apply (h.smooth.of_le hi') (h'.smooth.of_le hi'), add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hε i)).trans ?_
  rw [mul_add]
  exact add_le_add (h.deriv i hi hia) (h'.deriv i hi hia)

public theorem Good.sum {ι : Type*} (s : Finset ι) {f : ι → Field d m} (h : ∀ k ∈ s, Good ε δ a Θ (f k) x)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Good ε δ a (s.card * Θ) (∑ k ∈ s, f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero (a := a) (x := x) (m := m) hε hδ le_rfl
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    have := (h b (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) hε
    refine this.mono hε hδ (le_of_eq ?_)
    push_cast
    ring

public theorem Good.of_jet (hs : ContDiffAt ℝ ∞ u x) {B : ℝ}
    (h : JetBound (ε • ContinuousLinearMap.id ℝ (Point d)) a {x} (fun _ => B) u) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hΘ : 0 ≤ Θ) (hB : B ≤ Θ * (ε / (ε + δ))) : Good ε δ a Θ u x := by
  have h1 : ε / (ε + δ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨hs, ((h.norm_apply rfl).trans hB).trans (mul_le_of_le_one_right hΘ h1), fun i _ hia => ?_⟩
  have := (JetBound.smul_id_iff.1 h) i hia x rfl
  rw [abs_of_pos hε] at this
  exact this.trans hB

public theorem Good.final (h : Good ε δ a Θ u x) (hε : 0 < ε) (hδ : 0 ≤ δ) :
    ‖u x‖ ≤ Θ ∧ ∀ i, 1 ≤ i → i ≤ a → (ε + δ) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i u x‖ ≤ Θ := by
  refine ⟨h.value, fun i hi hia => ?_⟩
  have h1 := h.deriv i hi hia
  have hpos : 0 < ε + δ := by linarith
  have hpow : ε ^ i = ε * ε ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hpos.le hε.le)
  have e1 : (ε + δ) / ε * (ε ^ i * ‖iteratedFDeriv ℝ i u x‖) =
      (ε + δ) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i u x‖ := by
    rw [hpow]
    field_simp
  have e2 : (ε + δ) / ε * (Θ * (ε / (ε + δ))) = Θ := by
    field_simp
  rwa [e1, e2] at h2

end BoundaryLayers.Residual
