/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.StageInterior.Basic

/-! The single steps of the proof of Proposition 7.1 for the interior functions of one order: the lengths, the
source of the homogenized problem, the local estimate for `v_j` (Step 5) and the products (Step 6). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.StageInterior

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {χ : Corrector d m}
  {f g : TwoScale d m} {ε q : ℝ} {J j : ℕ} {P : Patches d} {E : Fields d m P}

/-! ## Smoothness -/

public theorem smoothNear_mono {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {S S' : Set V} {u : V → W} (h : SmoothNear S u) (hS : S' ⊆ S) : SmoothNear S' u := by
  obtain ⟨U, hU, hSU, hc⟩ := h
  exact ⟨U, hU, hS.trans hSU, hc⟩

/-! ## The lengths -/

public theorem scale_le_sq {T : ℝ} (hq : 0 < q) (hT : T ≤ q⁻¹) : q ^ 3 * T ≤ q ^ 2 := by
  have h := mul_le_mul_of_nonneg_left hT (pow_nonneg hq.le 3)
  refine h.trans_eq ?_
  field_simp

public theorem length_lower (hq : 0 < q) (hT : ∀ β, 1 ≤ P.scale β) {x : Point d} {s : ℝ}
    (h : IsLength Ω q P j x s) : q ^ 3 ≤ s := by
  rcases h with rfl | ⟨β, -, rfl, -⟩
  · exact le_add_of_nonneg_right Metric.infDist_nonneg
  · exact le_mul_of_one_le_right (pow_nonneg hq.le 3) (hT β)

public theorem length_upper (hq : 0 < q) (hq1 : q ≤ 1) (hT : ∀ β, P.scale β ≤ q⁻¹) {x : Point d} {s D : ℝ}
    (hD : 0 ≤ D) (hx : Ω.dist x ≤ D) (h : IsLength Ω q P j x s) : s ≤ 1 + D := by
  rcases h with rfl | ⟨β, -, rfl, -⟩
  · have : q ^ 3 ≤ 1 := pow_le_one₀ hq.le hq1
    linarith
  · have h1 := scale_le_sq hq (hT β)
    have : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
    linarith

public theorem length_pred {x : Point d} {s : ℝ} (h : IsLength Ω q P j x s) : IsLength Ω q P (j - 1) x s := by
  rcases h with h | ⟨β, hβ, hs, p, hp, hxp⟩
  · exact Or.inl h
  refine Or.inr ⟨β, by omega, hs, p, hp, hxp.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg q)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

/-- Points near `x` have a length of order `j - 1` which is not much smaller than a length of order `j` at `x`. -/
public theorem length_nbhd (hq : 0 < q) (hT : ∀ β, P.scale β ≤ q⁻¹) (hj : 1 ≤ j) {x y : Point d} {s γ : ℝ}
    (hγj : γ ≤ (2 ^ (j + 2))⁻¹) (h : IsLength Ω q P j x s) (hs : 0 ≤ s)
    (hy : Dist.dist y x < γ * s) : ∃ s', s / 2 ≤ s' ∧ IsLength Ω q P (j - 1) y s' := by
  have hγ2 : γ ≤ 1 / 2 := by
    refine hγj.trans ?_
    rw [one_div]
    exact inv_anti₀ two_pos (le_self_pow₀ one_le_two (by omega))
  rcases h with h | ⟨β, hβ, hsβ, p, hp, hxp⟩
  · refine ⟨q ^ 3 + Ω.dist y, ?_, Or.inl rfl⟩
    have h1 : Ω.dist x ≤ Ω.dist y + Dist.dist x y := Metric.infDist_le_infDist_add_dist
    rw [_root_.dist_comm] at h1
    have h2 : γ * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hγ2 hs
    linarith
  · refine ⟨s, by linarith, ?_⟩
    refine Or.inr ⟨β, by omega, hsβ, p, hp, ?_⟩
    have h1 : s ≤ q ^ 2 := hsβ ▸ scale_le_sq hq (hT β)
    have h2 : γ * s ≤ (2 ^ (j + 2))⁻¹ * q ^ 2 := mul_le_mul hγj h1 hs (by positivity)
    have e : ((2 : ℝ) ^ (j - 1 + 2))⁻¹ = (2 ^ (j + 2))⁻¹ + (2 ^ (j + 2))⁻¹ := by
      have : j + 2 = (j - 1 + 2) + 1 := by omega
      rw [this, pow_succ, mul_inv]
      ring
    rw [e, add_mul]
    exact (dist_triangle y x p).trans (add_le_add (hy.le.trans h2) hxp)

/-! ## The cell function of order zero -/

/-- At order zero the cell function and its flux vanish on the closed domain, with all derivatives. -/
public theorem cell_zero_jet {ell : ℝ} (hd : 0 < d) (hEl : Elliptic ell A) (hA : SmoothCoefficients A)
    (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : V →L[ℝ] Point d × Point d) (r : ℕ) {x : Point d} (hx : x ∈ closure Ω.interior) :
    JetBound L r ({x} ×ˢ univ) (fun _ => 0) (E.c 0) ∧
      ∀ i, JetBound L r ({x} ×ˢ univ) (fun _ => 0) (E.Pc 0 i) := by
  have hs := hE.cell_smooth 0 (Nat.zero_le J)
  have hsm : SmoothNear (Stages.closedSet Ω) (E.c 0) := hs.1
  have hc : ∀ z ∈ Stages.closedSet Ω, ContDiffAt ℝ ∞ (E.c 0) z := fun z hz =>
    Stages.smoothNear_contDiffAt hsm hz
  have hfast : ∀ x ∈ closure Ω.interior, ∀ k y,
      fastD k (E.c 0) (x, y) = derivCoord k (fun y => E.c 0 (x, y)) y := by
    intro x hx k y
    have h1 := ((hc (x, y) ⟨hx, mem_univ _⟩).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    change fderiv ℝ (E.c 0) (x, y) (0, BoundaryLayers.basis k) = fderiv ℝ (fun y => E.c 0 (x, y)) y _
    rw [(show HasFDerivAt (fun y => E.c 0 (x, y)) _ y from h1).fderiv]
    rfl
  have hPc : ∀ x ∈ closure Ω.interior, ∀ i,
      (fun y => E.Pc 0 i (x, y)) = flux A (fun y => E.c 0 (x, y)) i := by
    intro x hx i
    funext y
    rw [hE.cell_flux 0 (Nat.zero_le J) (x, y) i]
    have h0 : ∀ k, slowD k (E.K 0) (x, y) = 0 := by
      intro k
      rw [hE.cell_start]
      change fderiv ℝ (fun _ : Point d × Point d => (0 : Value m)) (x, y) _ = 0
      rw [fderiv_fun_const]
      rfl
    simp only [h0, zero_add, hfast x hx]
    rfl
  have hzero : ∀ x ∈ closure Ω.interior, (fun y => E.c 0 (x, y)) = 0 := by
    intro x hx
    have hw : ContDiff ℝ ∞ fun y => E.c 0 (x, y) := contDiff_iff_contDiffAt.2 fun y =>
      (hc (x, y) ⟨hx, mem_univ _⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
    refine cell_unique hd hEl hA hχ hw (hs.2 x hx).1 (hs.2 x hx).2 fun y => ?_
    have heq := hE.cell_equation 0 (Nat.zero_le J) x hx y
    have hprev : ∀ i, slowD i (previous 0 E.F 0 i) (x, y) = 0 := by
      intro i
      have : previous 0 E.F 0 = 0 := ite_eq_left le_rfl
      rw [this]
      change fderiv ℝ (fun _ : Point d × Point d => (0 : Value m)) (x, y) _ = 0
      rw [fderiv_fun_const]
      rfl
    simp only [hprev, Finset.sum_const_zero, zero_ne_one, ite_false, add_zero, smul_zero] at heq
    have hfl : ∀ i, fastD i (E.Pc 0 i) (x, y) =
        derivCoord i (flux A (fun y => E.c 0 (x, y)) i) y := by
      intro i
      have hdP : DifferentiableAt ℝ (E.Pc 0 i) (x, y) :=
        (Stages.smoothNear_contDiffAt (Stages.smoothNear_Pc hA hχ hE (Nat.zero_le J) i)
          (z := (x, y)) ⟨hx, mem_univ _⟩).differentiableAt (by simp)
      have h1 := hdP.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
      rw [← hPc x hx i]
      change fderiv ℝ (E.Pc 0 i) (x, y) (0, BoundaryLayers.basis i) =
        fderiv ℝ (fun y => E.Pc 0 i (x, y)) y _
      rw [(show HasFDerivAt (fun y => E.Pc 0 i (x, y)) _ y from h1).fderiv]
      rfl
    unfold ellipticOp
    rw [neg_eq_zero]
    simpa only [hfl] using heq
  have hcz : EqOn (fun _ => 0) (E.c 0) (Stages.closedSet Ω) := by
    rintro ⟨a, y⟩ ⟨ha, -⟩
    exact (congrFun (hzero a ha) y).symm
  have hPz : ∀ i, EqOn (fun _ => 0) (E.Pc 0 i) (Stages.closedSet Ω) := by
    rintro i ⟨a, y⟩ ⟨ha, -⟩
    have h := congrFun (hPc a ha i) y
    rw [h, hzero a ha]
    unfold flux derivCoord
    ext α
    simp [vec]
  have hint : Stages.closedSet Ω ⊆ closure (interior (Stages.closedSet Ω)) := by
    have h1 : Ω.interior ×ˢ (univ : Set (Point d)) ⊆ interior (Stages.closedSet Ω) :=
      interior_maximal (prod_mono subset_closure Subset.rfl) ((Collar.isOpen_domain Ω).prod isOpen_univ)
    refine Subset.trans ?_ (closure_mono h1)
    rw [closure_prod_eq, closure_univ]
    exact Subset.rfl
  have hsub : ({x} : Set (Point d)) ×ˢ (univ : Set (Point d)) ⊆ Stages.closedSet Ω :=
    prod_mono (singleton_subset_iff.2 hx) Subset.rfl
  have key : ∀ u : TwoScale d m, SmoothNear (Stages.closedSet Ω) u → EqOn (fun _ => 0) u (Stages.closedSet Ω) →
      JetBound L r ({x} ×ˢ univ) (fun _ => 0) u := by
    intro u su hu
    have h0 : JetBound L r (Stages.closedSet Ω) (fun _ => 0) (fun _ : Point d × Point d => (0 : Value m)) :=
      JetBound.zero fun _ _ => le_rfl
    exact (h0.congr_closure (Stages.smoothNear_of_contDiff contDiff_const) su hu hint).mono_set hsub
  exact ⟨key _ hsm hcz, fun i => key _ (Stages.smoothNear_Pc hA hχ hE (Nat.zero_le J) i) (hPz i)⟩

/-! ## The source of the homogenized problem -/

/-- The source of the problem for `v_j`, written as the operator applied to `v_j`, is smooth up to the boundary. -/
public theorem source_smooth {S : Set (Point d)} (H : Tensor d m) {v : Field d m} (hv : SmoothNear S v) :
    SmoothNear S (ellipticOp (fun _ => H) v) := by
  have hfl : ∀ i, SmoothNear S (flux (fun _ => H) v i) := fun i =>
    Stages.smoothNear_act (A := fun _ => H) (G := fun k => derivCoord k v)
      (fun _ _ _ _ => Stages.smoothNear_of_contDiff contDiff_const)
      (fun k => hv.fderiv_apply (BoundaryLayers.basis k)) i
  have h := (SmoothNear.finset_sum Finset.univ fun i _ =>
    (hfl i).fderiv_apply (BoundaryLayers.basis i)).clm_comp (-ContinuousLinearMap.id ℝ (Value m))
  exact h

private theorem source_flux (H : Tensor d m) {v : Field d m} {x : Point d} (hv : ContDiffAt ℝ ∞ v x) (k : Fin d) :
    ContDiffAt ℝ ∞ (flux (fun _ => H) v k) x := by
  have h : ∀ l β, ContDiffAt ℝ ∞ (fun x => derivCoord l v x β) x := fun l β =>
    (contDiffAt_piLp 2).1 ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) β
  refine (contDiffAt_piLp 2).2 fun α => ?_
  change ContDiffAt ℝ ∞ (fun x => ∑ l, ∑ β, H k l α β * derivCoord l v x β) x
  exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun β _ => contDiffAt_const.mul (h l β)

private theorem norm_iteratedFDeriv_derivCoord_le {u : Field d m} {y : Point d} {i : ℕ}
    (hu : ContDiffAt ℝ ∞ u y) (k : Fin d) :
    ‖iteratedFDeriv ℝ i (derivCoord k u) y‖ ≤ ‖iteratedFDeriv ℝ (i + 1) u y‖ := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ u) y := hu.fderiv_right (by simp)
  have h2 := norm_iteratedFDeriv_clm_apply_const (c := (BoundaryLayers.basis k : Point d)) (n := i) h1
    (mod_cast le_top)
  rw [← norm_iteratedFDeriv_fderiv]
  refine h2.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  simp [BoundaryLayers.basis]

public theorem source_bound (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hE : IsExpansion col A χ f g ε J P E) (hf : SmoothDatum f) (hj : j ≤ J) {y : Point d} (hy : y ∈ Ω.interior)
    (i : ℕ) {Bp N : ℝ} (hPc : ∀ k z, ‖iteratedFDeriv ℝ (i + 1) (fun x => E.Pc j k (x, z)) y‖ ≤ Bp)
    (hN : j = 0 → ∀ z, ‖iteratedFDeriv ℝ i (fun x => f (x, z)) y‖ ≤ N) :
    ‖iteratedFDeriv ℝ i (ellipticOp (fun _ => effective A χ) (E.v j)) y‖ ≤
      d * Bp + if j = 0 then N else 0 := by
  have hO := Collar.isOpen_domain Ω
  set a : Fin d → Field d m := fun k x => average fun z => E.Pc j k (x, z) with ha
  set b : Field d m := fun x => average fun z => f (x, z) with hb
  have hPU : ∀ k, ∃ U : Set (Point d × Point d), IsOpen U ∧ (∀ x ∈ Ω.interior, ∀ z, (x, z) ∈ U) ∧
      ContDiffOn ℝ ∞ (E.Pc j k) U := by
    intro k
    obtain ⟨U, hU, hSU, h⟩ := Stages.smoothNear_Pc hA hχ hE hj k
    exact ⟨U, hU, fun x hx z => hSU ⟨subset_closure hx, mem_univ _⟩, h⟩
  have hasm : ∀ k, ContDiffOn ℝ ∞ (a k) Ω.interior := by
    intro k
    obtain ⟨U, hU, hOU, h⟩ := hPU k
    exact contDiffOn_average hU h hO hOU
  have hbsm : ContDiffOn ℝ ∞ b Ω.interior :=
    contDiffOn_average isOpen_univ hf.1.contDiffOn hO fun _ _ _ => mem_univ _
  have hv : ∀ x ∈ Ω.interior, ContDiffAt ℝ ∞ (E.v j) x := fun x hx =>
    Stages.smoothNear_contDiffAt (hE.bulk_smooth j hj) (subset_closure hx)
  have hsrc : ∀ x ∈ Ω.interior, ellipticOp (fun _ => effective A χ) (E.v j) x =
      (∑ k, derivCoord k (a k) x) + if j = 0 then b x else 0 := by
    intro x hx
    have heq := hE.bulk_equation j hj x hx
    have hsplit : ∀ k, derivCoord k (fun x => act (effective A χ) (fun l => derivCoord l (E.v j) x) k +
          average fun z => E.Pc j k (x, z)) x =
        derivCoord k (flux (fun _ => effective A χ) (E.v j) k) x + derivCoord k (a k) x := by
      intro k
      have h1 : DifferentiableAt ℝ (flux (fun _ => effective A χ) (E.v j) k) x := by
        have h := source_flux (effective A χ) (hv x hx) k
        exact h.differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (a k) x :=
        ((hasm k).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun x => flux (fun _ => effective A χ) (E.v j) k x + a k x) x _ = _
      rw [fderiv_fun_add h1 h2]
      rfl
    simp only [hsplit, Finset.sum_add_distrib, neg_add] at heq
    change -∑ k, derivCoord k (flux (fun _ => effective A χ) (E.v j) k) x = _
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at heq
    rw [heq, add_comm]
  have hev : ellipticOp (fun _ => effective A χ) (E.v j) =ᶠ[𝓝 y] fun x =>
      (∑ k, derivCoord k (a k) x) + if j = 0 then b x else 0 :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hy) hsrc
  rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
  have hle : (i : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have hak : ∀ k, ContDiffAt ℝ ∞ (a k) y := fun k => (hasm k).contDiffAt (hO.mem_nhds hy)
  have hdk : ∀ k, ContDiffAt ℝ i (derivCoord k (a k)) y := fun k =>
    (((hak k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).of_le hle
  have hsum : ‖iteratedFDeriv ℝ i (fun x => ∑ k, derivCoord k (a k) x) y‖ ≤ d * Bp := by
    rw [iteratedFDeriv_fun_sum_apply fun k _ => hdk k]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ Bp fun k _ => ?_).trans_eq
      (by simp))
    refine (norm_iteratedFDeriv_derivCoord_le (hak k) k).trans ?_
    obtain ⟨U, hU, hOU, h⟩ := hPU k
    exact norm_iteratedFDeriv_average_le hU h hO hOU hy (i + 1) (hPc k)
  have hsumc : ContDiffAt ℝ i (fun x => ∑ k, derivCoord k (a k) x) y :=
    ContDiffAt.sum fun k _ => hdk k
  split
  · rename_i h0
    have hbi : ContDiffAt ℝ i b y := (hbsm.contDiffAt (hO.mem_nhds hy)).of_le hle
    rw [fun_iteratedFDeriv_add_apply hsumc hbi]
    refine (norm_add_le _ _).trans (add_le_add hsum ?_)
    exact norm_iteratedFDeriv_average_le isOpen_univ hf.1.contDiffOn hO (fun _ _ _ => mem_univ _) hy i (hN h0)
  · simp only [add_zero]
    exact hsum

end BoundaryLayers.StageInterior
