/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Physical affine columns and the exact conormal discrepancy.
SZ16 L1750–1795, L2222–2269. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothFlux {A : Coeff d m} {S : Set (Point d)} (ho : IsOpen S)
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {v : Field d m} (hv : ContDiffOn ℝ ∞ v S) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux A v i) S := by
  apply contDiffOn_euclidean.2
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j v x β) S
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro β _
  exact (hA i j α β).contDiffOn.mul (contDiffOn_euclidean.1
    ((hv.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const :
      ContDiffOn ℝ ∞ (derivCoord j v) S) β)

private theorem smoothAtNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hs, hv⟩ := hu
  exact hv.contDiffAt (hU.mem_nhds (hs hx))

private theorem smoothSub {S : Set (Point d)} {u v : Field d m}
    (hu : SmoothNear S u) (hv : SmoothNear S v) : SmoothNear S (u - v) := by
  obtain ⟨U, hU, hs, hu⟩ := hu
  obtain ⟨V, hV, ht, hv⟩ := hv
  exact ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨hs hx, ht hx⟩,
    (hu.mono inter_subset_left).sub (hv.mono inter_subset_right)⟩

/-- The physical affine cell solves the homogeneous equation and has the
fast-cell flux at the physical point. SZ16 L2222–2235. -/
public theorem comparisonAffineFlux {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector A χ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (affineCell χ ε k β) ∧
      (∀ i, flux (oscillating A ε) (affineCell χ ε k β) i =
        fun x => flux A (fun y => affine k β y + χ k β y) i (ε⁻¹ • x)) ∧
      ∀ x, ellipticOp (oscillating A ε) (affineCell χ ε k β) x = 0 := by
  let v : Field d m := fun y => affine k β y + χ k β y
  have hv : ContDiff ℝ ∞ v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const).add (hχ k β).1
  have haff : affineCell χ ε k β = fun x => ε • v (ε⁻¹ • x) := by
    funext x
    simp [affineCell, v, affine, smul_add, smul_smul, hε.ne']
  have hvε : ContDiff ℝ ∞ (fun x => v (ε⁻¹ • x)) :=
    hv.comp (contDiff_id.const_smul ε⁻¹)
  have hscale i x : derivCoord i (affineCell χ ε k β) x = derivCoord i v (ε⁻¹ • x) := by
    have h' : derivCoord i (fun x => v (ε⁻¹ • x)) x = ε⁻¹ • derivCoord i v (ε⁻¹ • x) := by
      simpa [cellDerivs] using (CellRescale.proof d v hv ε 0 hε).2.1 [i] x
    rw [haff, derivCoord, fderiv_fun_const_smul (hvε.differentiable (by simp) x), smul_apply]
    change ε • derivCoord i (fun y => v (ε⁻¹ • y)) x = _
    rw [h', smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hf i : ContDiff ℝ ∞ (flux A v i) :=
    contDiffOn_univ.mp (smoothFlux isOpen_univ hA.2 hv.contDiffOn i)
  have hflux i : flux (oscillating A ε) (affineCell χ ε k β) i =
      fun x => flux A v i (ε⁻¹ • x) := by
    funext x
    simp only [flux, oscillating, hscale]
  refine ⟨haff ▸ hvε.const_smul ε, hflux, fun x => ?_⟩
  have hdiv i : derivCoord i (fun y => flux A v i (ε⁻¹ • y)) x =
      ε⁻¹ • derivCoord i (flux A v i) (ε⁻¹ • x) := by
    simpa [cellDerivs] using (CellRescale.proof d (flux A v i) (hf i) ε 0 hε).2.1 [i] x
  have hop : ellipticOp (oscillating A ε) (affineCell χ ε k β) x =
      ε⁻¹ • ellipticOp A v (ε⁻¹ • x) := by
    simp only [ellipticOp, hflux, hdiv, Finset.smul_sum, smul_neg]
  exact hop.trans (by rw [(hχ k β).2.2.2.2]; simp)

private theorem fluxSub {A : Coeff d m} {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    flux A (u - v) i x = flux A u i x - flux A v i x := by
  ext α
  simp only [flux, vec, PiLp.toLp_apply, derivCoord, fderiv_sub hu hv, sub_apply,
    PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem opSub {A : Coeff d m} {S : Set (Point d)}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {u v : Field d m} (hu : SmoothNear S u) (hv : SmoothNear S v) {x : Point d} (hx : x ∈ S) :
    ellipticOp A (u - v) x = ellipticOp A u x - ellipticOp A v x := by
  obtain ⟨U, hU, hs, hUu⟩ := hu
  obtain ⟨V, hV, ht, hVv⟩ := hv
  have hder (i : Fin d) : fderiv ℝ (flux A (u - v) i) x =
      fderiv ℝ (flux A u i) x - fderiv ℝ (flux A v i) x := by
    have he : flux A (u - v) i =ᶠ[𝓝 x] flux A u i - flux A v i := by
      filter_upwards [hU.mem_nhds (hs hx), hV.mem_nhds (ht hx)] with y hy hz
      exact fluxSub ((hUu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        ((hVv.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) i
    exact he.fderiv_eq.trans (fderiv_sub
      (((smoothFlux hU hA hUu i).contDiffAt (hU.mem_nhds (hs hx))).differentiableAt (by simp))
      (((smoothFlux hV hA hVv i).contDiffAt (hV.mem_nhds (ht hx))).differentiableAt (by simp)))
  simp only [ellipticOp, derivCoord, hder, sub_apply, Finset.sum_sub_distrib]
  abel

/-- The curved-minus-flat correction has the same homogeneous equation and its
conormal is the negative total flat flux defect. SZ16 L1813–1825 and L1949–1957. -/
public theorem comparisonColumn {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ U : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hU : IsBdryCorrector Ω .conormal A H χ ε U)
    (k : Fin d) (β : Fin m) (v : Field d m)
    (hv : SmoothNear (closure Ω.interior) v)
    (hveq : EqOn (ellipticOp (oscillating A ε) v) 0 Ω.interior) :
    let z := bdryRemainder χ U ε k β - v
    let Q := flatTotalDefect A H χ ε k β v
    SmoothNear (closure Ω.interior) z ∧
    EqOn (ellipticOp (oscillating A ε) z) 0 Ω.interior ∧
    (∀ y ∈ boundary Ω, conormal (oscillating A ε) (Ω.normal y) z y =
      -normalFlux Ω.normal Q y) ∧
    (∀ y ∈ boundary Ω, conormal (oscillating A ε) (Ω.normal y)
      (bdryRemainder χ U ε k β) y =
        -∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y)) := by
  dsimp only
  obtain ⟨ha, haf, hae⟩ := comparisonAffineFlux hA hχ hε k β
  let C := affineCell χ ε k β
  let Y := bdryRemainder χ U ε k β
  let Z := Y - v
  let K := closure Ω.interior
  have ha' : SmoothNear K C := ⟨univ, isOpen_univ, subset_univ _, ha.contDiffOn⟩
  have hY : SmoothNear K Y := smoothSub (hU k β).1 ha'
  have hZ : SmoothNear K Z := smoothSub hY hv
  have hAs i j α γ : ContDiff ℝ ∞ (fun x => oscillating A ε x i j α γ) :=
    (hA.2 i j α γ).comp (contDiff_id.const_smul _)
  have heY : EqOn (ellipticOp (oscillating A ε) Y) 0 Ω.interior := by
    intro x hx
    change ellipticOp (oscillating A ε) (U k β - C) x = 0
    rw [opSub hAs (hU k β).1 ha' (subset_closure hx), (hU k β).2.1 hx, hae x]
    simp
  have hYbc (y : Point d) (hy : y ∈ boundary Ω) :
      conormal (oscillating A ε) (Ω.normal y) Y y =
        -∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y) := by
    have hcl := frontier_subset_closure hy
    have hyU := (smoothAtNear (hU k β).1 hcl).differentiableAt (by simp)
    have hyC := (smoothAtNear ha' hcl).differentiableAt (by simp)
    have hb := (hU k β).2.2.1 y hy
    change conormal (oscillating A ε) (Ω.normal y) (U k β - C) y = _
    have hC (i : Fin d) : flux (oscillating A ε) C i y =
        flux A (fun z => affine k β z + χ k β z) i (ε⁻¹ • y) :=
      congrFun (haf i) y
    unfold conormal at *
    simp only [fluxSub hyU hyC, smul_sub, Finset.sum_sub_distrib, hb, hC, normalFlux,
      affineFlux, fluxRow, fluxDefect, vec, PiLp.toLp_apply]
    abel
  refine ⟨hZ, ?_, ?_, hYbc⟩
  · intro x hx
    change ellipticOp (oscillating A ε) (Y - v) x = 0
    rw [opSub hAs hY hv (subset_closure hx), heY hx, hveq hx]
    simp
  · intro y hy
    have hcl := frontier_subset_closure hy
    have hyY := (smoothAtNear hY hcl).differentiableAt (by simp)
    have hyv := (smoothAtNear hv hcl).differentiableAt (by simp)
    have hbc := hYbc y hy
    have hrow (i : Fin d) :
        fluxRow (flatTotalDefect A H χ ε k β v) i y =
          fluxDefect A H χ i k β (ε⁻¹ • y) + flux (oscillating A ε) v i y := by
      ext α
      rfl
    change conormal (oscillating A ε) (Ω.normal y) (Y - v) y = _
    unfold conormal at *
    simp only [fluxSub hyY hyv, smul_sub, Finset.sum_sub_distrib, hbc,
      normalFlux, hrow, smul_add, Finset.sum_add_distrib]
    abel

/-- The flat total defect is smooth on the closed half-space and divergence
free in the open half-space. SZ16 L1885–1900. -/
public theorem comparisonFlatDefect {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (k : Fin d) (β : Fin m) (v : Field d m) (D : Set (Point d))
    (hv : SmoothNear (closure D) v)
    (he : EqOn (ellipticOp (oscillating A ε) v) 0 D) :
    SmoothNear (closure D) (flatTotalDefect A H χ ε k β v) ∧
      EqOn (fluxDiv (flatTotalDefect A H χ ε k β v)) 0 D := by
  let Q := flatTotalDefect A H χ ε k β v
  let C := affineCell χ ε k β
  obtain ⟨ha, haf, hae⟩ := comparisonAffineFlux hA hχ hε k β
  obtain ⟨S, hS, hc, hs⟩ := hv
  have hAs i j α γ : ContDiff ℝ ∞ (fun x => oscillating A ε x i j α γ) :=
    (hA.2 i j α γ).comp (contDiff_id.const_smul _)
  have hcflux (i : Fin d) : ContDiffOn ℝ ∞ (flux (oscillating A ε) C i) S :=
    smoothFlux hS hAs ha.contDiffOn i
  have hvflux (i : Fin d) : ContDiffOn ℝ ∞ (flux (oscillating A ε) v i) S :=
    smoothFlux hS hAs hs i
  let c (i : Fin d) : Value m := vec (fun α => H i k α β)
  have hrow (i : Fin d) : fluxRow Q i = fun x =>
      flux (oscillating A ε) C i x - c i + flux (oscillating A ε) v i x := by
    funext x
    ext α
    have h := congrFun (haf i) x
    change flux (oscillating A ε) C i x = _ at h
    simp only [fluxRow, Q, flatTotalDefect, vec, PiLp.toLp_apply, PiLp.sub_apply,
      PiLp.add_apply, fluxDefect, c, h]
  refine ⟨⟨S, hS, hc, ?_⟩, ?_⟩
  · apply contDiffOn_euclidean.2
    rintro ⟨i, α⟩
    have hr : ContDiffOn ℝ ∞ (fluxRow Q i) S := by
      rw [hrow]
      exact ((hcflux i).sub contDiffOn_const).add (hvflux i)
    exact contDiffOn_euclidean.1 hr α
  · intro x hx
    have hd (i : Fin d) : DifferentiableAt ℝ (flux (oscillating A ε) C i) x :=
      ((hcflux i).contDiffAt (hS.mem_nhds (hc (subset_closure hx)))).differentiableAt (by simp)
    have hvd (i : Fin d) : DifferentiableAt ℝ (flux (oscillating A ε) v i) x :=
      ((hvflux i).contDiffAt (hS.mem_nhds (hc (subset_closure hx)))).differentiableAt (by simp)
    have hr (i : Fin d) : derivCoord i (fluxRow Q i) x =
        derivCoord i (flux (oscillating A ε) C i) x +
          derivCoord i (flux (oscillating A ε) v i) x := by
      rw [hrow, derivCoord]
      have hh := (((hd i).hasFDerivAt.sub_const (c i)).add (hvd i).hasFDerivAt).fderiv
      exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) hh
    have h : fluxDiv Q x = -(ellipticOp (oscillating A ε) C x) -
        ellipticOp (oscillating A ε) v x := by
      simp only [fluxDiv, hr, ellipticOp, Finset.sum_add_distrib, neg_neg, sub_neg_eq_add]
    change fluxDiv Q x = _
    rw [h, hae x, he hx]
    simp

/-- Finite families of periodic functions have a common bound, including
their first coordinate derivatives. SZ16 L1809–1810 and L2234–2235. -/
public theorem comparisonPeriodicBound {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ι → Point d → F) (hf : ∀ i, TorusSmooth (f i)) :
    ∃ B > 0, ∀ i x, ‖f i x‖ ≤ B ∧ ∀ j : Fin d, ‖derivCoord j (f i) x‖ ≤ B := by
  classical
  have h (i : ι) : ∃ B ≥ 0, CellJetBound 1 B (f i) := (TorusSmoothData.proof d _ (hf i)).2 1
  choose B hB hb using h
  let C := 1 + ∑ i, B i
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hB i)
  refine ⟨C, hC, fun i x => ?_⟩
  have hBi : B i ≤ C := (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  exact ⟨(hb i [] (by simp) x).trans hBi, fun j => (hb i [j] (by simp) x).trans hBi⟩

/-- The common coefficient and flux-potential bounds also control each total
flat flux row uniformly in the plane and microscopic scale. SZ16 L1786–1795
and L1860–1866. -/
public theorem comparisonUniformFlux {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hA : SmoothCoefficients A) (hΦ : HasFluxPotential A H χ Φ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ L > 0, (∀ x i j α β, |A x i j α β| ≤ L) ∧
      (∀ x i j k β, ‖Φ i j k β x‖ ≤ L) ∧ M ≤ L ∧
      ∀ (v : Field d m) (ε : ℝ) (k : Fin d) (β : Fin m) (x : Point d),
        ‖gradVec v x‖ ≤ M → ∀ i, ‖fluxRow (flatTotalDefect A H χ ε k β v) i x‖ ≤ L := by
  let a : (Fin d × Fin d × Fin m × Fin m) → Point d → ℝ :=
    fun i x => A x i.1 i.2.1 i.2.2.1 i.2.2.2
  have ha (i) : TorusSmooth (a i) :=
    ⟨hA.2 _ _ _ _, fun x z => congrArg (fun T => T i.1 i.2.1 i.2.2.1 i.2.2.2) (hA.1 x z)⟩
  obtain ⟨P, hP, hp⟩ := comparisonPeriodicBound a ha
  let f : (Fin d × Fin d × Fin d × Fin m) → Field d m :=
    fun i => Φ i.1 i.2.1 i.2.2.1 i.2.2.2
  have hf (i) : TorusSmooth (f i) := ⟨(hΦ.1 _ _ _ _).1, (hΦ.1 _ _ _ _).2.1⟩
  obtain ⟨C, hC, hc⟩ := comparisonPeriodicBound f hf
  let L := P + C + M + d * C + (m : ℝ) * d * m * P * M
  have hL : 0 < L := by dsimp [L]; positivity
  have hP' : P ≤ L := by dsimp [L]; nlinarith [mul_nonneg (Nat.cast_nonneg d) hC.le,
    show 0 ≤ (m : ℝ) * d * m * P * M by positivity]
  have hC' : C ≤ L := by dsimp [L]; nlinarith [mul_nonneg (Nat.cast_nonneg d) hC.le,
    show 0 ≤ (m : ℝ) * d * m * P * M by positivity]
  have ha' (x : Point d) (i j : Fin d) (α β : Fin m) : |A x i j α β| ≤ P :=
    (hp (i,j,α,β) x).1
  refine ⟨L, hL, fun x i j α β => (ha' x i j α β).trans hP',
    fun x i j k β => ((hc (i,j,k,β) x).1).trans hC', ?_, ?_⟩
  · dsimp [L]
    nlinarith [mul_nonneg (Nat.cast_nonneg d) hC.le,
      show 0 ≤ (m : ℝ) * d * m * P * M by positivity]
  intro v ε k β x hv i
  have hrow : fluxRow (flatTotalDefect A H χ ε k β v) i x =
      fluxDefect A H χ i k β (ε⁻¹ • x) + flux (oscillating A ε) v i x := by
    ext α
    rfl
  have hdef : ‖fluxDefect A H χ i k β (ε⁻¹ • x)‖ ≤ d * C := by
    rw [hΦ.2]
    calc
      _ ≤ ∑ j, ‖derivCoord j (Φ j i k β) (ε⁻¹ • x)‖ := norm_sum_le ..
      _ ≤ ∑ _j : Fin d, C := Finset.sum_le_sum fun j _ => (hc (j,i,k,β) _).2 j
      _ = _ := by simp
  have hflux : ‖flux (oscillating A ε) v i x‖ ≤ (m : ℝ) * d * m * P * M := by
    have hcoord (α : Fin m) : ‖flux (oscillating A ε) v i x α‖ ≤ d * m * P * M := by
      change ‖∑ j, ∑ γ, A (ε⁻¹ • x) i j α γ * derivCoord j v x γ‖ ≤ _
      calc
        _ ≤ ∑ j, ∑ γ, ‖A (ε⁻¹ • x) i j α γ * derivCoord j v x γ‖ :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => norm_sum_le ..)
        _ ≤ ∑ _j : Fin d, ∑ _γ : Fin m, P * M := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun γ _ => ?_
          rw [norm_mul]
          exact mul_le_mul (ha' _ _ _ _ _)
            ((PiLp.norm_apply_le (gradVec v x) (j,γ)).trans hv) (norm_nonneg _) hP.le
        _ = _ := by simp; ring
    -- Sum the norms of the coordinate components.
    have hsum : ‖flux (oscillating A ε) v i x‖ ≤ ∑ α : Fin m, ‖flux (oscillating A ε) v i x α‖ := by
      let z := flux (oscillating A ε) v i x
      have hz : ∑ α : Fin m, z α • basis α = z := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
          (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr z
      change ‖z‖ ≤ _
      nth_rw 1 [← hz]
      exact (norm_sum_le ..).trans_eq (by
        apply Finset.sum_congr rfl
        intro α _
        simp [norm_smul, basis, z])
    exact hsum.trans (by
      calc
        _ ≤ ∑ _α : Fin m, (d : ℝ) * m * P * M := Finset.sum_le_sum fun α _ => hcoord α
        _ = _ := by simp; ring)
  rw [hrow]
  exact (norm_add_le _ _).trans ((add_le_add hdef hflux).trans (by dsimp [L]; linarith))

end BoundaryLayers
