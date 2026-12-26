/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import all BoundaryLayers.Proofs.Lift.EnergyCore.NormalTests

/-! Distributional projected curl and divergence, SZ16 L983–1011. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def projAxis (n : Point d) (i : Fin d) : Cyl d :=
  (project n (basis i), 0)

private def gradientAxis (n : Point d) (i : Fin d) : Cyl d :=
  (project n (basis i), -n i)

private abbrev depthAxis (d : ℕ) : Cyl d := (0, 1)

private theorem gradientAxis_eq (n : Point d) (i : Fin d) :
    gradientAxis n i = projAxis n i - n i • depthAxis d := by
  apply Prod.ext <;> simp [gradientAxis, projAxis]

private theorem gradientAxis_normal (n : Point d) (hn : ‖n‖ = 1) :
    ∑ i, n i • gradientAxis n i = -(depthAxis d) := by
  have hn' : ∑ i, n i * n i = 1 := by
    simpa [pow_two, hn] using (EuclideanSpace.real_norm_sq_eq n).symm
  have hsum : ∑ i, n i • basis i = n := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
  have hproj (i : Fin d) : project n (basis i) = basis i - n i • n := by
    simp [project, basis, EuclideanSpace.inner_single_right]
  rw [show -(depthAxis d) = ((0 : Point d), (-1 : ℝ)) by simp]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ i, n i • gradientAxis n i) = 0
    rw [map_sum]
    change ∑ i, n i • project n (basis i) = _
    simp only [hproj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, hn',
      one_smul, sub_self]
  · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ i, n i • gradientAxis n i) = -1
    rw [map_sum]
    change ∑ i, n i * (-n i) = _
    simp only [mul_neg, Finset.sum_neg_distrib, hn']

private theorem distDeriv_sub_dir (v w : Cyl d) (u : CylinderDist d) :
    distDeriv (v - w) u = distDeriv v u - distDeriv w u :=
  map_sub (distDirection u) _ _

private theorem distDeriv_sum (v : Cyl d) {ι : Type*} (s : Finset ι) (u : ι → CylinderDist d) :
    distDeriv v (∑ p ∈ s, u p) = ∑ p ∈ s, distDeriv v (u p) :=
  map_sum (distDerivL v) _ _

private theorem distDeriv_smul (v : Cyl d) (c : ℝ) (u : CylinderDist d) :
    distDeriv v (c • u) = c • distDeriv v u :=
  map_smul (distDerivL v) _ _

private theorem grad_coord (n : Point d) {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) (p : Fin d × Fin m) {z : Cyl d} (hz : z ∈ cylinder d) :
    liftStack (fun i => liftDeriv n i v) z p =
      fderiv ℝ (fun y => v y p.2) z (gradientAxis n p.1) := by
  obtain ⟨U, hU, hc, h⟩ := hv
  have hd := (h.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hc hz))
  let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) p.2
  change fderiv ℝ v z (gradientAxis n p.1) p.2 = fderiv ℝ (L ∘ v) z _
  rw [(L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  rfl

private def distEvalCLM (p : Fin d × Fin m) (f : Test d) : LiftLp d m →L[ℝ] ℝ :=
  (innerSL ℝ (testLp d f)).comp (coordLp p)

private theorem distEvalCLM_apply (p : Fin d × Fin m) (f : Test d) (W : LiftLp d m) :
    distEvalCLM p f W = fluxDist W p f := by
  change inner ℝ (testLp d f) (coordLp p W) = inner ℝ (coordLp p W) (testLp d f)
  exact real_inner_comm _ _

private theorem projectedCurl {bc : BoundaryCondition} {n : Point d} {W : LiftLp d m}
    (hW : W ∈ liftEnergySpace bc n) (i j : Fin d) (α : Fin m) :
    distDeriv (gradientAxis n i) (fluxDist W (j, α)) =
      distDeriv (gradientAxis n j) (fluxDist W (i, α)) := by
  ext f
  let L := distEvalCLM (j, α) (testDeriv (gradientAxis n i) f) -
    distEvalCLM (i, α) (testDeriv (gradientAxis n j) f)
  let S : Set (LiftLp d m) := {w | ∃ v : LiftFunction d m, LiftTest bc v ∧
    ∃ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
      w = h.toLp (liftStack (fun i => liftDeriv n i v))}
  have hL : Submodule.span ℝ S ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, h, rfl⟩
    let V := h.toLp _
    let a := fun z => v z α
    have ha : SmoothNear (cylinder d) a := by
      obtain ⟨U, hU, hc, h'⟩ := hv.1
      exact ⟨U, hU, hc, (PiLp.proj 2 (fun _ : Fin m => ℝ) α : Value m →L[ℝ] ℝ).contDiff.comp_contDiffOn h'⟩
    have hp : ∀ t ≥ 0, Periodic (fun x => a (x,t)) :=
      fun t ht x k => congrArg (fun u : Value m => u α) (hv.2.1 t ht x k)
    have he (k : Fin d) (g : Test d) : fluxDist V (k, α) g =
        ∫ z, fderiv ℝ a z (gradientAxis n k) * g.val z ∂cylinderMeasure d := by
      rw [fluxDist_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp, ae_depthInterior d] with z hz ht
      change V z (k, α) * g.val z = _
      rw [hz, grad_coord n hv.1 (k,α) (show 0 ≤ z.2 from (show 0 < z.2 from ht).le)]
    change L V = 0
    change distEvalCLM (j,α) (testDeriv (gradientAxis n i) f) V -
      distEvalCLM (i,α) (testDeriv (gradientAxis n j) f) V = 0
    rw [distEvalCLM_apply, distEvalCLM_apply, he, he,
      smoothScalar_ibp ha hp, smoothScalar_ibp ha hp,
      testDeriv_comm (gradientAxis n j) (gradientAxis n i), sub_self]
  have hclosed : IsClosed ((LinearMap.ker L.toLinearMap : Submodule ℝ (LiftLp d m)) : Set (LiftLp d m)) :=
    isClosed_singleton.preimage L.continuous
  have hw := Submodule.topologicalClosure_minimal (Submodule.span ℝ S) hL hclosed hW
  have h0 : L W = 0 := hw
  change distEvalCLM (j,α) (testDeriv (gradientAxis n i) f) W -
    distEvalCLM (i,α) (testDeriv (gradientAxis n j) f) W = 0 at h0
  rw [distEvalCLM_apply, distEvalCLM_apply, sub_eq_zero] at h0
  exact congrArg Neg.neg h0

private theorem projectedDivergence {A : Coeff d m} {M : ℝ} (hs : SmoothCoefficients A)
    (hm : 0 ≤ M) (hb : CoefficientBound 0 M A) {bc : BoundaryCondition} {n : Point d}
    {F W : LiftLp d m} (hW : LiftEnergyEq bc A n F W) (α : Fin m) :
    ∑ i, distDeriv (gradientAxis n i)
      (fluxDist (coefficientOnLp hs hm hb n W - F) (i,α)) = 0 := by
  ext f
  let L : ℝ →L[ℝ] Value m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single α 1)
  let v : LiftFunction d m := L ∘ f.val
  have hv : SmoothNear (cylinder d) v :=
    ⟨univ, isOpen_univ, subset_univ _, (L.contDiff.comp f.property.1).contDiffOn⟩
  obtain ⟨a, b, ha, hsupport⟩ := f.property.2.2
  have h0 := projectedDivergence_test hs hm hb hW hv
    (fun t _ x k => congrArg L (f.property.2.1 t x k)) ha
    (fun x t ht => by change L (f.val (x,t)) = 0; rw [hsupport _ ht, map_zero])
  let Q := coefficientOnLp hs hm hb n W - F
  have hpoint (z : Cyl d) : inner ℝ (Q z) (liftStack (fun i => liftDeriv n i v) z) =
      ∑ i : Fin d, Q z (i,α) * (testDeriv (gradientAxis n i) f).val z := by
    have hd : fderiv ℝ v z = L.comp (fderiv ℝ f.val z) :=
      (L.hasFDerivAt.comp z (f.property.1.differentiable (by simp) z).hasFDerivAt).fderiv
    simp only [liftStack, liftDeriv, vec, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fintype.sum_prod_type, hd]
    apply Finset.sum_congr rfl
    intro i _
    have hl (j : Fin m) : L (fderiv ℝ f.val z (gradientAxis n i)) j =
        if j = α then (testDeriv (gradientAxis n i) f).val z else 0 := by
      by_cases hj : j = α <;> simp [L, hj, EuclideanSpace.single, gradientAxis, testDeriv]
    simp only [ContinuousLinearMap.comp_apply]
    change ∑ j, L (fderiv ℝ f.val z (gradientAxis n i)) j * Q z (i,j) = _
    simp_rw [hl, ite_mul, zero_mul]
    simp [mul_comm]
  have hi (i : Fin d) : Integrable (fun z => Q z (i,α) *
      (testDeriv (gradientAxis n i) f).val z) (cylinderMeasure d) := by
    let g := testDeriv (gradientAxis n i) f
    apply (L2.integrable_inner (𝕜 := ℝ) (coordLp (i,α) Q) (testLp d g)).congr
    filter_upwards [coordLp_ae (i,α) Q, (interiorTest_memLp g.property).coeFn_toLp] with z hq hg
    change inner ℝ (coordLp (i,α) Q z) ((interiorTest_memLp g.property).toLp g.val z) = _
    rw [hq, hg, real_inner_comm]
    rfl
  change (∫ z, inner ℝ (Q z) (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d) = 0 at h0
  simp_rw [hpoint] at h0
  rw [integral_finsetSum _ (fun i _ => hi i)] at h0
  simp only [LinearMap.sum_apply, LinearMap.zero_apply, distDeriv, LinearMap.neg_apply,
    LinearMap.comp_apply, fluxDist_apply]
  change (∑ i : Fin d, -(∫ z, Q z (i,α) * (testDeriv (gradientAxis n i) f).val z ∂cylinderMeasure d)) = 0
  rw [Finset.sum_neg_distrib, h0, neg_zero]

private def normalDist (n : Point d) (U : Fin d × Fin m → CylinderDist d) (α : Fin m) :
    CylinderDist d := ∑ j, n j • U (j,α)

private def CurlEq (n : Point d) (U : Fin d × Fin m → CylinderDist d) : Prop :=
  ∀ i j α, distDeriv (gradientAxis n i) (U (j,α)) =
    distDeriv (gradientAxis n j) (U (i,α))

private def DivEq (n : Point d) (U : Fin d × Fin m → CylinderDist d) : Prop :=
  ∀ α, ∑ i, distDeriv (gradientAxis n i) (U (i,α)) = 0

private theorem curl_depth (n : Point d) (hn : ‖n‖ = 1)
    {U : Fin d × Fin m → CylinderDist d} (h : CurlEq n U) (i : Fin d) (α : Fin m) :
    distDeriv (depthAxis d) (U (i,α)) =
      -distDeriv (projAxis n i) (normalDist n U α) +
        n i • distDeriv (depthAxis d) (normalDist n U α) := by
  have he (v : Cyl d) : distDeriv v (normalDist n U α) =
      ∑ j, n j • distDeriv v (U (j,α)) := by
    simp only [normalDist, distDeriv_sum, distDeriv_smul]
  have h1 : distDeriv (gradientAxis n i) (normalDist n U α) =
      distDeriv (-(depthAxis d)) (U (i,α)) := by
    rw [he, ← gradientAxis_normal n hn]
    change ∑ j, n j • distDeriv (gradientAxis n i) (U (j,α)) =
      distDirection (U (i,α)) (∑ j, n j • gradientAxis n j)
    rw [map_sum]
    simp only [map_smul, distDirection, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun j _ => congrArg (n j • ·) (h i j α)
  rw [gradientAxis_eq, distDeriv_sub_dir, distDeriv_smul_dir] at h1
  have hneg : distDeriv (-(depthAxis d)) (U (i,α)) =
      -distDeriv (depthAxis d) (U (i,α)) := map_neg (distDirection _) _
  rw [hneg] at h1
  rw [← neg_inj, ← h1]
  abel

private theorem div_depth (n : Point d) {U : Fin d × Fin m → CylinderDist d}
    (h : DivEq n U) (α : Fin m) :
    distDeriv (depthAxis d) (normalDist n U α) = ∑ i, distDeriv (projAxis n i) (U (i,α)) := by
  have h0 := h α
  simp_rw [gradientAxis_eq, distDeriv_sub_dir, distDeriv_smul_dir] at h0
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
  simpa only [normalDist, distDeriv_sum, distDeriv_smul] using h0.symm

private theorem curl_deriv (n : Point d) {U : Fin d × Fin m → CylinderDist d}
    (h : CurlEq n U) (a : Cyl d) :
    CurlEq n (fun p => distDeriv a (U p)) := by
  intro i j α
  rw [distDeriv_comm (gradientAxis n i), h i j α, distDeriv_comm a (gradientAxis n j)]

private theorem div_deriv (n : Point d) {U : Fin d × Fin m → CylinderDist d}
    (h : DivEq n U) (a : Cyl d) :
    DivEq n (fun p => distDeriv a (U p)) := by
  intro α
  simp_rw [distDeriv_comm (gradientAxis n _) a]
  rw [← distDeriv_sum, h α]
  exact map_zero (distDerivL a)

private def distWord (w : List (Option (Fin d))) (u : CylinderDist d) : CylinderDist d :=
  match w with
  | [] => u
  | i :: w => distDeriv (liftAxis i) (distWord w u)

private theorem distWord_curl (n : Point d) {U : Fin d × Fin m → CylinderDist d}
    (h : CurlEq n U) (w : List (Option (Fin d))) :
    CurlEq n (fun p => distWord w (U p)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact curl_deriv n ih (liftAxis i)

private theorem distWord_div (n : Point d) {U : Fin d × Fin m → CylinderDist d}
    (h : DivEq n U) (w : List (Option (Fin d))) :
    DivEq n (fun p => distWord w (U p)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact div_deriv n ih (liftAxis i)

private def entryScalar (A : Coeff d m) (hs : SmoothCoefficients A) (n : Point d)
    (p q : Fin d × Fin m) : PhaseScalar d :=
  ⟨fun z => A (z.1 - z.2 • n) p.1 q.1 p.2 q.2,
    (hs.2 p.1 q.1 p.2 q.2).comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const)),
    fun t x k => by
      change A (x + lattice k - t • n) p.1 q.1 p.2 q.2 = A (x - t • n) p.1 q.1 p.2 q.2
      rw [show x + lattice k - t • n = x - t • n + lattice k by abel, hs.1]⟩

private def matrixActDist {ι κ : Type*} [Fintype κ]
    (C : ι → κ → PhaseScalar d) (U : κ → CylinderDist d) (p : ι) : CylinderDist d :=
  ∑ q, C p q • U q

private theorem coefficientDist {A : Coeff d m} {M : ℝ} (hs : SmoothCoefficients A)
    (hm : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) (W : LiftLp d m) :
    fluxDist (coefficientOnLp hs hm hb n W) =
      matrixActDist (entryScalar A hs n) (fluxDist W) := by
  funext p
  ext f
  rw [fluxDist_apply]
  have h1 := coefficientOnLp_ae hs hm hb n W
  have heq : (fun z => coefficientOnLp hs hm hb n W z p * f.val z) =ᵐ[cylinderMeasure d]
      fun z => ∑ q : Fin d × Fin m, W z q * ((entryScalar A hs n p q).val z * f.val z) := by
    filter_upwards [h1] with z hz
    change coefficientOnLp hs hm hb n W z p * f.val z = _
    rw [hz]
    simp only [liftAct, actOnGradient, vec, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro β _
    change A (z.1 - z.2 • n) p.1 j p.2 β * W z (j,β) * f.val z =
      W z (j,β) * (A (z.1 - z.2 • n) p.1 j p.2 β * f.val z)
    ring
  have hi (q : Fin d × Fin m) : Integrable (fun z => W z q *
      ((entryScalar A hs n p q).val z * f.val z)) (cylinderMeasure d) := by
    let g := testMul (entryScalar A hs n p q) f
    apply (L2.integrable_inner (𝕜 := ℝ) (coordLp q W) (testLp d g)).congr
    filter_upwards [coordLp_ae q W, (interiorTest_memLp g.property).coeFn_toLp] with z hu hg
    change inner ℝ (coordLp q W z) ((interiorTest_memLp g.property).toLp g.val z) = _
    rw [hu, hg, real_inner_comm]
    rfl
  rw [integral_congr_ae heq, integral_finsetSum _ (fun q _ => hi q)]
  simp only [matrixActDist, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  change _ = fluxDist W q (testMul (entryScalar A hs n p q) f)
  rw [fluxDist_apply]
  rfl

private theorem matrixActDist_deriv {ι κ : Type*} [Fintype κ]
    (C : ι → κ → PhaseScalar d) (U : κ → CylinderDist d) (v : Cyl d) :
    (fun p => distDeriv v (matrixActDist C U p)) =
      matrixActDist (fun p q => scalarDeriv v (C p q)) U +
        matrixActDist C (fun q => distDeriv v (U q)) := by
  funext p
  rw [Pi.add_apply]
  simp only [matrixActDist, distDeriv_sum]
  have he (q : κ) : distDeriv v (C p q • U q) =
      scalarDeriv v (C p q) • U q + C p q • distDeriv v (U q) :=
    distDeriv_mul v _ _
  simp_rw [he, Finset.sum_add_distrib]

private def normalMatrix (n : Point d) (C : (Fin d × Fin m) → (Fin d × Fin m) → PhaseScalar d) :
    Matrix (Fin m) (Fin m) (PhaseScalar d) :=
  Matrix.of fun α β => ∑ i, ∑ j, (n i * n j) • C (i,α) (j,β)

private def scalarEval (z : Cyl d) : PhaseScalar d →+* ℝ where
  toFun a := a.val z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem scalarEval_smul (z : Cyl d) (c : ℝ) (a : PhaseScalar d) :
    scalarEval z (c • a) = c * scalarEval z a := rfl

private theorem normalMatrix_eval (A : Coeff d m) (hs : SmoothCoefficients A)
    (n : Point d) (z : Cyl d) :
    (normalMatrix n (entryScalar A hs n)).map (scalarEval z) =
      normalBlock (A (z.1 - z.2 • n)) n := by
  ext α β
  simp only [normalMatrix, normalBlock, Matrix.map_apply, Matrix.of_apply, map_sum, scalarEval_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (n i * n j) * A (z.1 - z.2 • n) i j α β =
    n i * A (z.1 - z.2 • n) i j α β * n j
  ring

private theorem scalar_isUnit (a : PhaseScalar d) (h : ∀ z, a.val z ≠ 0) : IsUnit a := by
  let b : PhaseScalar d := ⟨fun z => (a.val z)⁻¹, a.property.1.inv h,
    fun t x k => congrArg Inv.inv (a.property.2 t x k)⟩
  refine ⟨⟨a, b, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    funext z
    exact mul_inv_cancel₀ (h z)
  · apply Subtype.ext
    funext z
    exact inv_mul_cancel₀ (h z)

private theorem normalMatrix_unit {A : Coeff d m} {ℓ : ℝ} (hs : SmoothCoefficients A)
    (he : Elliptic ℓ A) (n : Point d) (hn : ‖n‖ = 1) :
    IsUnit (normalMatrix n (entryScalar A hs n)).det := by
  apply scalar_isUnit
  intro z
  have h := (CellNormalInverse.proof d m ℓ (A (z.1 - z.2 • n)) he.1
    (fun _ ξ => (he.2 _ ξ).1) n hn).1
  change scalarEval z (normalMatrix n (entryScalar A hs n)).det ≠ 0
  rw [RingHom.map_det]
  change ((normalMatrix n (entryScalar A hs n)).map (scalarEval z)).det ≠ 0
  rw [normalMatrix_eval]
  exact h.ne_zero

private theorem normalMatrix_inv_bound {A : Coeff d m} {ℓ : ℝ} (hs : SmoothCoefficients A)
    (he : Elliptic ℓ A) (n : Point d) (hn : ‖n‖ = 1) (α β : Fin m) (z : Cyl d) :
    ‖((normalMatrix n (entryScalar A hs n))⁻¹ α β).val z‖ ≤ ℓ⁻¹ := by
  let H := normalMatrix n (entryScalar A hs n)
  let B := normalBlock (A (z.1 - z.2 • n)) n
  have hB := CellNormalInverse.proof d m ℓ (A (z.1 - z.2 • n)) he.1
    (fun _ ξ => (he.2 _ ξ).1) n hn
  have hH := normalMatrix_unit hs he n hn
  have hprod := congrArg (fun T : Matrix (Fin m) (Fin m) (PhaseScalar d) => T.map (scalarEval z))
    (Matrix.nonsing_inv_mul H hH)
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hprod
  have hmap : H.map (scalarEval z) = B := normalMatrix_eval A hs n z
  rw [hmap] at hprod
  have hinv : (H⁻¹).map (scalarEval z) = B⁻¹ := by
    calc
      _ = ((H⁻¹).map (scalarEval z) * B) * B⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB.1, Matrix.mul_one]
      _ = _ := by rw [hprod, Matrix.one_mul]
  have hentry := congrFun (congrFun hinv α) β
  change (H⁻¹ α β).val z = B⁻¹ α β at hentry
  rw [hentry]
  let e : Value m := EuclideanSpace.single β 1
  have hvec := hB.2 e
  have heq : (vec (B⁻¹.mulVec fun j => e j)) α = B⁻¹ α β := by
    simp [Matrix.mulVec, dotProduct, e, EuclideanSpace.single, vec]
  have hb := PiLp.norm_apply_le (vec (B⁻¹.mulVec fun j => e j)) α
  rw [heq] at hb
  exact hb.trans (by simpa [e, EuclideanSpace.single, PiLp.norm_single] using hvec)

private theorem matrixActDist_mul {ι κ τ : Type*} [Fintype κ] [Fintype τ]
    (A : Matrix ι κ (PhaseScalar d)) (B : Matrix κ τ (PhaseScalar d))
    (U : τ → CylinderDist d) :
    matrixActDist (A * B) U = matrixActDist A (matrixActDist B U) := by
  funext p
  simp only [matrixActDist, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

private theorem matrixActDist_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → CylinderDist d) : matrixActDist (1 : Matrix ι ι (PhaseScalar d)) U = U := by
  funext p
  simp [matrixActDist, Matrix.one_apply]

private theorem normalMatrix_recover {A : Coeff d m} {ℓ : ℝ} (hs : SmoothCoefficients A)
    (he : Elliptic ℓ A) (n : Point d) (hn : ‖n‖ = 1)
    (U : Fin m → CylinderDist d) (B : ℝ) (hB : ∀ α, Rep (matrixActDist
      (normalMatrix n (entryScalar A hs n)) U α) B) :
    ∀ α, Rep (U α) ((m : ℝ) * (ℓ⁻¹ * B)) := by
  let H := normalMatrix n (entryScalar A hs n)
  have hH := normalMatrix_unit hs he n hn
  have hh : matrixActDist (H⁻¹ : Matrix (Fin m) (Fin m) (PhaseScalar d)) (matrixActDist H U) = U := by
    rw [← matrixActDist_mul, Matrix.nonsing_inv_mul H hH, matrixActDist_one]
  intro α
  rw [← hh]
  have hr := rep_sum Finset.univ (fun β => H⁻¹ α β • matrixActDist H U β)
    (fun _ => ℓ⁻¹ * B) (fun β _ =>
      rep_mul (hB β) (inv_nonneg.mpr he.1.le) _ (normalMatrix_inv_bound hs he n hn α β))
  simpa [matrixActDist] using hr

private theorem scalarConst_smul (c : ℝ) (a : PhaseScalar d) (u : CylinderDist d) :
    (c • a) • u = c • (a • u) := by
  rw [Algebra.smul_def, mul_smul, scalar_smul_eq]

private theorem scalarConst_smul_comm (c : ℝ) (a : PhaseScalar d) (u : CylinderDist d) :
    a • (c • u) = c • (a • u) := by
  rw [← scalar_smul_eq c u, ← mul_smul, mul_comm, mul_smul, scalar_smul_eq]

private theorem normalMatrix_action (n : Point d)
    (C : (Fin d × Fin m) → (Fin d × Fin m) → PhaseScalar d)
    (R : Fin m → CylinderDist d) (α : Fin m) :
    normalDist n (matrixActDist C (fun p => n p.1 • R p.2)) α =
      matrixActDist (normalMatrix n C) R α := by
  simp only [normalDist, matrixActDist, normalMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.smul_sum, Finset.sum_smul, scalarConst_smul, scalarConst_smul_comm, smul_smul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem matrixActDist_add {ι κ : Type*} [Fintype κ] (C : ι → κ → PhaseScalar d)
    (U V : κ → CylinderDist d) :
    matrixActDist C (U + V) = matrixActDist C U + matrixActDist C V := by
  funext p
  simp only [matrixActDist, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem normalDist_add (n : Point d) (U V : Fin d × Fin m → CylinderDist d) (α : Fin m) :
    normalDist n (U + V) α = normalDist n U α + normalDist n V α := by
  simp only [normalDist, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem normalDist_rep (n : Point d) (hn : ‖n‖ = 1)
    (U : Fin d × Fin m → CylinderDist d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p, Rep (U p) C) (α : Fin m) : Rep (normalDist n U α) ((d : ℝ) * C) := by
  have hr := rep_sum Finset.univ (fun i : Fin d => n i • U (i,α)) (fun _ => C)
    (fun i _ => rep_mono (rep_smul (h (i,α)) (n i))
      (by have hi := PiLp.norm_apply_le n i
          rw [hn] at hi
          exact mul_le_of_le_one_left hC hi))
  simpa [normalDist] using hr

private theorem matrixActDist_rep {ι κ : Type*} [Fintype κ]
    (A : ι → κ → PhaseScalar d) (U : κ → CylinderDist d) {M B : ℝ}
    (hM : 0 ≤ M) (hA : ∀ p q z, ‖(A p q).val z‖ ≤ M)
    (hU : ∀ q, Rep (U q) B) (p : ι) :
    Rep (matrixActDist A U p) ((Fintype.card κ : ℝ) * (M * B)) := by
  have h := rep_sum Finset.univ (fun q => A p q • U q) (fun _ => M * B)
    (fun q _ => rep_mul (hU q) hM (A p q) (hA p q))
  simpa [matrixActDist] using h

private theorem projAxis_sum (n : Point d) (i : Fin d) :
    projAxis n i = ∑ j : Fin d, (project n (basis i) j) • liftAxis (some j) := by
  apply Prod.ext
  · change project n (basis i) = (ContinuousLinearMap.fst ℝ (Point d) ℝ)
      (∑ j : Fin d, project n (basis i) j • liftAxis (some j))
    rw [map_sum]
    change project n (basis i) = ∑ j, project n (basis i) j • basis j
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (project n (basis i))).symm
  · change (0 : ℝ) = (ContinuousLinearMap.snd ℝ (Point d) ℝ)
      (∑ j : Fin d, project n (basis i) j • liftAxis (some j))
    rw [map_sum]
    simp [liftAxis]

private theorem projAxis_rep (n : Point d) (hn : ‖n‖ = 1) (i : Fin d)
    (u : CylinderDist d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, Rep (distDeriv (liftAxis (some j)) u) B) :
    Rep (distDeriv (projAxis n i) u) ((d : ℝ) * (2 * B)) := by
  have hb (j : Fin d) : ‖project n (basis i) j‖ ≤ 2 := by
    refine (PiLp.norm_apply_le _ _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, hn, mul_one, show ‖basis i‖ = 1 by simp [basis, PiLp.norm_single]]
    have hi := norm_inner_le_norm n (basis i) (𝕜 := ℝ)
    rw [hn, show ‖basis i‖ = 1 by simp [basis, PiLp.norm_single], one_mul] at hi
    linarith
  rw [projAxis_sum]
  change Rep (distDirection u (∑ j : Fin d, project n (basis i) j • liftAxis (some j))) _
  rw [map_sum]
  simp only [map_smul, distDirection, LinearMap.coe_mk, AddHom.coe_mk]
  have hr := rep_sum Finset.univ (fun j : Fin d =>
    project n (basis i) j • distDeriv (liftAxis (some j)) u) (fun _ => 2 * B)
    (fun j _ => rep_mono (rep_smul (h j) _) (mul_le_mul_of_nonneg_right (hb j) hB))
  simpa using hr

/-- The distributional normal block gives one depth step.  All quantities
on its right-hand side already have square-integrable representatives. -/
private theorem normalDepth_step {A : Coeff d m} {ℓ M : ℝ}
    (hs : SmoothCoefficients A) (he : Elliptic ℓ A) (hM : 0 ≤ M)
    (hb : CoefficientBound 0 M A) (n : Point d) (hn : ‖n‖ = 1)
    {U : Fin d × Fin m → CylinderDist d} (hc : CurlEq n U)
    {D : ℝ} (hD : 0 ≤ D)
    (hphase : ∀ i p, Rep (distDeriv (liftAxis (some i)) (U p)) D)
    {E : ℝ} (hE : 0 ≤ E)
    (hflux : ∀ α, Rep (normalDist n
      (matrixActDist (entryScalar A hs n) (fun p => distDeriv (depthAxis d) (U p))) α) E) :
    ∀ p, Rep (distDeriv (depthAxis d) (U p))
      (2 * (d : ℝ) * ((d : ℝ) * D) + (m : ℝ) * (ℓ⁻¹ *
        (E + (d : ℝ) * (((d : ℝ) * m) * (M * (2 * (d : ℝ) * ((d : ℝ) * D))))))) := by
  let C := entryScalar A hs n
  let S := fun p : Fin d × Fin m => -distDeriv (projAxis n p.1) (normalDist n U p.2)
  let R := fun α => distDeriv (depthAxis d) (normalDist n U α)
  let D₀ := 2 * (d : ℝ) * ((d : ℝ) * D)
  have hS (p : Fin d × Fin m) : Rep (S p) D₀ := by
    have hphase' (j : Fin d) : Rep (distDeriv (liftAxis (some j)) (normalDist n U p.2)) ((d : ℝ) * D) := by
      simp only [normalDist, distDeriv_sum, distDeriv_smul]
      exact normalDist_rep n hn (fun q => distDeriv (liftAxis (some j)) (U q))
        (by positivity) (hphase j) p.2
    have h := projAxis_rep n hn p.1 (normalDist n U p.2) (by positivity) hphase'
    have heq : S p = (-1 : ℝ) • distDeriv (projAxis n p.1) (normalDist n U p.2)  := (neg_one_smul ℝ _).symm
    rw [heq]
    convert rep_smul h (-1 : ℝ) using 1
    simp [D₀]
    ring
  have hU : (fun p => distDeriv (depthAxis d) (U p)) = S + fun p => n p.1 • R p.2 := by
    funext p
    exact curl_depth n hn hc p.1 p.2
  have hC0 (p q : Fin d × Fin m) (z : Cyl d) : ‖(C p q).val z‖ ≤ M :=
    coefficient_bound_zero hs hb (z.1 - z.2 • n) p.1 q.1 p.2 q.2
  let D₁ := (d : ℝ) * (((d : ℝ) * m) * (M * D₀))
  have hCS (p : Fin d × Fin m) : Rep (matrixActDist C S p) (((d : ℝ) * m) * (M * D₀)) := by
    simpa [Fintype.card_prod] using matrixActDist_rep C S hM hC0 hS p
  have hH (α : Fin m) : Rep (matrixActDist (normalMatrix n C) R α) (E + D₁) := by
    have heq : normalDist n (matrixActDist C (fun p => distDeriv (depthAxis d) (U p))) α =
        normalDist n (matrixActDist C S) α + matrixActDist (normalMatrix n C) R α := by
      rw [hU, matrixActDist_add, normalDist_add, normalMatrix_action]
    have h := hflux α
    rw [heq] at h
    have hh := rep_sub h (normalDist_rep n hn (matrixActDist C S) (by positivity) hCS α)
    convert hh using 1
    abel
  have hR := normalMatrix_recover hs he n hn R (E + D₁) hH
  intro p
  have h := congrFun hU p
  rw [h]
  have hnorm : ‖n p.1‖ ≤ 1 := (PiLp.norm_apply_le n p.1).trans_eq hn
  have hDR : 0 ≤ (m : ℝ) * (ℓ⁻¹ * (E + D₁)) := by
    dsimp [D₁, D₀]
    have hℓ := he.1
    positivity
  exact rep_add (hS p) (rep_mono (rep_smul (hR p.2) _) (mul_le_of_le_one_left hDR hnorm))

end BoundaryLayers
