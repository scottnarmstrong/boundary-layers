/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.WeakTransport
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The coefficient transformation from SLN L6345–6351, with bounds for
the graph shear. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace BoundaryLayers

variable {d m : ℕ}

private theorem energy_eq_pair (A : Coeff d m) (x : Point d) (ξ : Fin d → Fin m → ℝ) :
    energyForm A x ξ = gradientPair A (fun _ => vec fun (i, α) => ξ i α)
      (fun _ => vec fun (i, α) => ξ i α) x := by
  simp only [energyForm, gradientPair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type, star_trivial, actOnGradient]
  change _ = ∑ i, ∑ α, ξ i α * ∑ j, ∑ β, A x i j α β * ξ j β
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem energy_smul (A : Coeff d m) (x : Point d) (a : ℝ) (ξ : Fin d → Fin m → ℝ) :
    energyForm A x (fun i α => a * ξ i α) = a ^ 2 * energyForm A x ξ := by
  unfold energyForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem adjoint_coordinate (T : Point d →L[ℝ] Point d) (v : Point d) (j : Fin d) :
    T.adjoint v j = ∑ i, T (basis j) i * v i := by
  rw [← show inner ℝ (T.adjoint v) (basis j) = T.adjoint v j by
    simp [basis, EuclideanSpace.inner_single_right]]
  rw [T.adjoint_inner_left]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem gradientNormSq_columns (ξ : Fin d → Fin m → ℝ) :
    gradientNormSq ξ = ∑ α, ‖vec (fun i => ξ i α)‖ ^ 2 := by
  simp only [gradientNormSq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

/-- A bound on the two scaled derivative operators controls ellipticity globally. -/
public theorem patchPullCoeff_elliptic {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d))
    (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {a C K ell : ℝ} (ha : 0 < a) (hC : 1 ≤ C) (hK : C ^ 2 ≤ K)
    (hP : ∀ z, ‖fderiv ℝ e z‖ ≤ C * a)
    (hQ : ∀ x, a * ‖fderiv ℝ e.symm x‖ ≤ C)
    {A : Coeff d m} (hA : Elliptic ell A) :
    Elliptic (ell / K) (patchPullCoeff a e e.symm A) := by
  have hK0 : 0 < K := (pow_pos (by linarith : 0 < C) 2).trans_le hK
  refine ⟨div_pos hA.1 hK0, fun z ξ => ?_⟩
  let P := a⁻¹ • fderiv ℝ e z
  let Q := a • fderiv ℝ e.symm (e z)
  let η := fun j α => Q.adjoint (vec fun i => ξ i α) j
  have hPQ : Q.comp P = ContinuousLinearMap.id ℝ (Point d) := by
    have hcomp : e.symm ∘ e = (id : Point d → Point d) := by funext x; simp
    have hh := ((hΨ.differentiable (by simp) (e z)).hasFDerivAt.comp z
      ((hΦ.differentiable (by simp) z).hasFDerivAt)).fderiv
    rw [hcomp, fderiv_id] at hh
    ext x
    simp [Q, P, smul_smul, ha.ne', ← hh]
  have hP' : ‖P‖ ≤ C := by
    rw [show ‖P‖ = a⁻¹ * ‖fderiv ℝ e z‖ by simp [P, norm_smul, abs_of_pos, ha]]
    calc
      _ ≤ a⁻¹ * (C * a) := mul_le_mul_of_nonneg_left (hP z) (inv_nonneg.mpr ha.le)
      _ = C := by field_simp
  have hQ' : ‖Q‖ ≤ C := by simpa [Q, norm_smul, abs_of_pos ha] using hQ (e z)
  have hupper (v : Point d) : ‖Q.adjoint v‖ ^ 2 ≤ K * ‖v‖ ^ 2 := by
    have h := (Q.adjoint.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by simpa using hQ') (norm_nonneg v))
    exact pow_le_pow_left₀ (norm_nonneg _) h 2 |>.trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hK (sq_nonneg _))
  have hlower (v : Point d) : ‖v‖ ^ 2 ≤ K * ‖Q.adjoint v‖ ^ 2 := by
    have he : P.adjoint (Q.adjoint v) = v := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hPQ]
      change (ContinuousLinearMap.adjoint (1 : Point d →L[ℝ] Point d)) v = v
      rw [ContinuousLinearMap.adjoint_one]
      rfl
    have h := (P.adjoint.le_opNorm (Q.adjoint v)).trans
      (mul_le_mul_of_nonneg_right (by simpa using hP') (norm_nonneg _))
    rw [he] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hK (sq_nonneg _))
  have hηup : gradientNormSq η ≤ K * gradientNormSq ξ := by
    rw [gradientNormSq_columns, gradientNormSq_columns, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => hupper (vec fun i => ξ i α)
  have hηlo : gradientNormSq ξ ≤ K * gradientNormSq η := by
    rw [gradientNormSq_columns, gradientNormSq_columns, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => hlower (vec fun i => ξ i α)
  let W := fun (_ : Point d) => vec fun (i, α) => ξ i α
  let η₀ := fun j α => (fderiv ℝ e.symm (e z)).adjoint (vec fun i => ξ i α) j
  let V := fun (_ : Point d) => vec fun (i, α) => η₀ i α
  have hV (j : Fin d) (α : Fin m) :
      (∑ i, derivCoord j e.symm (e z) i * W z (i, α)) = V (e z) (j, α) :=
    (adjoint_coordinate (fderiv ℝ e.symm (e z)) (vec fun i => ξ i α) j).symm
  have henergy : energyForm (patchPullCoeff a e e.symm A) z ξ = energyForm A (e z) η := by
    have hη : η = fun j α => a * η₀ j α := by
      funext j α
      rw [show η j α = Q.adjoint (vec fun i => ξ i α) j from rfl, adjoint_coordinate,
        show η₀ j α = (fderiv ℝ e.symm (e z)).adjoint (vec fun i => ξ i α) j from rfl,
        adjoint_coordinate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (a * fderiv ℝ e.symm (e z) (basis j) i) * ξ i α =
        a * (fderiv ℝ e.symm (e z) (basis j) i * ξ i α)
      ring
    rw [hη, energy_smul, energy_eq_pair, energy_eq_pair A, gradientPair,
      patchPullCoeff_action A W V z hV]
    exact patchPullFlux_pair (actOnGradient A V) z hV
  rw [henergy]
  obtain ⟨hlo, hup⟩ := hA.2 (e z) η
  refine ⟨?_, ?_⟩
  · apply le_trans _ hlo
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_left hηlo hA.1.le]
  · refine hup.trans ?_
    rw [inv_div]
    exact (mul_le_mul_of_nonneg_left hηup (inv_nonneg.mpr hA.1.le)).trans_eq (by ring)

private theorem smooth_local_replacement {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d)} (hU : IsOpen U) {x : Point d} (hx : x ∈ U) {f : Point d → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Point d → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let η : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let g : Point d → F := fun y => η y • f y
  refine ⟨g, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact η.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · have hy' : y ∈ (Metric.closedBall x (r / 2))ᶜ := fun h =>
        hy (hsub (Metric.closedBall_subset_ball (by linarith) h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
      have hz' : η.rOut ≤ dist z x := le_of_lt (lt_of_not_ge (fun h => hz h))
      simp [g, η.zero_of_le_dist hz']
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < r / 4 by linarith)] with y hy
    have hη : η y = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [g, hη]

private theorem norm_scaled_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : Point d → Point d} (hΦ : ContDiff ℝ ∞ Φ)
    {U : Set (Point d)} (hU : IsOpen U) {f : Point d → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : Point d} (hx : Φ x ∈ U) {a C B : ℝ} (ha : 0 < a) (j : ℕ)
    (hC : ∀ i ≤ j, a ^ i * ‖iteratedFDeriv ℝ i f (Φ x)‖ ≤ C)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i Φ x‖ ≤ a * B ^ i) :
    ‖iteratedFDeriv ℝ j (f ∘ Φ) x‖ ≤ j.factorial * C * B ^ j := by
  obtain ⟨g, hg, hgf⟩ := smooth_local_replacement hU hx hf
  let F₀ := fun y => g (Φ x + a • y)
  let P := fun z => a⁻¹ • (Φ z - Φ x)
  have hF₀ : ContDiff ℝ ∞ F₀ := hg.comp (contDiff_const.add (contDiff_id.const_smul _))
  have hP : ContDiff ℝ ∞ P := (hΦ.sub contDiff_const).const_smul _
  have hP0 : P x = 0 := by simp [P]
  have hcomp : F₀ ∘ P = g ∘ Φ := by
    funext z
    simp [F₀, P, smul_smul, ha.ne']
  have he : g ∘ Φ =ᶠ[𝓝 x] f ∘ Φ := hgf.comp_tendsto hΦ.continuous.continuousAt
  rw [← (he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, ← hcomp]
  apply norm_iteratedFDeriv_comp_le hF₀ hP (by simp) x
  · intro i hi
    have hshift : ContDiff ℝ i (fun y => g (Φ x + y)) :=
      (hg.comp (contDiff_const.add contDiff_id)).of_le (by simp)
    rw [hP0, show F₀ = (fun y => (fun t => g (Φ x + t)) (a • y)) from rfl,
      iteratedFDeriv_comp_const_smul a hshift, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos ha _), iteratedFDeriv_comp_add_left, smul_zero, add_zero,
      (hgf.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
    exact hC i hi
  · intro i hi hij
    have hd : ContDiffAt ℝ i (Φ - fun _ => Φ x) x :=
      (hΦ.sub contDiff_const).contDiffAt.of_le (by simp)
    rw [show P = (fun z => a⁻¹ • (Φ - (fun _ => Φ x) : Point d → Point d) z) from rfl,
      iteratedFDeriv_const_smul_apply' hd, iteratedFDeriv_sub (hΦ.of_le (by simp)) contDiff_const,
      iteratedFDeriv_const_of_ne (by omega), sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    refine (mul_le_mul_of_nonneg_left (hB i hi hij) (inv_nonneg.mpr ha.le)).trans_eq ?_
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private def normalizedInverseEntry (a : ℝ) (Ψ : Point d → Point d) (i j : Fin d) :
    Point d → ℝ :=
  fun x => a * derivCoord j Ψ x i

private theorem normalizedInverseEntry_smooth {Ψ : Point d → Point d}
    (hΨ : ContDiff ℝ ∞ Ψ) (a : ℝ) (i j : Fin d) :
    ContDiff ℝ ∞ (normalizedInverseEntry a Ψ i j) := by
  let L := EuclideanSpace.proj i ∘L ContinuousLinearMap.apply ℝ (Point d) (basis j)
  have h := (L.contDiff.comp (hΨ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω)))).const_smul a
  exact h

private theorem normalizedInverseEntry_bound {Ψ : Point d → Point d} (hΨ : ContDiff ℝ ∞ Ψ)
    {a : ℝ} (ha : 0 < a) (i j : Fin d) (n : ℕ) (x : Point d) :
    a ^ n * ‖iteratedFDeriv ℝ n (normalizedInverseEntry a Ψ i j) x‖ ≤
      a ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 1) Ψ x‖ := by
  let L := EuclideanSpace.proj i ∘L ContinuousLinearMap.apply ℝ (Point d) (basis j)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖T (basis j) i‖ ≤ 1 * ‖T‖
    refine (PiLp.norm_apply_le _ _).trans ((T.le_opNorm _).trans ?_)
    simp [basis, PiLp.norm_single]
  have hcont := hΨ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have h := L.norm_iteratedFDeriv_comp_left (x := x) hcont.contDiffAt (by simp : n ≤ (∞ : ℕ∞ω))
  have he : normalizedInverseEntry a Ψ i j = (fun y => a • (L ∘ fderiv ℝ Ψ) y) := rfl
  rw [he, iteratedFDeriv_const_smul_apply' ((L.contDiff.comp hcont).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos ha, pow_succ, mul_assoc, ← norm_iteratedFDeriv_fderiv]
  gcongr
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private theorem pullCoeff_entry (a : ℝ) (Φ Ψ : Point d → Point d) (A : Coeff d m)
    (i j : Fin d) (α β : Fin m) :
    (fun z => patchPullCoeff a Φ Ψ A z i j α β) =
      fun z => ∑ k, ∑ l, (normalizedInverseEntry a Ψ i k ∘ Φ) z *
        (fun y => A y k l α β) (Φ z) * (normalizedInverseEntry a Ψ j l ∘ Φ) z := by
  funext z
  change (a ^ 2 * ∑ k, ∑ l, derivCoord k Ψ (Φ z) i * A (Φ z) k l α β * derivCoord l Ψ (Φ z) j) = _
  simp only [Finset.mul_sum, normalizedInverseEntry, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem pullCoeff_smooth {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d)) (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {S S' : Set (Point d)} (hSS : MapsTo e S' S) {A : Coeff d m}
    (hA : SmoothCoeffNear S A) (a : ℝ) : SmoothCoeffNear S' (patchPullCoeff a e e.symm A) := by
  classical
  intro i j α β
  choose U hU hSU hAs using fun k l => hA k l α β
  let T : Set (Point d) := ⋂ k, ⋂ l, e ⁻¹' U k l
  have hT : IsOpen T := isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun l => (hU k l).preimage e.continuous
  have hsub (k l) : T ⊆ e ⁻¹' U k l := (iInter_subset _ k).trans (iInter_subset _ l)
  refine ⟨T, hT, fun x hx => ?_, ?_⟩
  · exact mem_iInter.mpr fun k => mem_iInter.mpr fun l => hSU k l (hSS hx)
  · rw [pullCoeff_entry]
    apply ContDiffOn.sum
    intro k _
    apply ContDiffOn.sum
    intro l _
    refine (((normalizedInverseEntry_smooth hΨ a i k).comp hΦ).contDiffOn.mul
      ((hAs k l).comp hΦ.contDiffOn (hsub k l))).mul
      (((normalizedInverseEntry_smooth hΨ a j l).comp hΦ).contDiffOn)

private theorem product_jet_bound {f g : Point d → ℝ} {x : Point d} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) {A B : ℝ} (hA : 0 ≤ A)
    (hfB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hgB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ j * A * B := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨T, hsub, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have h := norm_iteratedFDerivWithin_mul_le
    (hfU.mono (hsub.trans inter_subset_left)) (hgV.mono (hsub.trans inter_subset_right))
      ho.uniqueDiffOn hx (le_rfl : (j : ℕ∞ω) ≤ j)
  simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hfB i (by simpa using hi))
        (Nat.cast_nonneg _)) (hgB _ (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j

private def boundEnvelope (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (k + 2), L i

private theorem envelope_bounds {L : ℕ → ℝ} (hL : ∀ i, 1 ≤ L i) (k : ℕ) :
    1 ≤ boundEnvelope L k ∧ ∀ i ≤ k + 1, L i ≤ boundEnvelope L k := by
  refine ⟨?_, fun i hi => ?_⟩
  · unfold boundEnvelope
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (zero_le_one.trans (hL j)))
  · have hm : i ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := L) (fun j _ => zero_le_one.trans (hL j)) hm).trans
      (by unfold boundEnvelope; linarith)

/-- The constant for coefficient derivatives through order `k`, using only the
dimension and the scale-normalized chart bounds. -/
public def patchCoeffConstant (d : ℕ) (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  let D := boundEnvelope L k
  let B := (k.factorial : ℝ) * D ^ k
  (d : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2 * (B * D) ^ 2 * B

private theorem pullCoeff_order {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d)) (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r)
    {L : ℕ → ℝ} (hL : ∀ i, 1 ≤ L i)
    (hder : ∀ i : ℕ, 0 < i → ∀ x,
      ‖iteratedFDeriv ℝ i e x‖ ≤ L i * a ∧ a ^ i * ‖iteratedFDeriv ℝ i e.symm x‖ ≤ L i)
    {S : Set (Point d)} {A : Coeff d m} {M : ℝ} {k j : ℕ}
    (hA : SmoothCoeffNear S A) (hA' : ScaledCoeffBound k r S M A) (hj : j ≤ k)
    {x : Point d} (hx : e x ∈ S) (i₀ j₀ : Fin d) (α β : Fin m) :
    ‖iteratedFDeriv ℝ j (fun y => patchPullCoeff a e e.symm A y i₀ j₀ α β) x‖ ≤
      patchCoeffConstant d L k * M := by
  let D := boundEnvelope L k
  let B := (k.factorial : ℝ) * D ^ k
  let V := (2 : ℝ) ^ k
  let Q := fun i j => normalizedInverseEntry a e.symm i j ∘ e
  let F := fun i j y => A (e y) i j α β
  have hD := envelope_bounds hL k
  have hD0 : 0 ≤ D := zero_le_one.trans hD.1
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD0 _)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 ≤ M := by
    have hb := hA' i₀ j₀ α β 0 (Nat.zero_le _) (e x) hx
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb
    exact (norm_nonneg _).trans hb
  have hC (n : ℕ) (hn : n ≤ k) : (n.factorial : ℝ) * D ^ n ≤ B :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hn) (pow_le_pow_right₀ hD.1 hn)
      (pow_nonneg hD0 _) (Nat.cast_nonneg _)
  have hInner (n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) :
      ‖iteratedFDeriv ℝ n e x‖ ≤ a * D ^ n := calc
    _ ≤ L n * a := (hder n hn x).1
    _ ≤ a * D ^ n := by
      rw [mul_comm a]
      apply mul_le_mul_of_nonneg_right _ ha.le
      exact (hD.2 n (by omega)).trans (le_self_pow₀ hD.1 (by omega))
  have hQs (i l : Fin d) : ContDiffAt ℝ ∞ (Q i l) x :=
    ((normalizedInverseEntry_smooth hΨ a i l).comp hΦ).contDiffAt
  have hQ (i l : Fin d) (n : ℕ) (hn : n ≤ k) :
      ‖iteratedFDeriv ℝ n (Q i l) x‖ ≤ B * D := by
    refine (norm_scaled_comp (C := D) hΦ isOpen_univ (normalizedInverseEntry_smooth hΨ a i l).contDiffOn
      (mem_univ _) ha n (fun t ht => ?_) (fun t ht htn => hInner t ht (htn.trans hn))).trans ?_
    · exact (normalizedInverseEntry_bound hΨ ha i l t (e x)).trans
        ((hder (t + 1) (by omega) (e x)).2.trans (hD.2 (t + 1) (by omega)))
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hC n hn) (zero_le_one.trans hD.1)
  have hF (i l : Fin d) :
      ContDiffAt ℝ ∞ (F i l) x ∧ ∀ n ≤ k, ‖iteratedFDeriv ℝ n (F i l) x‖ ≤ B * M := by
    obtain ⟨U, hU, hSU, hAU⟩ := hA i l α β
    refine ⟨(hAU.contDiffAt (hU.mem_nhds (hSU hx))).comp x hΦ.contDiffAt, fun n hn => ?_⟩
    refine (norm_scaled_comp (C := M) hΦ hU hAU (hSU hx) ha n (fun t ht => ?_)
      (fun t ht htn => hInner t ht (htn.trans hn))).trans ?_
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le har _) (norm_nonneg _)).trans
        (hA' i l α β t (ht.trans hn) (e x) hx)
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hC n hn) hM
  have hmul (i l : Fin d) (n : ℕ) (hn : n ≤ k) :
      ‖iteratedFDeriv ℝ n (fun y => Q i₀ i y * F i l y) x‖ ≤ V * (B * D) * (B * M) := by
    refine (product_jet_bound ((hQs i₀ i).of_le (by simp)) ((hF i l).1.of_le (by simp))
      (mul_nonneg hB (zero_le_one.trans hD.1)) (fun t ht => hQ i₀ i t (ht.trans hn))
      (fun t ht => (hF i l).2 t (ht.trans hn))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn)
        (mul_nonneg hB hD0)) (mul_nonneg hB hM)
  have hterm (i l : Fin d) :
      ‖iteratedFDeriv ℝ j (fun y => Q i₀ i y * F i l y * Q j₀ l y) x‖ ≤
        V * (V * (B * D) * (B * M)) * (B * D) := by
    refine (product_jet_bound (((hQs i₀ i).mul (hF i l).1).of_le (by simp))
      ((hQs j₀ l).of_le (by simp))
      (mul_nonneg (mul_nonneg hV (mul_nonneg hB hD0)) (mul_nonneg hB hM))
      (fun t ht => hmul i l t (ht.trans hj))
      (fun t ht => hQ j₀ l t (ht.trans hj))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj)
        (mul_nonneg (mul_nonneg hV (mul_nonneg hB hD0)) (mul_nonneg hB hM))) (mul_nonneg hB hD0)
  have hs (i l : Fin d) : ContDiffAt ℝ j (fun y => Q i₀ i y * F i l y * Q j₀ l y) x :=
    (((hQs i₀ i).mul (hF i l).1).mul (hQs j₀ l)).of_le (by simp)
  rw [pullCoeff_entry]
  change ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ l, Q i₀ i y * F i l y * Q j₀ l y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ContDiffAt.sum (fun l _ => hs i l))]
  simp_rw [iteratedFDeriv_fun_sum_apply (fun l _ => hs _ l)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, ∑ l : Fin d, V * (V * (B * D) * (B * M)) * (B * D) :=
      Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm i l)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d : ℝ) * (d * (V * (V * (B * D) * (B * M)) * (B * D))) =
        (d : ℝ) ^ 2 * V ^ 2 * (B * D) ^ 2 * B * M
      ring

/-- Smoothness and the scaled entry bounds on the closure side of the flat cap. -/
public theorem patchPullCoeff_regular {e : Point d ≃ₜ Point d}
    (hΦ : ContDiff ℝ ∞ (e : Point d → Point d)) (hΨ : ContDiff ℝ ∞ (e.symm : Point d → Point d))
    {S S' : Set (Point d)} (hSS : MapsTo e S' S) {a r : ℝ} (ha : 0 < a) (har : a ≤ r)
    {L : ℕ → ℝ} (hL : ∀ i, 1 ≤ L i)
    (hder : ∀ i : ℕ, 0 < i → ∀ x,
      ‖iteratedFDeriv ℝ i e x‖ ≤ L i * a ∧ a ^ i * ‖iteratedFDeriv ℝ i e.symm x‖ ≤ L i)
    {A : Coeff d m} {M : ℝ} {k : ℕ} (hA : SmoothCoeffNear S A) (hA' : ScaledCoeffBound k r S M A) :
    SmoothCoeffNear S' (patchPullCoeff a e e.symm A) ∧
      ScaledCoeffBound k 1 S' (patchCoeffConstant d L k * M) (patchPullCoeff a e e.symm A) := by
  refine ⟨pullCoeff_smooth hΦ hΨ hSS hA a, fun i j α β n hn x hx => ?_⟩
  simpa only [one_pow, one_mul] using
    pullCoeff_order hΦ hΨ ha har hL hder hA hA' hn (hSS hx) i j α β

end BoundaryLayers
