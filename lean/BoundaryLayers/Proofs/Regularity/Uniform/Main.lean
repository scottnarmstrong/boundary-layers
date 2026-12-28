/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Main.Structure
public import BoundaryLayers.Statements.Regularity.Point
import BoundaryLayers.Proofs.Regularity.Uniform.Polar
import BoundaryLayers.Proofs.Regularity.Uniform.Bounds
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import BoundaryLayers.Proofs.Regularity.PointsNorm.Kernel
import BoundaryLayers.Proofs.Regularity.PointsNorm.Ray
import BoundaryLayers.Proofs.Regularity.PointsNorm.Criterion
import BoundaryLayers.Proofs.Regularity.PointsNorm.Combine
import BoundaryLayers.Proofs.Regularity.Order.Dirichlet
import BoundaryLayers.Proofs.Regularity.Order.Neumann
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Main
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation
import BoundaryLayers.Proofs.Regularity.Main
import all BoundaryLayers.Proofs.Regularity.Points.Main
import all BoundaryLayers.Proofs.Regularity.Points.Geometry
import all BoundaryLayers.Proofs.Regularity.Points.Means
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure

/-! Expansions at the rational normals with constants that depend on finitely many derivatives of the coefficient. -/

open Set MeasureTheory
open scoped ContDiff BigOperators

noncomputable section

namespace BoundaryLayers.Uniform

open PointsNorm

variable {D m : ℕ} {ι : Type} [Fintype ι]

private abbrev Data (ι : Type) [Fintype ι] (D m : ℕ) :=
  Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
    BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop

private def columnOrder (D : ℕ) (r : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  (Finset.range (i+2)).sup (fun j => max (r j 0) (r j (i + (D+1+2))))

private def order (D : ℕ) (r : ℕ → ℕ → ℕ) (l : ℕ) : ℕ :=
  (Finset.range (l+1)).sup (columnOrder D r)

private theorem table_budget {D m : ℕ} {A : Coeff (D + 1) m} {r : ℕ → ℕ → ℕ}
    {l i : ℕ} {M : ℝ} (hA : CoefficientBound (order D r l) M A) (hi : i ≤ l)
    (C : ℕ → ℕ → ℝ → ℝ) :
    table D 1 i (fun j N => C j N (Order.coeffBudget A (r j N))) ≤
      table D 1 i (fun j N => Order.budgetSum (fun t => C j N t) M) := by
  unfold table
  apply Finset.sum_le_sum
  intro j hj
  have ho : max (r j 0) (r j (i + (D+1+2))) ≤ order D r l :=
    (Finset.le_sup (f := fun j => max (r j 0) (r j (i + (D+1+2)))) hj).trans
      (Finset.le_sup (f := columnOrder D r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hb (N : ℕ) (hN : r j N ≤ order D r l) :
      |C j N (Order.coeffBudget A (r j N))| ≤ |Order.budgetSum (fun t => C j N t) M| := by
    rw [abs_of_nonneg (Order.budgetSum_nonneg _ _)]
    exact Finset.single_le_sum (f := fun t : ℕ => |C j N t|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Order.budget_le hA hN)))
  have hcol : 1 * i + (D+1+2) = i + (D+1+2) := by simp
  rw [hcol]
  exact add_le_add (hb 0 ((le_max_left _ _).trans ho)) (hb _ ((le_max_right _ _).trans ho))

private def coefficientBound (A₀ : ℝ) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => A₀
  | i+1 => |R i| + |R (i+1)|

private theorem estimate (hD : 1 ≤ D) {IsData : Data ι D m}
    (hStruct : StructureEstimate ι D m IsData) (hRat : RationalExpansion ι D m IsData) :
    RationalEstimate ι D m IsData := by
  obtain ⟨ord, hStruct⟩ := hStruct
  refine ⟨order D ord, ?_⟩
  intro Ω U S T ψ ell hψ hS hT hTU hST
  obtain ⟨C₀,hStruct⟩ := hStruct ell
  obtain ⟨L, hL, hKer⟩ := finite_kernel_bound (W := Vec (ι × ι)) D
  obtain ⟨P, hP, hExp⟩ := finite_polar D hD
  obtain ⟨ε,hε,B,_,Y,O,hO,hYs,hYO,hYb,hYzero,hYn,hYeq⟩ := chart_paths hψ hS hTU hST
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  let B' (l : ℕ) := 1 + ∑ p ∈ Finset.range (l+2), |B p|
  let E' (R A : ℕ → ℝ) (l : ℕ) := |R l| + ∑ i ∈ Finset.range (l+1),
    (2 : ℝ) ^ (l-i+1) * A i * (l-i+1).factorial * B' l ^ (l-i+1)
  let J' (A : ℕ → ℝ) (l j : ℕ) := ∑ i ∈ Finset.range (j+1),
    (2 : ℝ) ^ (j-i) * A i * (j-i).factorial * B' l ^ (j-i)
  let F' (A₀ : ℝ) (A : ℕ → ℝ) (l : ℕ) := A₀ + ∑ j ∈ Finset.range (l+1), J' A l j
  let cb (M : ℝ) (j N : ℕ) := Order.budgetSum (fun t => C₀ j N t) M
  let rb (M : ℝ) (i : ℕ) := P i * table D 1 i (cb M)
  let a₀b (M : ℝ) := L * table D 1 0 (cb M)
  let ab (M : ℝ) := coefficientBound (a₀b M) (rb M)
  let bound (l : ℕ) (M : ℝ) :=
    E' (rb M) (ab M) l + F' (a₀b M) (ab M) l * (δ ^ (l+1))⁻¹
  refine ⟨bound, ?_⟩
  intro Ac g χ χstar H gbar v hell hAc hg hCells hData hv
  let Mb (i : ℕ) : ℝ := Order.coeffBudget Ac i
  have hMb (i : ℕ) : CoefficientBound i (Mb i) Ac := by
    obtain ⟨t, _, ht⟩ := finiteCoefficient hAc i
    exact Order.budget_bound ht
  let Ck := fun j N => C₀ j N (Mb (ord j N))
  obtain ⟨R, hR, hExp⟩ := hExp Ck
  obtain ⟨A₀, ⟨hA₀, hA₀table⟩, hKer⟩ := hKer Ck
  let A := coefficientBound A₀ R
  let E := E' R A
  let J := J' A
  let F := F' A₀ A
  have hA (i : ℕ) : 0 ≤ A i := by
    cases i with
    | zero => exact hA₀
    | succ i => exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB' (l : ℕ) : 0 ≤ B' l := by dsimp [B']; positivity
  have hE (l : ℕ) : 0 ≤ E l := by
    refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
    have hai := hA i
    have hbl := hB' l
    positivity
  have hJ (l j : ℕ) : 0 ≤ J l j := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hai := hA i
    have hbl := hB' l
    positivity
  have hF (l : ℕ) : 0 ≤ F l := add_nonneg hA₀ (Finset.sum_nonneg fun _ _ => hJ _ _)
  have hconst (l : ℕ) (M : ℝ) (hM : CoefficientBound (order D ord l) M Ac) :
      E l + F l * (δ ^ (l+1))⁻¹ ≤ bound l M := by
    have htb (i : ℕ) (hi : i ≤ l) : table D 1 i Ck ≤ table D 1 i (cb M) :=
      table_budget hM hi C₀
    have hRle (i : ℕ) (hi : i ≤ l) : |R i| ≤ |rb M i| := by
      rw [abs_of_nonneg (hR i).1]
      exact ((hR i).2.trans (mul_le_mul_of_nonneg_left (htb i hi) (hP i))).trans (le_abs_self _)
    have hAle₀ : A₀ ≤ a₀b M := hA₀table.trans (mul_le_mul_of_nonneg_left (htb 0 (Nat.zero_le _)) hL)
    have hAle (i : ℕ) (hi : i ≤ l) : A i ≤ ab M i := by
      cases i with
      | zero => exact hAle₀
      | succ i => exact add_le_add (hRle i (by omega)) (hRle (i+1) hi)
    have hFle : F l ≤ F' (a₀b M) (ab M) l := by
      refine add_le_add hAle₀ (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_)
      have hil : i ≤ l := by
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        omega
      have hb := hB' l
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hAle i hil) (by positivity)) (by positivity)) (by positivity)
    have hEle : E l ≤ E' (rb M) (ab M) l := by
      refine add_le_add (hRle l le_rfl) (Finset.sum_le_sum fun i hi => ?_)
      have hb := hB' l
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hAle i (by simpa using hi)) (by positivity))
        (by positivity)) (by positivity)
    exact add_le_add hEle (mul_le_mul_of_nonneg_right hFle (by positivity))
  obtain ⟨e,he⟩ := exists_frame D
  obtain ⟨K₀,Bk,K,_,hK,hEq⟩ := hStruct Mb Ac χ χstar H e hell hAc hMb hCells he
  have hrepr := kernel_representation hD he hK hg hv (hEq Ω g gbar hg hData)
  have hKc := PointExpansion.kernelSeries_continuous he hK
  obtain ⟨cQual, hvRat⟩ := hRat Ω ell Ac g χ χstar H gbar v hell hAc hg hCells hData hv
  have hpol := hExp (Vec (ι × ι)) e K₀ Bk K he hK
  obtain ⟨_,_,_,hunit⟩ := Ω.definingFunction
  have hST' : S ⊆ T := hST.trans interior_subset
  have hSU : S ⊆ U := hST'.trans hTU
  let V (l : ℕ) := chartNorm ψ T g (l+1)
  have hV (l : ℕ) : 0 ≤ V l := LocalForm.chartNorm_nonneg hψ.isOpen hψ.smooth hg hT hTU _
  have hav {x : Point (D+1)} (hx : x ∈ boundary Ω) :
      v x = pair g x (K (Ω.normal x)) := by
    rw [hrepr hx]
    have hk := PointExpansion.continuous_phase hKc (hunit x hx).2.1
    have hgx : Continuous (fun t => g (x,t)) := hg.1.continuous.comp (continuous_const.prodMk continuous_id)
    exact kernelMean_eq_average
      (PointExpansion.phase_integrable ((LocalForm.matrixContract.continuous.comp hk).clm_apply hgx))
      (fun _ _ => rfl)
  intro k a ha hk han
  let N := ‖lattice k‖
  have hN : 1 ≤ N := Interpolation.one_le_norm_lattice hk.1
  have hN0 : 0 ≤ N := by linarith
  have hν := Series.norm_direction hk
  have hab := hψ.mapsTo _ (hSU ha)
  obtain ⟨β,hβs,hβ0,hβ⟩ := hvRat k (ψ a) hab hk han
  obtain ⟨b,hbs,_,hb0,hbr⟩ := hpol k hk
  have ray (w : Point (D+1)) (hw : ‖w‖ = 1) (hwo : inner ℝ (direction k) w = 0) :
      (∀ l r, 0 < r → r ≤ δ →
        ‖v (ψ (Y (a,w) r)) - ∑ i ∈ Finset.range (l+1), r ^ i • β i w‖ ≤
          E l * V l * N ^ l * r ^ (l+1)) ∧
      (∀ l j, j ≤ l → ‖β j w‖ ≤ J l j * V l * N ^ l) := by
    let θ := (e k).toContinuousLinearMap.adjoint w
    have hθ : ‖θ‖ = 1 :=
      (PointExpansion.nearPoint_eq_capPoint (e k) hν (he k) hw hwo (r := 0) le_rfl).1
    let p (t : ℝ) := Y (a,w) t
    let I := (fun t : ℝ => ((a,w),t)) ⁻¹' O
    have hi : IsOpen I := hO.preimage (by fun_prop)
    have hp : ContDiffOn ℝ ∞ p I := hYs.comp (by fun_prop) (mapsTo_preimage _ _)
    have hpT : MapsTo p I T := fun t ht => interior_subset (hYO _ ht)
    have hs (t : ℝ) (ht : t ∈ Icc 0 δ) :
        ((a,w),t) ∈ O ∧ ∀ j, ‖iteratedFDeriv ℝ j p t‖ ≤ B j :=
      hYb a ha w hw t ⟨by linarith [ht.1], ht.2.trans hδε⟩
    have hIcc : Icc 0 δ ⊆ I := fun t ht => (hs t ht).1
    let K' (r : ℝ) := K (capPoint (direction k) (e k) (r • θ))
    have hnorm (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
        ‖capPoint (direction k) (e k) (r • θ)‖ = 1 := by
      apply Series.norm_capPoint hν (he k)
      rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
      linarith
    have hbn (i : ℕ) (t : Point (D+1)) : ‖b i (θ,t)‖ ≤ A i * N ^ i := by
      cases i with
      | zero => simpa [A, coefficientBound, hb0] using hKer hK (direction k) hν t
      | succ i =>
        apply positive_coefficient_bound hN
          (v := K' (1/2) t) (C := R) (b := fun i => b i (θ,t))
        exact fun l => hbr l (1/2) θ t (by norm_num) le_rfl hθ
    have hbs' (i : ℕ) : ContDiff ℝ ∞ (fun t => b i (θ,t)) := by
      rw [← contDiffOn_univ]
      exact (hbs i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun t _ => ⟨by norm_num [hθ], mem_univ t⟩)
    obtain ⟨c,hc,hcm⟩ := ray_estimate hψ.isOpen hi hT hTU hψ.smooth hg hp hpT hbs' hA B hN
      hδ hIcc hbn (fun t ht j => (hs t ht).2 j)
      (K := K') (fun r hr hrδ => PointExpansion.continuous_phase hKc (hnorm r hr hrδ))
      (fun l r hr hrδ t => hbr l r θ t hr (hrδ.trans hδ1) hθ)
    have hnry (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
        Ω.normal (ψ (p r)) = nearPoint (direction k) w r := by
      have hcap := (PointExpansion.nearPoint_eq_capPoint (e k) hν (he k) hw hwo hr.le).2
      have hn := hnorm r hr hrδ
      change ‖capPoint (direction k) (e k) (r • θ)‖ = 1 at hn
      rw [hcap] at hn
      exact (hYn ((a,w),r) (hs r ⟨hr.le,hrδ⟩).1 (by simpa only [han] using hn)).trans
        (by rw [han])
    have hbd (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) : ψ (p r) ∈ boundary Ω :=
      hψ.mapsTo _ (hTU (hpT (hIcc ⟨hr.le,hrδ⟩)))
    have hre (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) : v (ψ (p r)) = pair g (ψ (p r)) (K' r) := by
      rw [hav (hbd r hr hrδ), hnry r hr hrδ]
      have ht := (PointExpansion.nearPoint_eq_capPoint (e k) hν (he k) hw hwo hr.le).2
      rw [← ht]
    have hnear (l : ℕ) (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
        ‖v (ψ (p r)) - ∑ i ∈ Finset.range (l+1), r ^ i • c i‖ ≤
          E l * V l * N ^ l * r ^ (l+1) := by
      rw [hre r hr hrδ]
      exact hc l r hr hrδ
    have hu : c = fun i => β i w := polar_coefficients_unique hδ
      (A := fun l => E l * V l * N ^ l)
      (B := fun l => cQual l * N ^ l)
      (fun l r hr hrd => hnear l r hr hrd.le)
      (fun l r hr hrd => hβ l w r _ (hbd r hr hrd.le) hw hwo hr (hrd.le.trans hδ1)
        (hnry r hr hrd.le))
    rw [hu] at hnear hcm
    exact ⟨hnear,hcm⟩
  refine ⟨β,hβs,hβ0,?_,?_⟩
  · intro l M hM w r y hy hw hwo hr hr' hny
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hconst l M hM) (hV l))
        (pow_nonneg hN0 _)) (pow_nonneg hr.le _))
    obtain ⟨hsmall,hcoeff⟩ := ray w hw hwo
    by_cases hrd : r ≤ δ
    · have hy' := hYeq a ha w r y hy (by simpa only [han] using hny)
      rw [← hy']
      have hge : E l ≤ E l + F l * (δ ^ (l+1))⁻¹ :=
        le_add_of_nonneg_right (mul_nonneg (hF l) (by positivity))
      exact (hsmall l r hr hrd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hge (hV l)) (pow_nonneg hN0 _)) (pow_nonneg hr.le _))
    · have hlarge : δ ≤ r := le_of_not_ge hrd
      have hyb := hψ.mapsTo _ (hSU hy)
      have hny1 := (hunit _ hyb).2.1
      have hvbound : ‖v (ψ y)‖ ≤ A₀ * V l := by
        rw [hav hyb]
        exact pairing_norm_bound hψ.isOpen hT hTU hψ.smooth hg
          (PointExpansion.continuous_phase hKc hny1) hA₀ (hKer hK _ hny1) (hST' hy) _
      have hpbound : ‖∑ i ∈ Finset.range (l+1), r ^ i • β i w‖ ≤
          (∑ i ∈ Finset.range (l+1), J l i) * V l * N ^ l := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le (by linarith)))
          |>.trans (hcoeff l i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      have hv' : ‖v (ψ y)‖ ≤ A₀ * V l * N ^ l :=
        hvbound.trans (le_mul_of_one_le_right (mul_nonneg hA₀ (hV l)) (one_le_pow₀ hN))
      have hscale : 1 ≤ (δ ^ (l+1))⁻¹ * r ^ (l+1) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hδ _), one_mul]
        exact pow_le_pow_left₀ hδ.le hlarge _
      calc
        _ ≤ F l * V l * N ^ l := (norm_sub_le _ _).trans
          ((add_le_add hv' hpbound).trans_eq (by dsimp [F]; ring))
        _ ≤ (F l * V l * N ^ l) * ((δ ^ (l+1))⁻¹ * r ^ (l+1)) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hF l) (hV l)) (pow_nonneg hN0 _)) hscale
        _ = F l * (δ ^ (l+1))⁻¹ * V l * N ^ l * r ^ (l+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hE l)) (hV l))
          (pow_nonneg hN0 _)) (pow_nonneg hr.le _)
  · have horth (z : Point D) : inner ℝ (Ω.normal (ψ a)) (e k z) = 0 := by rw [han]; exact he k z
    have hcrit := boundary_criterion hD hψ (hSU ha) horth hδ (M := E 1 * V 1 * N)
      (v := v) (b := β 1)
    rw [← han]
    refine hcrit ?_
    intro w hw hwo r hr hrd x hx hnx
    have hwo' : inner ℝ (direction k) w = 0 := by simpa only [han] using hwo
    have hpO := (hYb a ha w hw r ⟨by linarith [hε], hrd.le.trans hδε⟩).1
    have hcap := PointExpansion.nearPoint_eq_capPoint (e k) hν (he k) hw hwo' hr.le
    have hncap : ‖capPoint (direction k) (e k) (r • (e k).toContinuousLinearMap.adjoint w)‖ = 1 := by
      apply Series.norm_capPoint hν (he k)
      rw [norm_smul, Real.norm_of_nonneg hr.le, hcap.1, mul_one]
      linarith
    rw [hcap.2, ← han] at hncap
    have hnormal := hYn ((a,w),r) hpO hncap
    have hyb : ψ (Y (a,w) r) ∈ boundary Ω :=
      hψ.mapsTo _ (hTU (interior_subset (hYO _ hpO)))
    have hxeq : x = ψ (Y (a,w) r) :=
      PointExpansion.normal_injective Ω hx hyb (hnx.trans hnormal.symm)
    have h := (ray w hw hwo').1 1 r hr hrd.le
    rw [hxeq]
    simpa [Finset.sum_range_succ, hβ0, ← sub_sub] using h

end BoundaryLayers.Uniform

namespace BoundaryLayers

public theorem PointExpansion.Rational.of_inputs (hP : RegPointRational.Stmt) (hSD : Structure.Dirichlet.Stmt)
    (hSN : Structure.Neumann.Stmt) : PointExpansion.Rational.Stmt := by
  intro D m hD hm
  obtain ⟨hRD,hRN⟩ := hP D m hD hm
  exact ⟨Uniform.estimate hD (hSD D m hD hm) hRD, Uniform.estimate hD (hSN D m hD hm) hRN⟩

end BoundaryLayers
