/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.WeakConstants
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Uniqueness in the normalized energy class. SZ16 L146–164 and L3495–3506,
and SLN L611–636. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology BigOperators

noncomputable section

namespace BoundaryLayers

open WeakNeumannAux

variable {d m : ℕ}

private theorem weakSub {D : Set (Point d)} {u v : Field d m} {W Z : FluxField d m}
    (hu : HasWeakGradientOn D u W) (hv : HasWeakGradientOn D v Z) :
    HasWeakGradientOn D (u - v) (W - Z) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_⟩
  intro i ψ hψ
  obtain ⟨hui, hWi, huEq⟩ := hu.2.2 i ψ hψ
  obtain ⟨hvi, hZi, hvEq⟩ := hv.2.2 i ψ hψ
  have hrow : fluxRow (W - Z) i = fluxRow W i - fluxRow Z i := by
    funext x
    apply WithLp.ofLp_injective 2
    funext α
    rfl
  simp only [hrow, Pi.sub_apply, inner_sub_left]
  refine ⟨hui.sub hvi, hWi.sub hZi, ?_⟩
  rw [integral_sub hui hvi, integral_sub hWi hZi, huEq, hvEq]
  ring

private theorem constCoeff_memLp {μ : Measure (Point d)} (H : Tensor d m)
    {W : FluxField d m} (hW : MemLp W 2 μ) : MemLp (actOnGradient (fun _ => H) W) 2 μ := by
  apply MemLp.of_eval_piLp
  rintro ⟨i, α⟩
  change MemLp (fun x => ∑ j, ∑ β, H i j α β * W x (j, β)) 2 μ
  apply memLp_finsetSum Finset.univ
  intro j _
  apply memLp_finsetSum Finset.univ
  intro β _
  exact (hW.eval_piLp (j, β)).const_mul _

private theorem vanishGradient (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (he : Elliptic ell (fun _ => H)) {W : FluxField d m} (hW : MemLp W 2 (bulk Ω))
    {v : ℕ → Field d m} (hv : ∀ j, MemLp (gradVec (v j)) 2 (bulk Ω))
    (hlim : Tendsto (fun j => normLp 2 (bulk Ω) (gradVec (v j) - W)) atTop (𝓝 0))
    (hzero : ∀ j, (∫ x, gradientPair (fun _ => H) W (gradVec (v j)) x ∂bulk Ω) = 0) :
    W =ᵐ[bulk Ω] 0 := by
  let G := actOnGradient (fun _ => H) W
  have hG : MemLp G 2 (bulk Ω) := constCoeff_memLp H hW
  have htest j : |∫ x, inner ℝ (G x) (W x) ∂bulk Ω| ≤
      normLp 2 (bulk Ω) G * normLp 2 (bulk Ω) (gradVec (v j) - W) := by
    have hi := integralInnerBound hG ((hv j).sub hW)
    simp only [Pi.sub_apply, inner_sub_right, integral_sub (integrableInner hG (hv j))
      (integrableInner hG hW)] at hi
    have hzer : (∫ x, inner ℝ (G x) (gradVec (v j) x) ∂bulk Ω) = 0 := hzero j
    simpa only [hzer, zero_sub, abs_neg] using hi
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [mul_zero] using hlim.const_mul (normLp 2 (bulk Ω) G)) htest
  have henergy : (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) = 0 :=
    abs_nonpos_iff.mp hle
  have hpoint (x : Point d) : ell * inner ℝ (W x) (W x) ≤ inner ℝ (G x) (W x) := by
    have hnorm : gradientNormSq (fun i α => W x (i, α)) = inner ℝ (W x) (W x) := by
      simp only [gradientNormSq, PiLp.inner_apply, Fintype.sum_prod_type, Real.inner_apply, pow_two]
    have hform : energyForm (fun _ => H) x (fun i α => W x (i, α)) =
        inner ℝ (G x) (W x) := by
      simp only [G, energyForm, actOnGradient, PiLp.inner_apply, Fintype.sum_prod_type,
        Real.inner_apply, vec]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      ring
    rw [← hnorm, ← hform]
    exact (he.2 x _).1
  have hi := integral_mono ((integrableInner hW hW).const_mul ell)
    (integrableInner hG hW) hpoint
  rw [integral_const_mul, henergy] at hi
  have hz : (∫ x, inner ℝ (W x) (W x) ∂bulk Ω) ≤ 0 := nonpos_of_mul_nonpos_right hi he.1
  have hself : (∫ x, inner ℝ (W x) (W x) ∂bulk Ω) = normLp 2 (bulk Ω) W ^ 2 := by
    rw [normLp, exponentTwo, ← toReal_eLpNorm, ← Lp.norm_toLp W hW, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with x hx
    rw [hx]
  rw [hself] at hz
  exact (lpNorm_eq_zero hW (by norm_num)).mp (by
    have hh : normLp 2 (bulk Ω) W = 0 := by nlinarith [sq_nonneg (normLp 2 (bulk Ω) W)]
    simpa only [normLp, exponentTwo] using hh)

private theorem normalizedConstant (Ω : Domain d) {u : Field d m} {W : FluxField d m}
    (hu : HasWeakGradientOn Ω.interior u W) (hW : W =ᵐ[bulk Ω] 0)
    (hmean : (∫ x, u x ∂bulk Ω) = 0) : u =ᵐ[bulk Ω] 0 := by
  have hzero : HasWeakGradientOn Ω.interior u 0 := by
    refine ⟨hu.1, MemLp.zero, ?_⟩
    intro i ψ hψ
    obtain ⟨huI, _, hweak⟩ := hu.2.2 i ψ hψ
    have hr : fluxRow (0 : FluxField d m) i = 0 := by
      funext x
      simp [fluxRow, vec, Pi.zero_def]
    have he : (fun x => inner ℝ (fluxRow W i x) (ψ x)) =ᵐ[bulk Ω] 0 := by
      filter_upwards [hW] with x hx
      have hx' : W x = 0 := hx
      change inner ℝ (fluxRow W i x) (ψ x) = 0
      have he' : fluxRow W i x = fluxRow (0 : FluxField d m) i x :=
        congrArg (fun z : Vec (Fin d × Fin m) => vec (fun α => z (i, α))) hx'
      rw [he', hr, Pi.zero_apply, inner_zero_left]
    change (∫ x, inner ℝ (u x) (derivCoord i ψ x) ∂bulk Ω) =
      -(∫ x, inner ℝ (fluxRow W i x) (ψ x) ∂bulk Ω) at hweak
    rw [integral_congr_ae he] at hweak
    simp only [hr, Pi.zero_apply, inner_zero_left]
    exact ⟨huI, integrable_zero _ _ _, hweak⟩
  obtain ⟨c, hc⟩ := weakGradientZero_ae_const (domainOpen Ω) Ω.convex Ω.nonempty Ω.bounded hzero
  have hvol : 0 < (bulk Ω).real univ := by
    rw [Measure.real, bulk, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos ((domainOpen Ω).measure_pos volume Ω.nonempty).ne'
      Ω.bounded.measure_lt_top.ne
  have hsmul : (bulk Ω).real univ • c = 0 := by
    have hh := integral_congr_ae (show u =ᵐ[bulk Ω] fun _ => c from hc)
    rw [hmean, integral_const] at hh
    exact hh.symm
  exact hc.trans (Eventually.of_forall (fun _ => (smul_eq_zero.mp hsmul).resolve_left hvol.ne'))

public theorem RateWeakNeumannUnique.proof : RateWeakNeumannUnique.Stmt := by
  intro d m Ω H ell hd he F u v b hu hv
  obtain ⟨_, huI, hu₀, Du, huG, hue⟩ := hu
  obtain ⟨_, hvI, hv₀, Dv, hvG, hve⟩ := hv
  let U : FluxField d m := fun x => vec (fun (i, α) => Du i x α)
  let V : FluxField d m := fun x => vec (fun (i, α) => Dv i x α)
  have hrow (D : Fin d → Field d m) :
      fluxRow (fun x => vec (fun (i, α) => D i x α)) = D := by
    funext i x
    exact WithLp.toLp_ofLp 2 (D i x)
  have hU : HasWeakGradientOn Ω.interior u U := (MainWeakGradientBridge.proof Ω u U).mpr
    (by simpa only [U, hrow] using huG)
  have hV : HasWeakGradientOn Ω.interior v V := (MainWeakGradientBridge.proof Ω v V).mpr
    (by simpa only [V, hrow] using hvG)
  have hsub := weakSub hU hV
  obtain ⟨w, hw, _, hw₁⟩ := RateSmoothHOneDense.proof Ω (u - v) (U - V) hd hsub
  have htest j : (∫ x, gradientPair (fun _ => H) (U - V) (gradVec (w j)) x ∂bulk Ω) = 0 := by
    have hnear : SmoothNear (closure Ω.interior) (w j) :=
      ⟨univ, isOpen_univ, subset_univ _, (hw j).1.contDiffOn⟩
    obtain ⟨_, hui, huq⟩ := hue (w j) hnear
    obtain ⟨_, hvi, hvq⟩ := hve (w j) hnear
    have hs : gradientPair (fun _ => H) (U - V) (gradVec (w j)) =
        weakFluxPairing H Du (w j) - weakFluxPairing H Dv (w j) := by
      funext x
      simp only [← weakFluxEq]
      simp [weakFluxPairing, fluxRow, U, V, vec, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hs, integral_sub' hui hvi, huq, hvq, sub_self]
  have hz := vanishGradient Ω H ell he hsub.2.1 (fun j => (hw j).2.2) hw₁ htest
  have huve : (∫ x, (u - v) x ∂bulk Ω) = 0 := by rw [integral_sub' huI hvI, hu₀, hv₀, sub_zero]
  filter_upwards [normalizedConstant Ω hsub hz huve] with x hx
  exact sub_eq_zero.mp hx

end BoundaryLayers
