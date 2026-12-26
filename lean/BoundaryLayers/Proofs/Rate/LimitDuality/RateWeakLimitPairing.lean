/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Rate.LimitDuality.RateBoundedDirichlet
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Cutoff
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The outer-normal and tangential signs in SZ16 L150–161 and L2351–2387.
The interior and collar terms of the weak Green pairing are tested separately.
The strip cutoff is the one used in SLN L2482–2485. -/

open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace RateWeakLimitPairing

open RateBoundedDirichlet (reference domainOpen finiteSurface bulkLp surfaceLp innerIntegrable
  smoothCoeff constSmooth smoothFlux smoothOp)

variable {d m : ℕ} {Ω : Domain d}

private theorem gradStack (D : Fin d → Field d m) (x : Point d) (i : Fin d) :
    fluxRow (fun y => vec fun p => D p.1 y p.2) i x = D i x := by
  ext α
  rfl

private theorem weakTranspose (H : Tensor d m) (D : Fin d → Field d m) (φ : Field d m)
    (x : Point d) :
    inner ℝ (actOnGradient (adjoint (fun _ => H)) (gradVec φ) x)
      (vec fun p => D p.1 x p.2) = weakFluxPairing H D φ x := by
  let f (a b : Fin d × Fin m) :=
    H a.1 b.1 a.2 b.2 * D b.1 x b.2 * derivCoord a.1 φ x a.2
  calc
    _ = ∑ b, ∑ a, f a b := by
      simp only [actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, gradVec, Fintype.sum_prod_type, vec, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ a, ∑ b, f a b := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, weakFluxPairing, f]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem fluxSmooth (H : Tensor d m) {φ : Field d m}
    (hφ : SmoothNear (closure Ω.interior) φ) :
    SmoothNear (closure Ω.interior) (actOnGradient (fun _ => H) (gradVec φ)) := by
  obtain ⟨U, hU, hKU, hφ⟩ := hφ
  exact ⟨U, hU, hKU, contDiffOn_euclidean.2 fun p =>
    (contDiffOn_euclidean.1 (smoothFlux (H := H) hU hφ p.1)) p.2⟩

private theorem tangentialSmooth {φ : Field d m}
    (hφ : SmoothNear (closure Ω.interior) φ) :
    SmoothNear (boundary Ω) (bdryTangentialArray Ω φ) := by
  obtain ⟨U, hU, hKU, hφ⟩ := hφ
  obtain ⟨V, hV, hBV, hn⟩ := Ω.smoothNormal
  refine ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hKU (frontier_subset_closure hx), hBV hx⟩, ?_⟩
  refine contDiffOn_euclidean.2 fun ⟨i, j, α⟩ => ?_
  have ht : ContDiffOn ℝ ∞ (fun x => tangent (Ω.normal x) i j) V :=
    (((contDiffOn_euclidean.1 hn) i).smul contDiffOn_const).sub
      (((contDiffOn_euclidean.1 hn) j).smul contDiffOn_const)
  exact (contDiffOn_euclidean.1 (((hφ.fderiv_of_isOpen hU (by simp)).mono inter_subset_left).clm_apply
    (ht.mono inter_subset_right))) α

private theorem lpConverge {E : Type*} [NormedAddCommGroup E] {f : ℕ → Point d → E}
    {w : Point d → E} (hf : ∀ n, MemLp (f n) 2 (bulk Ω)) (hw : MemLp w 2 (bulk Ω))
    (h : Tendsto (fun n => normLp 2 (bulk Ω) (f n - w)) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hw.toLp w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  convert h using 1
  funext n
  rw [← (hf n).toLp_sub hw, Lp.norm_toLp]
  simp [normLp, exponent, ← toReal_eLpNorm]

private theorem pairingConverges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → Point d → E} {w J : Point d → E} (hf : ∀ n, MemLp (f n) 2 (bulk Ω))
    (hw : MemLp w 2 (bulk Ω)) (hJ : MemLp J 2 (bulk Ω))
    (h : Tendsto (fun n => normLp 2 (bulk Ω) (f n - w)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (J x) (f n x) ∂bulk Ω) atTop
      (𝓝 (∫ x, inner ℝ (J x) (w x) ∂bulk Ω)) := by
  have he {f : Point d → E} (hf : MemLp f 2 (bulk Ω)) :
      inner ℝ (hJ.toLp J) (hf.toLp f) = ∫ x, inner ℝ (J x) (f x) ∂bulk Ω := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp, hf.coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  have hc : Continuous (fun z : Lp E 2 (bulk Ω) => inner ℝ (hJ.toLp J) z) :=
    continuous_const.inner continuous_id
  simpa only [he, Function.comp_def] using hc.continuousAt.tendsto.comp (lpConverge hf hw h)

private theorem collarGreen (Ω : Domain d) (hd : 2 ≤ d) (H : Tensor d m)
    (φ : Field d m) (hφ : SmoothNear (closure Ω.interior) φ)
    (hn : ∀ x ∈ boundary Ω, conormal (fun _ => H) (Ω.normal x) φ x = 0) :
    ∀ v : Field d m, ContDiff ℝ ∞ v →
      (∫ x, gradientPair (fun _ => H) (gradVec φ) (gradVec v) x ∂bulk Ω) =
        ∫ x, inner ℝ (ellipticOp (fun _ => H) φ x) (v x) ∂bulk Ω := by
  obtain ⟨r, hr, _, _, cut⟩ := CollarCutoff.proof Ω hd
  obtain ⟨ζ, hζ, _, hzero, _⟩ := cut Ω.interior Ω.normal (reference Ω) r hr le_rfl
  have hzero' : EqOn ζ 0 (boundary Ω) := fun x hx => hzero (Or.inl hx)
  intro v hv
  let va : Field d m := fun x => ζ x • v x
  let vb : Field d m := fun x => (1 - ζ x) • v x
  obtain ⟨U, hU, hKU, hζU⟩ := hζ
  have hva : SmoothNear (closure Ω.interior) va := ⟨U, hU, hKU, hζU.smul hv.contDiffOn⟩
  have hvb : SmoothNear (closure Ω.interior) vb :=
    ⟨U, hU, hKU, (contDiffOn_const.sub hζU).smul hv.contDiffOn⟩
  have hsum : va + vb = v := by
    funext x
    change ζ x • v x + (1 - ζ x) • v x = v x
    rw [← add_smul]
    simp
  have hg (w : Field d m) (hw : SmoothNear (closure Ω.interior) w) :=
    DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω) (fun _ => H) φ w
      (smoothCoeff (constSmooth H)) hφ hw (.inl Ω.bounded)
  obtain ⟨ha, ha', _, hga⟩ := hg va hva
  obtain ⟨hb, hb', _, hgb⟩ := hg vb hvb
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have hbdra :
      (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) φ x) (va x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    exact integral_congr_ae (hae.mono fun x hx => by simp [va, hzero' hx])
  have hbdrb :
      (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) φ x) (vb x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    exact integral_congr_ae (hae.mono fun x hx => by simp [hn x hx])
  change Integrable _ (bulk Ω) at ha hb ha' hb'
  change (∫ x, gradientPair (fun _ => H) (gradVec φ) (gradVec va) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp (fun _ => H) φ x) (va x) ∂bulk Ω) +
      (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) φ x) (va x) ∂surface Ω) at hga
  change (∫ x, gradientPair (fun _ => H) (gradVec φ) (gradVec vb) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp (fun _ => H) φ x) (vb x) ∂bulk Ω) +
      (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) φ x) (vb x) ∂surface Ω) at hgb
  rw [hbdra, add_zero] at hga
  rw [hbdrb, add_zero] at hgb
  have hgrad (x : Point d) (hx : x ∈ Ω.interior) :
      gradVec v x = gradVec va x + gradVec vb x := by
    have hdiff (w : Field d m) (hw : SmoothNear (closure Ω.interior) w) :
        DifferentiableAt ℝ w x := by
      obtain ⟨V, hV, hKV, hw⟩ := hw
      exact (hw.contDiffAt (hV.mem_nhds (hKV (subset_closure hx)))).differentiableAt (by simp)
    have hdv := fderiv_add (hdiff _ hva) (hdiff _ hvb)
    rw [hsum] at hdv
    ext p
    simp only [gradVec, derivCoord, hdv, add_apply, vec, PiLp.add_apply]
  calc
    _ = ∫ x, (gradientPair (fun _ => H) (gradVec φ) (gradVec va) x +
        gradientPair (fun _ => H) (gradVec φ) (gradVec vb) x) ∂bulk Ω := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (domainOpen Ω).measurableSet] with x hx
      simp only [gradientPair, hgrad x hx, inner_add_right]
    _ = _ := by
      rw [integral_add ha hb, hga, hgb, ← integral_add ha' hb']
      exact integral_congr_ae (.of_forall fun x => by
        simpa only [inner_add_right, Pi.add_apply] using
          congrArg (inner ℝ (ellipticOp (fun _ => H) φ x)) (congrFun hsum x))

private theorem tangentialPair (Ω : Domain d) (g : Point d → Vec (NeumannIndex d m))
    (φ : Field d m) (x : Point d) :
    rateLimitN Ω g φ x = ∑ i, ∑ j, ∑ α, g x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α := by
  simp only [rateLimitN, bdryTangentialArray, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, vec, mul_comm]

end RateWeakLimitPairing

open RateBoundedDirichlet (domainOpen finiteSurface bulkLp surfaceLp innerIntegrable smoothOp)
open RateWeakLimitPairing (gradStack weakTranspose fluxSmooth tangentialSmooth
  pairingConverges collarGreen tangentialPair)

/-- The volume-centered adjoint yields the prescribed Neumann boundary pairing.
SZ16 L150–161 and L2351–2387. -/
public theorem RateWeakLimitPairing.of_inputs (hdense : RateSmoothHOneDense.Stmt) : RateWeakLimitPairing.Stmt := by
  intro d m Ω H F φ q u g hd hF hq hg hu hφ
  let Hs : Tensor d m := fun i j => (H j i).transpose
  let Dφ := ellipticOp (fun _ => Hs) φ
  have : IsFiniteMeasure (surface Ω) := finiteSurface Ω hd
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  obtain ⟨_, hui, humean, D, hD, hw⟩ := hu
  let W : FluxField d m := fun x => vec fun p => D p.1 x p.2
  have hrow : fluxRow W = D := funext fun i => funext fun x => gradStack D x i
  have hW : HasWeakGradientOn Ω.interior u W := (MainWeakGradientBridge.proof Ω u W).2 (hrow.symm ▸ hD)
  obtain ⟨v, hv, hvlim, hglim⟩ := hdense Ω u W hd hW
  have hgreen := collarGreen Ω hd Hs φ hφ.1 hφ.2.2.1
  let J := actOnGradient (fun _ => Hs) (gradVec φ)
  have hJ := bulkLp (fluxSmooth Hs hφ.1)
  have hDv := bulkLp (smoothOp Hs hφ.1)
  have hlimL := pairingConverges (fun n => (hv n).2.2) hW.2.1 hJ hglim
  have hlimR := pairingConverges (fun n => (hv n).2.1) hW.1 hDv hvlim
  have heq (n : ℕ) :
      (∫ x, inner ℝ (J x) (gradVec (v n) x) ∂bulk Ω) =
        ∫ x, inner ℝ (Dφ x) (v n x) ∂bulk Ω := hgreen (v n) (hv n).1
  change Tendsto (fun n => ∫ x, inner ℝ (J x) (gradVec (v n) x) ∂bulk Ω) atTop
    (𝓝 (∫ x, inner ℝ (J x) (W x) ∂bulk Ω)) at hlimL
  rw [show (fun n => ∫ x, inner ℝ (J x) (gradVec (v n) x) ∂bulk Ω) =
    (fun n => ∫ x, inner ℝ (Dφ x) (v n x) ∂bulk Ω) from funext heq] at hlimL
  have hlimit := tendsto_nhds_unique hlimL hlimR
  have hweak : (∫ x, weakFluxPairing H D φ x ∂bulk Ω) = neumannBoundary Ω q g φ := by
    have hh := (hw φ hφ.1).2.2
    change _ = (∫ x : Point d, inner ℝ (0 : Value m) (φ x) ∂bulk Ω) + _ at hh
    simpa only [inner_zero_left, integral_zero, zero_add] using hh
  have hqint : Integrable (fun x => inner ℝ (q x) (φ x)) (surface Ω) :=
    innerIntegrable (hq.mono_exponent le_top)
      ((surfaceLp (Ω := Ω) (by
        obtain ⟨U, ho, hs, hsφ⟩ := hφ.1
        exact ⟨U, ho, fun _ hx => hs (frontier_subset_closure hx), hsφ⟩)).mono_exponent le_top)
  have hgint : Integrable (rateLimitN Ω g φ) (surface Ω) :=
    innerIntegrable (hg.mono_exponent le_top) ((surfaceLp (tangentialSmooth hφ.1)).mono_exponent le_top)
  have hFint : Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) :=
    innerIntegrable hW.1 (bulkLp hF)
  refine ⟨hFint, hgint, hqint, ?_⟩
  have hsource : (∫ x, inner ℝ (Dφ x) (u x) ∂bulk Ω) =
      ∫ x, inner ℝ (u x) (F x) ∂bulk Ω := by
    calc
      _ = ∫ x, (inner ℝ (u x) (F x) -
          inner ℝ (u x) (volumeMean Ω.interior F)) ∂bulk Ω := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (domainOpen Ω).measurableSet] with x hx
        change inner ℝ (ellipticOp (adjoint (fun _ => H)) φ x) (u x) = _
        rw [real_inner_comm, hφ.2.1 hx]
        exact inner_sub_right ..
      _ = _ := by
        have hmean : (∫ x, inner ℝ (u x) (volumeMean Ω.interior F) ∂bulk Ω) = 0 := by
          calc
            _ = ∫ x, inner ℝ (volumeMean Ω.interior F) (u x) ∂bulk Ω :=
              integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
            _ = 0 := by rw [integral_inner hui, humean, inner_zero_right]
        rw [integral_sub hFint (hui.inner_const _), hmean, sub_zero]
  symm
  calc
    _ = neumannBoundary Ω q g φ := by simp_rw [neumannBoundary, tangentialPair]
    _ = ∫ x, weakFluxPairing H D φ x ∂bulk Ω := hweak.symm
    _ = ∫ x, inner ℝ (Dφ x) (u x) ∂bulk Ω := by
      have hh : (fun x => weakFluxPairing H D φ x) = fun x => inner ℝ (J x) (W x) :=
        funext fun x => (weakTranspose H D φ x).symm
      rw [hh]
      exact hlimit
    _ = _ := hsource

end BoundaryLayers
