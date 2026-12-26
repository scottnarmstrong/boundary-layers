/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.DataBounds
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.WeakBridge

/-! Boundary lifts after the chart scale has been fixed. The natural weak
sign and the single conormal power are as in SLN L8610–8629 and L8667–8674. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalPointwise

variable {d m : ℕ}

@[expose] public def boundaryAmplitude (bc : BoundaryCondition) (a B : ℝ) : ℝ :=
  match bc with
  | .dirichlet => B
  | .conormal => a * B

private theorem smoothNear_sub {S : Set (Point d)} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : Point d → F} (hf : SmoothNear S f) (hg : SmoothNear S g) :
    SmoothNear S (f - g) := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf
  obtain ⟨V, hV, hSV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (hfU.mono inter_subset_left).sub (hgV.mono inter_subset_right)⟩

private theorem fluxRow_act (A : Coeff d m) (u : Field d m) (i : Fin d) :
    fluxRow (actOnGradient A (gradVec u)) i = flux A u i := by
  funext x
  ext α
  rfl

private theorem fluxDiv_act (A : Coeff d m) (u : Field d m) (x : Point d) :
    -fluxDiv (actOnGradient A (gradVec u)) x = ellipticOp A u x := by
  simp only [ellipticOp, fluxDiv, fluxRow_act]

private theorem normalFlux_act (A : Coeff d m) (u : Field d m) (n : Point d → Point d)
    (x : Point d) :
    normalFlux n (actOnGradient A (gradVec u)) x = conormal A (n x) u x := by
  simp only [conormal, normalFlux, fluxRow_act]

private theorem fluxRow_sub (G H : FluxField d m) (i : Fin d) :
    fluxRow (G - H) i = fluxRow G i - fluxRow H i := by
  funext x
  ext α
  rfl

private theorem normalFlux_sub (n : Point d → Point d) (G H : FluxField d m) (x : Point d) :
    normalFlux n (G - H) x = normalFlux n G x - normalFlux n H x := by
  simp only [normalFlux, fluxRow_sub, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem fluxDiv_sub {G H : FluxField d m} {x : Point d}
    (hG : ∀ i, DifferentiableAt ℝ (fluxRow G i) x)
    (hH : ∀ i, DifferentiableAt ℝ (fluxRow H i) x) :
    fluxDiv (G - H) x = fluxDiv G x - fluxDiv H x := by
  simp only [fluxDiv, fluxRow_sub, derivCoord, fderiv_sub (hG _) (hH _),
    sub_apply, Finset.sum_sub_distrib]

private theorem flux_congr_at {G H : FluxField d m} {x : Point d}
    (h : G =ᶠ[𝓝 x] H) : fluxDiv G x = fluxDiv H x := by
  unfold fluxDiv derivCoord
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : fluxRow G i =ᶠ[𝓝 x] fluxRow H i := h.mono fun y hy => by
    unfold fluxRow
    rw [hy]
  rw [hr.fderiv_eq]

private theorem dirichlet_flux_difference (A : Coeff d m) {u g : Field d m} {U : Set (Point d)}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hg : ContDiffOn ℝ ∞ g U)
    {x : Point d} (hx : x ∈ U) :
    actOnGradient A (gradVec (u - g)) - (-actOnGradient A (gradVec g)) =ᶠ[𝓝 x]
      actOnGradient A (gradVec u) :=
  Filter.Eventually.mono (ho.mem_nhds hx) fun y hy => by
    have hf := fderiv_sub ((hu.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    ext i
    change (∑ j, ∑ β, A y i.1 j i.2 β * (fderiv ℝ (u - g) y (basis j)).ofLp β) -
        -(∑ j, ∑ β, A y i.1 j i.2 β * (fderiv ℝ g y (basis j)).ofLp β) =
          ∑ j, ∑ β, A y i.1 j i.2 β * (fderiv ℝ u y (basis j)).ofLp β
    simp only [hf, sub_apply, PiLp.sub_apply, mul_sub,
      Finset.sum_sub_distrib, sub_neg_eq_add, sub_add_cancel]

private theorem scalar_normalFlux (ν : Point d) (w : Field d m) (n : Point d → Point d)
    (x : Point d) :
    normalFlux n (fun y => vec fun (i, α) => ν i * w y α) x = inner ℝ ν (n x) • w x := by
  have hrow (i : Fin d) : fluxRow (fun y => vec fun (i, α) => ν i * w y α) i x =
      ν i • w x := by ext α; rfl
  simp only [normalFlux, hrow, smul_smul, ← Finset.sum_smul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]

/-- Quantitative physical lifts. The large-scale flat case can use a constant
normal multiplier, so the radius itself is unrestricted there. -/
public theorem prepare_boundary_data (k : ℕ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d},
      2 ≤ d → InDomainClass Ω D n → IsOpen D →
      ∀ (bc : BoundaryCondition) (b : Point d) (R a : ℝ) (A : Coeff d m)
        (f g u : Field d m) (F₀ G₀ : ℝ),
      let K := closure D ∩ Metric.closedBall b R
      0 < R → 0 < a → 0 ≤ F₀ → 0 ≤ G₀ →
      SmoothCoeffNear K A → ScaledCoeffBound k a K M A → SmoothNear K u →
      JetControl k a K F₀ f → JetControl (k+1) a K G₀ g →
      EqOn (ellipticOp A u) f (D ∩ Metric.ball b R) →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball b R) n A u g →
      (bc = .conormal → ∃ ν η, ‖ν‖ ≤ 1 ∧ JetControl (k+1) a K N η ∧
        ∀ x ∈ frontier D ∩ Metric.ball b R, η x * inner ℝ ν (n x) = 1) →
      ∃ (L ff : Field d m) (G : FluxField d m) (Bf Bg : ℝ),
        0 ≤ Bf ∧ 0 ≤ Bg ∧
        a ^ 2 * Bf + a * Bg ≤ C * (a ^ 2 * F₀ + boundaryAmplitude bc a G₀) ∧
        JetControl k a K (boundaryAmplitude bc a G₀) L ∧
        JetControl k a K Bf ff ∧ (∀ i, JetControl k a K Bg (fluxRow G i)) ∧
        PatchWeakEquation bc D b R A ff G (u - L) (gradVec (u - L)) := by
  let CD := (m : ℝ) * ((d : ℝ) * ((m : ℝ) * (2 ^ k * M)))
  let CN := (2 : ℝ) ^ (k + 1) * N
  let C := 1 + CD + ((d : ℝ) + 1) * CN
  have hCD : 0 ≤ CD := by positivity
  have hCN : 0 ≤ CN := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro Ω D n hd hD ho bc b R a A f g u F₀ G₀
  dsimp only
  intro hR ha hF₀ hG₀
    hAs hAb hu hf hg he ht hm
  let K := closure D ∩ Metric.closedBall b R
  have hDK : D ∩ Metric.ball b R ⊆ K := inter_subset_inter subset_closure Metric.ball_subset_closedBall
  have hbK : frontier D ∩ Metric.ball b R ⊆ K :=
    inter_subset_inter frontier_subset_closure Metric.ball_subset_closedBall
  cases bc with
  | dirichlet =>
    let G := -actOnGradient A (gradVec g)
    let Bg := CD * (a⁻¹ * G₀)
    have hG (i : Fin d) : JetControl k a K Bg (fluxRow G i) := by
      convert dirichlet_rows ha hM hAs hAb hg i using 1
      dsimp [Bg, CD]
      ring
    have hG' := smoothNear_flux_of_rows fun i => (hG i).1
    have hv := smoothNear_sub hu hg.1
    refine ⟨g, f, G, F₀, Bg, hF₀, by positivity, ?_,
      hg.mono (by omega) ha.le le_rfl Subset.rfl le_rfl, hf, hG,
      classicalPatch hd hD ho hR hv hf.1 hG' (smoothNear_sub
        (smoothNear_coefficient_flux hAs hv) hG') ?_ ?_ (by simp)⟩
    · have hscale : a * Bg = CD * G₀ := by dsimp [Bg]; field_simp
      simp only [boundaryAmplitude, hscale]
      have hC₁ : 1 ≤ C := by
        have : 0 ≤ ((d : ℝ) + 1) * CN := by positivity
        dsimp [C]; linarith
      have hCC : CD ≤ C := by
        have : 0 ≤ ((d : ℝ) + 1) * CN := by positivity
        dsimp [C]; linarith
      exact add_le_add (le_mul_of_one_le_left (by positivity) hC₁)
        (mul_le_mul_of_nonneg_right hCC hG₀) |>.trans_eq (by ring)
    · intro x hx
      obtain ⟨U, hU, hKU, huU⟩ := hu
      obtain ⟨V, hV, hKV, hgV⟩ := hg.1
      change -fluxDiv (actOnGradient A (gradVec (u - g)) - (-actOnGradient A (gradVec g))) x = f x
      rw [flux_congr_at (dirichlet_flux_difference A (hU.inter hV)
        (huU.mono inter_subset_left) (hgV.mono inter_subset_right)
        ⟨hKU (hDK hx), hKV (hDK hx)⟩), fluxDiv_act]
      exact he hx
    · intro _ x hx
      exact sub_eq_zero.mpr (ht hx)
  | conormal =>
    obtain ⟨ν, η, hν, hη, hηface⟩ := hm rfl
    let w := fun x => η x • g x
    let G : FluxField d m := fun y => vec fun (i, α) => ν i * w y α
    have hw : JetControl (k+1) a K (CN * G₀) w := hη.smul ha hN hg
    have hG (i : Fin d) : JetControl (k+1) a K (CN * G₀) (fluxRow G i) := by
      have hνi : |ν i| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le ν i).trans hν)
      exact (hw.const_smul (ν i)).mono le_rfl ha.le le_rfl Subset.rfl
        (mul_le_of_le_one_left (by positivity) hνi)
    let ff := f + fluxDiv G
    let Bg := CN * G₀
    let Bf := F₀ + (d : ℝ) * (a⁻¹ * Bg)
    have hff : JetControl k a K Bf ff := hf.add ha.le (div_bound ha hG)
    have hG' := smoothNear_flux_of_rows fun i => (hG i).1
    have hAu := smoothNear_coefficient_flux hAs hu
    refine ⟨0, ff, G, Bf, Bg, by positivity, by positivity, ?_, ?_, hff,
      fun i => (hG i).mono (by omega) ha.le le_rfl Subset.rfl le_rfl, ?_⟩
    · simp only [boundaryAmplitude]
      have hv : a ^ 2 * Bf + a * Bg = a ^ 2 * F₀ + ((d : ℝ) + 1) * CN * (a * G₀) := by
        dsimp [Bf, Bg]; field_simp; ring
      rw [hv, mul_add]
      have hc : 1 ≤ C := by
        have : 0 ≤ ((d : ℝ) + 1) * CN := by positivity
        dsimp [C]; linarith
      have hc' : ((d : ℝ) + 1) * CN ≤ C := by dsimp [C]; linarith
      exact add_le_add (le_mul_of_one_le_left (by positivity) hc)
        (mul_le_mul_of_nonneg_right hc' (by positivity))
    · exact JetControl.zero.mono le_rfl ha.le le_rfl Subset.rfl (by simp [boundaryAmplitude]; positivity)
    · simp only [sub_zero]
      refine classicalPatch hd hD ho hR hu hff.1 hG' (smoothNear_sub hAu hG') ?_
        (by simp) ?_
      · intro x hx
        apply Eq.trans (congrArg Neg.neg (fluxDiv_sub ?_ ?_))
          (by rw [neg_sub, ← neg_add_eq_sub, fluxDiv_act, he hx]; simp [ff])
        · intro i
          obtain ⟨U, hU, hKU, hAU⟩ := hAu
          exact ((contDiffOn_fluxRow hAU i).contDiffAt (hU.mem_nhds (hKU (hDK hx)))).differentiableAt
            (by simp)
        · exact fun i => ((hG i).smoothAt (hDK hx)).differentiableAt (by simp)
      · intro _ x hx
        change normalFlux n (actOnGradient A (gradVec u) - G) x = 0
        rw [normalFlux_sub, normalFlux_act, ht x hx, scalar_normalFlux]
        change g x - inner ℝ ν (n x) • (η x • g x) = 0
        rw [smul_smul, mul_comm, hηface x hx, one_smul, sub_self]

end BoundaryLayers.LocalPointwise
