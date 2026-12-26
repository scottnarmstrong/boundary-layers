/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothNear_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → F} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

private theorem fixed_domain_class (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal := by
  left
  exact ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem affine_contDiff (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (affine k β) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul (contDiff_const (c := basis β))

private theorem oscillating_smooth {A : Coeff d m} (hA : SmoothCoefficients A) (ε : ℝ) :
    ∀ i j α β, ContDiff ℝ ∞ (fun x => oscillating A ε x i j α β) :=
  fun i j α β => (hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)

private theorem oscillating_elliptic {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (ε : ℝ) : Elliptic ell (oscillating A ε) :=
  ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩

private theorem smooth_on_bulk_integrable (Ω : Domain d) {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) : Integrable u (bulk Ω) := by
  obtain ⟨S, _, hS, hu⟩ := hu
  exact (hu.continuousOn.mono hS |>.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure)).mono_set
    subset_closure

private theorem bulk_mass_pos (Ω : Domain d) : 0 < (bulk Ω univ).toReal := by
  obtain ⟨ρ, hρ, heq, _⟩ := Ω.definingFunction
  have hopen : IsOpen Ω.interior := by
    rw [heq]
    exact isOpen_lt hρ.continuous continuous_const
  rw [bulk, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (hopen.measure_pos volume Ω.nonempty).ne'
    Ω.bounded.measure_lt_top.ne

private theorem derivCoord_sub_const {u : Field d m} (c : Value m) {x : Point d}
    (i : Fin d) :
    derivCoord i (fun y => u y - c) x = derivCoord i u x := by
  unfold derivCoord
  rw [fderiv_sub_const c]

private theorem affine_flux_compat (hdiv : DomainDivergence.Stmt) (Ω : Domain d)
    (hd : 2 ≤ d) (H : Tensor d m) (k : Fin d) (β : Fin m) :
    (∫ x, normalFlux Ω.normal (affineFlux H k β) x ∂surface Ω) = 0 := by
  have h := (hdiv Ω Ω.interior Ω.normal hd (fixed_domain_class Ω) (affineFlux H k β)
    (smoothNear_of_contDiff contDiff_const) (.inl Ω.bounded)).2.2
  have hz : fluxDiv (affineFlux H k β) = 0 := by
    funext x
    unfold fluxDiv
    apply Finset.sum_eq_zero
    intro i _
    change fderiv ℝ (fun _ : Point d => vec fun α => H i k α β) x (basis i) = 0
    simp
  rw [hz] at h
  simpa [domainSurface, surface, boundary] using h.symm

private theorem affine_datum_smooth (Ω : Domain d) (H : Tensor d m) (k : Fin d)
    (β : Fin m) : SmoothNear (boundary Ω) (normalFlux Ω.normal (affineFlux H k β)) := by
  obtain ⟨S, hSo, hS, hn⟩ := Ω.smoothNormal
  refine ⟨S, hSo, hS, ?_⟩
  unfold normalFlux
  apply ContDiffOn.sum
  intro i _
  change ContDiffOn ℝ ∞ (fun x => Ω.normal x i • vec (fun α => H i k α β)) S
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hn).smul
    (contDiffOn_const (c := vec fun α => H i k α β))

private theorem coeff_bound (Ω : Domain d) {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β)) :
    ∃ M ≥ 0, ScaledCoeffBound 0 1 Ω.interior M A := by
  classical
  have hcompact : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  have hb (a : Fin d × Fin d × Fin m × Fin m) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ω.interior, ‖A x a.1 a.2.1 a.2.2.1 a.2.2.2‖ ≤ B := by
    obtain ⟨B, hB⟩ := hcompact.bddAbove_image
      (hA a.1 a.2.1 a.2.2.1 a.2.2.2).continuous.norm.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx =>
      (hB ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hbound using hb
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hB a), ?_⟩
  intro i j α β l hl x hx
  have : l = 0 := Nat.eq_zero_of_le_zero hl
  subst l
  simpa using (hbound (i, j, α, β) x hx).trans
    (Finset.single_le_sum (f := B) (fun a _ => hB a) (Finset.mem_univ (i, j, α, β)))

/-- KLS L117–140, AKMP L1034–1043, SZ16 L508–522 and SLN L12409–12432. -/
public theorem BdryCorrectorExists.of_inputs (hsolve : BoundedSmoothSolve.Stmt) :
    BdryCorrectorExists.Stmt := by
  classical
  intro d m Ω A ell χ H hd hE hA hχ ε _hε _hε₁ bc
  obtain ⟨M, hM, hb⟩ := coeff_bound Ω (oscillating_smooth hA ε)
  obtain ⟨_, _, hsolve⟩ := hsolve (m := m) Ω ell M hd hE.1 hM
  have hsA : SmoothCoeffNear (closure Ω.interior) (oscillating A ε) :=
    fun i j α β => smoothNear_of_contDiff (oscillating_smooth hA ε i j α β)
  have hzero : SmoothNear (closure Ω.interior) (0 : Field d m) :=
    smoothNear_of_contDiff contDiff_const
  have hcolumn (k : Fin d) (β : Fin m) :
      ∃ u : Field d m, SmoothNear (closure Ω.interior) u ∧
        EqOn (ellipticOp (oscillating A ε) u) 0 Ω.interior ∧
        HasBoundaryCondition bc (boundary Ω) Ω.normal (oscillating A ε) u
          (match bc with
          | .dirichlet => affine k β
          | .conormal => normalFlux Ω.normal (affineFlux H k β)) ∧
        (bc = .conormal →
          Integrable (fun x => u x - affineCell χ ε k β x) (bulk Ω) ∧
          (∫ x, u x - affineCell χ ε k β x ∂bulk Ω) = 0) := by
    cases bc with
    | dirichlet =>
      obtain ⟨u, hu, heq, hbc, _⟩ := hsolve (oscillating A ε) .dirichlet 0 (affine k β)
        (oscillating_elliptic hE ε) hsA hb hzero (smoothNear_of_contDiff (affine_contDiff k β))
        (by intro h; cases h)
      exact ⟨u, hu, heq, hbc, by intro h; cases h⟩
    | conormal =>
      obtain ⟨u, hu, heq, hbc, hmean, _⟩ := hsolve (oscillating A ε) .conormal 0
        (normalFlux Ω.normal (affineFlux H k β)) (oscillating_elliptic hE ε) hsA hb hzero
        (affine_datum_smooth Ω H k β) (by
          intro _
          simpa using affine_flux_compat DomainDivergence.proof Ω hd H k β)
      have hac : ContDiff ℝ ∞ (affineCell χ ε k β) :=
        (affine_contDiff k β).add (((hχ k β).1.comp (contDiff_id.const_smul ε⁻¹)).const_smul ε)
      let w := fun x => u x - affineCell χ ε k β x
      have hw : Integrable w (bulk Ω) :=
        (hmean rfl).1.sub (smooth_on_bulk_integrable Ω (smoothNear_of_contDiff hac))
      let c := (bulk Ω univ).toReal⁻¹ • (∫ x, w x ∂bulk Ω)
      have hvol := bulk_mass_pos Ω
      have : IsFiniteMeasure (bulk Ω) := ⟨by
        simpa [bulk] using Ω.bounded.measure_lt_top (μ := volume)⟩
      have hc : Integrable (fun _ : Point d => c) (bulk Ω) := integrable_const c
      obtain ⟨S, hSo, hS, hSu⟩ := hu
      have hflux i : flux (oscillating A ε) (fun x => u x - c) i =
          flux (oscillating A ε) u i := by
        funext x
        simp only [flux, derivCoord_sub_const c]
      refine ⟨fun x => u x - c, ⟨S, hSo, hS, hSu.sub contDiffOn_const⟩, ?_, ?_, ?_⟩
      · intro x hx
        simpa only [ellipticOp, hflux] using heq hx
      · intro x hx
        simpa only [conormal, hflux] using hbc x hx
      · intro _
        have hrewrite : (fun x => u x - c - affineCell χ ε k β x) = fun x => w x - c := by
          funext x
          dsimp [w]
          abel
        rw [hrewrite]
        refine ⟨hw.sub hc, ?_⟩
        rw [integral_sub hw hc, integral_const, Measure.real, show
          (bulk Ω univ).toReal • c = ∫ x, w x ∂bulk Ω by
            simp [c, smul_smul, ne_of_gt hvol], sub_self]
  choose U hU using hcolumn
  exact ⟨U, hU⟩

end BoundaryLayers
