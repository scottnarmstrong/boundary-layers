/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Rapid
public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Expansion.Parameters.Half
import BoundaryLayers.Proofs.Expansion.Parameters.Estimate
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Half-space problems with a parameter: all slow derivatives of the solution solve the problem with the
differentiated source. Expansion paper, Sections 4.3 and 6.4. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {U : Set (Point d)}

/-- The slow direction number `l`, measured with the length `lam`. -/
@[expose] public def slow (lam : ℝ) (l : Fin d) : Point d × Point d × ℝ := (lam • basis l, 0)

/-- A source and the solutions for all values of the slow variable. -/
public structure Family (A : Coeff d m) (ν : Point d) (U : Set (Point d)) (G : Fin d → LayerField d m)
    (W : LayerField d m) : Prop where
  rapid : ∀ i, Rapid U (G i)
  periodic : ∀ i, ∀ p ∈ U, ∀ t, Periodic fun y => G i (p, y, t)
  smooth : ContDiffOn ℝ ∞ W (slab U)
  solution : ∀ (lam : ℝ) (w : List (Fin d)), ∀ p ∈ U, HalfSolution A ν 0
    (fun i z => word (w.map (slow lam)) (G i) (p, z)) (fun z => word (w.map (slow lam)) W (p, z))

public theorem periodic_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    {f : Point d × Point d × ℝ → F} (hf : ∀ p ∈ U, ∀ t, Periodic fun y => f (p, y, t))
    (v : Point d × Point d × ℝ) : ∀ p ∈ U, ∀ t, Periodic fun y => fderiv ℝ f (p, y, t) v := by
  intro p hp t y c
  have he : (fun x => f (x + (0, lattice c, 0))) =ᶠ[𝓝 (p, y, t)] f := by
    filter_upwards [(isOpen_slab hU).mem_nhds (mem_slab.2 hp : (p, y, t) ∈ slab U)] with x hx
    have := hf x.1 (mem_slab.1 hx) x.2.2 x.2.1 c
    simpa [Prod.add_def] using this
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  have h' := congrArg (fun L => L v) h
  simpa [Prod.add_def] using h'

public theorem periodic_word {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    {f : Point d × Point d × ℝ → F} (hf : ∀ p ∈ U, ∀ t, Periodic fun y => f (p, y, t))
    (w : List (Point d × Point d × ℝ)) : ∀ p ∈ U, ∀ t, Periodic fun y => word w f (p, y, t) := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact periodic_dir hU ih v

public theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × Point d × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (slab U)) {p : Point d} (hp : p ∈ U) : ContDiff ℝ ∞ fun z => f (p, z) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => mem_slab.2 hp

public theorem slice_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × Point d × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (slab U)) {p : Point d} (hp : p ∈ U) : SmoothNear (cylinder d) fun z => f (p, z) :=
  ⟨univ, isOpen_univ, subset_univ _, (slice_smooth hf hp).contDiffOn⟩

private theorem locallyRapid {f : LayerField d m} (hf : Rapid U f) : LocallyRapid U f := by
  intro K hK _ r M
  obtain ⟨B, _, hB⟩ := hf.2 r M
  exact ⟨B, fun z hz i hi => JetBound.id_iff.1 hB i hi z ⟨hK hz.1, hz.2⟩⟩

private theorem solve {ell : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    {ν : Point d} (hν : ‖ν‖ = 1) (hU : IsOpen U) {G : Fin d → LayerField d m} (hG : ∀ i, Rapid U (G i))
    (hp : ∀ i, ∀ p ∈ U, ∀ t, Periodic fun y => G i (p, y, t)) :
    ∃ W : LayerField d m, ContDiffOn ℝ ∞ W (slab U) ∧ (∀ p t, Periodic fun y => W (p, y, t)) ∧ ∀ p ∈ U,
      HalfSolution A ν 0 (fun i z => G i (p, z)) (fun z => W (p, z)) ∧
      ∀ v : Point d, HalfSolution A ν 0 (fun i z => fderiv ℝ (G i) (p, z) (v, 0))
        (fun z => fderiv ℝ W (p, z) (v, 0)) := by
  obtain ⟨W, hW, hWp, hWs⟩ := Expansion.HalfParameter.proof ell A hd hE hA ν hν U hU
    (fun _ => (0 : Value m)) G ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (fun _ _ _ _ => rfl)
    fun i => ⟨(hG i).smoothNear hU, fun p hpU t _ => hp i p hpU t, locallyRapid (hG i)⟩
  obtain ⟨V, hV, hVp, hVW⟩ := exists_extension hU hW fun p _ t _ => hWp p t
  have hzero : ∀ (p v : Point d),
      (fun y => fderiv ℝ (fun _ : Point d × Point d => (0 : Value m)) (p, y) (v, 0)) = 0 := by
    intro p v
    funext y
    simp
  refine ⟨V, hV, hVp, fun p hpU => ⟨?_, fun v => ?_⟩⟩
  · exact Parameters.halfSolution_congr (hWs p hpU).1 (slice_near hV hpU) fun z hz => hVW ⟨hpU, hz⟩
  · have h1 := (hWs p hpU).2 v
    rw [hzero] at h1
    refine Parameters.halfSolution_congr h1 (slice_near (contDiffOn_dir (isOpen_slab hU) hV _) hpU) fun z hz => ?_
    have h2 := JetBound.iteratedFDeriv_eqOn_of_eqOn ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hV⟩ hW hVW
      (subset_closure_interior_depthSet hU) 1 (show (p, z) ∈ depthSet U from ⟨hpU, hz⟩)
    have h3 := congrArg (fun M => M fun _ => (v, 0)) h2
    simpa [iteratedFDeriv_one_apply] using h3

/-- Solutions for a rapidly decaying source which depends on the slow variable. -/
public theorem exists_family {ell : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) {ν : Point d} (hν : ‖ν‖ = 1) (hU : IsOpen U) {G : Fin d → LayerField d m}
    (hG : ∀ i, Rapid U (G i)) (hp : ∀ i, ∀ p ∈ U, ∀ t, Periodic fun y => G i (p, y, t)) :
    ∃ W : LayerField d m, Family A ν U G W ∧ ∀ p t, Periodic fun y => W (p, y, t) := by
  obtain ⟨W, hW, hWp, hWs⟩ := solve hd hE hA hν hU hG hp
  refine ⟨W, ⟨hG, hp, hW, fun lam w => ?_⟩, hWp⟩
  induction w with
  | nil => exact fun p hpU => (hWs p hpU).1
  | cons l w ih =>
    intro p hpU
    have hGw : ∀ i, Rapid U (word (w.map (slow lam)) (G i)) := fun i => (hG i).word hU _
    have hWw := contDiffOn_word (isOpen_slab hU) hW (w.map (slow lam))
    obtain ⟨V, hV, _, hVs⟩ := solve hd hE hA hν hU hGw fun i => periodic_word hU (hp i) _
    have hVW : EqOn V (word (w.map (slow lam)) W) (depthSet U) := by
      rintro ⟨q, z⟩ hz
      exact Expansion.HalfUnique.proof ell A hd hE hA ν hν 0 _ _ _ (fun i => slice_near (hGw i).1 hz.1)
        (hVs q hz.1).1 (ih q hz.1) hz.2
    have h1 := (hVs p hpU).2 (lam • basis l)
    refine Parameters.halfSolution_congr h1 (slice_near (contDiffOn_dir (isOpen_slab hU) hWw _) hpU)
      fun z hz => ?_
    have h2 := JetBound.iteratedFDeriv_eqOn_of_eqOn
      ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hWw⟩ ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hV⟩
      hVW.symm (subset_closure_interior_depthSet hU) 1 (show (p, z) ∈ depthSet U from ⟨hpU, hz⟩)
    have h3 := congrArg (fun M => M fun _ => slow lam l) h2
    simp only [iteratedFDeriv_one_apply] at h3
    exact h3

/-! ## Slices and slow words -/

public theorem jet_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U)) {lam : ℝ} {r : ℕ}
    {B : Point d × Point d × ℝ → ℝ} (h : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) B f)
    {p : Point d} (hp : p ∈ U) :
    JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => B (p, z)) fun z => f (p, z) :=
  (h.slowScale_snd ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hf⟩ p).mono_set fun _ hz => ⟨hp, hz⟩

public theorem norm_basis (l : Fin d) : ‖(basis l : Point d)‖ = 1 := by simp [basis]

/-- Slow derivatives cost one order each. -/
public theorem jet_slow_word {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U)) {lam : ℝ} {r : ℕ}
    {B : Point d × Point d × ℝ → ℝ} (w : List (Fin d))
    (h : JetBound (slowScale d (Point d × ℝ) lam) (r + w.length) (depthSet U) B f) :
    JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) B (word (w.map (slow lam)) f) := by
  have hm : w.map (slow lam) = (w.map fun l => ((basis l, 0) : Point d × Point d × ℝ)).map
      (slowScale d (Point d × ℝ) lam) := by
    rw [List.map_map]
    rfl
  rw [hm]
  refine jet_word (isOpen_slab hU) depthSet_subset_slab hf _ (fun v hv => ?_) (by rwa [List.length_map])
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 hv
  simp [Prod.norm_def, norm_basis]

/-- The coordinate basis of the space of all variables. -/
@[expose] public def allBasis (d : ℕ) : Module.Basis (Fin d ⊕ Fin d ⊕ Unit) ℝ (Point d × Point d × ℝ) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ))

public theorem allBasis_slow (l : Fin d) : allBasis d (Sum.inl l) = (basis l, 0) := by
  simp [allBasis, basis]

public theorem allBasis_phase (l : Fin d) : allBasis d (Sum.inr (Sum.inl l)) = (0, basis l, 0) := by
  simp [allBasis, basis]

public theorem allBasis_depth : allBasis d (Sum.inr (Sum.inr ())) = (0, 0, 1) := by
  simp [allBasis]

/-- Bounds in `(y,t)` for all slow derivatives give bounds in all variables. -/
public theorem jet_of_slow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U)) (lam : ℝ) (r : ℕ)
    {B : Point d × Point d × ℝ → ℝ}
    (h : ∀ w : List (Fin d), w.length ≤ r → ∀ p ∈ U, JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d)
      (fun z => B (p, z)) fun z => word (w.map (slow lam)) f (p, z)) :
    JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
      (fun z => (JetBound.basisConstant (allBasis d) * (1 + Fintype.card (Fin d))) ^ r * B z) f := by
  classical
  refine jet_of_words (allBasis d) (slowScale d (Point d × ℝ) lam)
    (ContinuousLinearMap.inr ℝ (Point d) (Point d × ℝ)) (slow lam)
    (Sum.elim (fun _ => 0) (Sum.elim (fun j => (basis j, 0)) fun _ => (0, 1)))
    (Sum.elim (fun l k => if k = l then 1 else 0) fun _ _ => 0) ?_ ?_ ?_ (isOpen_slab hU) depthSet_subset_slab
    r f hf ?_
  · rintro (l | j | u) <;> simp [Prod.norm_def, norm_basis]
  · rintro (l | j | u) k
    · by_cases hk : k = l <;> simp [hk]
    · simp
    · simp
  · rintro (l | j | u)
    · rw [allBasis_slow]
      simp [slowScale, slow]
    · rw [allBasis_phase]
      simp [slowScale]
    · rw [show u = () from rfl, allBasis_depth]
      simp [slowScale]
  · rintro w hw ⟨p, z⟩ hz n hn
    have h1 := JetBound.id_iff.1 (h w hw p hz.1) n hn z hz.2
    have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => word (w.map (slow lam)) f (p, z)) n z 0
    rw [add_zero] at h2
    rw [← h2] at h1
    have h3 : (fun x : Point d × ℝ => word (w.map (slow lam)) f ((p, z) + ContinuousLinearMap.inr ℝ (Point d) _ x)) =
        fun x => word (w.map (slow lam)) f (p, z + x) := by
      funext x
      simp [Prod.add_def]
    rw [h3]
    exact h1

public theorem slowScale_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    slowScale d E 1 = ContinuousLinearMap.id ℝ (Point d × E) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp [slowScale]

end BoundaryLayers.LayerNext
