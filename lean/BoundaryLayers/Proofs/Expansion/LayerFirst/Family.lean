/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.LayerFirst.Slices
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Expansion.Parameters.Abstract
import BoundaryLayers.Proofs.Expansion.Parameters.Half
import BoundaryLayers.Proofs.Expansion.Parameters.Periodic
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion

/-! Families of half-space solutions depending on the slow point: derivatives in the slow point, limits and the
smoothness of the limits. Expansion paper, Lemma 6.2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d m : ℕ}

/-- A family of solutions of the homogeneous problem, parametrized by the slow point in `U`. -/
public structure Family (A : Coeff d m) (ν : Point d) (U : Set (Point d)) (h : Point d × Point d → Value m)
    (W : LayerField d m) : Prop where
  hs : ContDiffOn ℝ ∞ h (U ×ˢ univ)
  hp : ∀ p ∈ U, Periodic fun y => h (p, y)
  Ws : SmoothNear (depthSet U) W
  Wp : ∀ p t, Periodic fun y => W (p, y, t)
  sol : ∀ p ∈ U, HalfSolution A ν (fun y => h (p, y)) 0 (fun z => W (p, z))
  bdd : ∀ j, ∃ K, ∀ z ∈ U ×ˢ (univ : Set (Point d)), ‖iteratedFDeriv ℝ j h z‖ ≤ K

/-- The limit of the solution in the variables `θ = y + t ν`. -/
@[expose] public def βf (ν : Point d) (W : LayerField d m) (q : Point d × Point d) : Value m :=
  limUnder atTop fun t : ℝ => W (q.1, q.2 - t • ν, t)

/-- The solution minus its tail. -/
@[expose] public def Zf (ν : Point d) (W : LayerField d m) (z : Point d × Point d × ℝ) : Value m :=
  W z - βf ν W (z.1, z.2.1 + z.2.2 • ν)

/-- `D W`, component `i`, computed on the slices. -/
@[expose] public def Df (ν : Point d) (i : Fin d) (W : LayerField d m) : LayerField d m :=
  dfast [((basis i, -ν i) : Point d × ℝ)] W

public theorem smoothNear_slice {U : Set (Point d)} {F : LayerField d m} (hF : SmoothNear (depthSet U) F)
    {p : Point d} (hp : p ∈ U) : SmoothNear (cylinder d) fun w => F (p, w) := by
  obtain ⟨O, hO, hs, hF⟩ := hF
  refine ⟨Prod.mk p ⁻¹' O, hO.preimage (by fun_prop), fun w hw => hs ⟨hp, hw⟩, ?_⟩
  exact hF.comp (contDiff_prodMk_right p).contDiffOn fun _ h => h

public theorem cylinder_subset_closure_interior : cylinder d ⊆ closure (interior (cylinder d)) := by
  have e : cylinder d = univ ×ˢ Ici (0 : ℝ) := by
    ext z
    simp [cylinder]
  rw [e, interior_prod_eq, interior_univ, interior_Ici, closure_prod_eq, closure_univ, closure_Ioi]

public theorem phaseD_eqOn {ν : Point d} {i : Fin d} {u v : LiftFunction d m} (su : SmoothNear (cylinder d) u)
    (sv : SmoothNear (cylinder d) v) (h : EqOn u v (cylinder d)) :
    EqOn (phaseD ν i u) (phaseD ν i v) (cylinder d) := by
  intro z hz
  have h1 := JetBound.iteratedFDeriv_eqOn_of_eqOn su sv h cylinder_subset_closure_interior 1 hz
  have h2 := congrArg (fun L => L fun _ => ((basis i, -ν i) : Point d × ℝ)) h1
  unfold phaseD
  simpa only [iteratedFDeriv_one_apply] using h2

public theorem halfSolution_congr {A : Coeff d m} {ν : Point d} {h : Field d m} {u v : LiftFunction d m}
    (hu : HalfSolution A ν h 0 u) (sv : SmoothNear (cylinder d) v) (huv : EqOn u v (cylinder d)) :
    HalfSolution A ν h 0 v := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  have hD : ∀ i, EqOn (phaseD ν i u) (phaseD ν i v) (cylinder d) := fun i => phaseD_eqOn hu.smooth sv huv
  refine ⟨sv, fun t ht y k => ?_, fun i => ?_, fun y t ht => ?_, fun y => ?_⟩
  · have e : ∀ x, v (x, t) = u (x, t) := fun x => (huv (show (x, t) ∈ cylinder d from ht)).symm
    simp only [e]
    exact hu.periodic t ht y k
  · refine (memLp_congr_ae ?_).1 (hu.energy i)
    have h := (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
      (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h] with z hz
    exact hD i (le_of_lt (mem_Ioi.1 hz))
  · have hO : IsOpen {z : Point d × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
    rw [← hu.equation y t ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold phaseD
    refine DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_) ((basis i, -ν i) : Point d × ℝ)
    filter_upwards [hO.mem_nhds (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
    have e : (fun j => phaseD ν j v z) = fun j => phaseD ν j u z :=
      funext fun j => (hD j (le_of_lt hz)).symm
    unfold phaseD at e
    simp only [e]
  · rw [← hu.trace y]
    exact (huv (show (y, (0 : ℝ)) ∈ cylinder d by simp [cylinder])).symm

public theorem halfSolution_zero (A : Coeff d m) (ν : Point d) : HalfSolution A ν 0 0 0 := by
  have h0 : ∀ i, phaseD ν i (0 : LiftFunction d m) = 0 := by
    intro i
    funext z
    simp [phaseD]
  have hact : ∀ a : Tensor d m, act a (fun _ => 0) = fun _ => 0 := by
    intro a
    funext i
    ext α
    simp [act, vec]
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun t _ y k => rfl, fun i => ?_,
    fun y t _ => ?_, fun y => rfl⟩
  · rw [h0]
    exact MemLp.zero
  · refine Finset.sum_eq_zero fun i _ => ?_
    have e : (fun z : Point d × ℝ => act (A z.1) (fun j => phaseD ν j (0 : LiftFunction d m) z) i +
        (0 : Fin d → LiftFunction d m) i z) = 0 := by
      funext z
      simp only [h0, Pi.zero_apply, hact, add_zero]
    rw [e, h0]
    rfl

/-- The derivatives in the slow point of a family are a family. -/
public theorem Family.deriv {ell : ℝ} {A : Coeff d m} {ν : Point d}
    {U : Set (Point d)} {h : Point d × Point d → Value m} {W : LayerField d m} (hd : 2 ≤ d)
    (he : Elliptic ell A) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1) (hU : IsOpen U)
    (F : Family A ν U h W) (v : Point d) :
    Family A ν U (fun z => fderiv ℝ h z (v, 0)) (fun z => fderiv ℝ W z (v, 0)) := by
  have hUo : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  obtain ⟨V, sV, -, hV⟩ := Expansion.HalfParameter.proof ell A hd he hA ν hν U hU h 0 ⟨_, hUo, Subset.rfl, F.hs⟩ F.hp
    (fun i => by
      refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun p _ t _ y k => rfl, ?_⟩
      intro K _ _ r M
      refine ⟨0, fun z _ j _ => ?_⟩
      have e : iteratedFDeriv ℝ j ((0 : Fin d → LayerField d m) i) z = 0 :=
        congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ)) z
      rw [e]
      simp)
  have eVW : ∀ p ∈ U, EqOn (fun w => V (p, w)) (fun w => W (p, w)) (cylinder d) := by
    intro p hp
    exact Expansion.HalfUnique.proof ell A hd he hA ν hν (fun y => h (p, y)) 0 _ _
      (fun _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) (hV p hp).1 (F.sol p hp)
  have Ws' : SmoothNear (depthSet U) fun z => fderiv ℝ W z (v, 0) := F.Ws.fderiv_apply _
  have hslow : ∀ {G : LayerField d m}, SmoothNear (depthSet U) G → ∀ p ∈ U, ∀ w ∈ cylinder d,
      fderiv ℝ G (p, w) (v, 0) = fderiv ℝ (fun q => G (q, w)) p v := by
    intro G sG p hp w hw
    have hd : DifferentiableAt ℝ G (p, w) :=
      (sG.contDiffAt_infty (show (p, w) ∈ depthSet U from ⟨hp, hw⟩)).differentiableAt (by simp)
    have h2 := hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p w)
    rw [show (fun q => G (q, w)) = G ∘ fun q => (q, w) from rfl, h2.fderiv]
    rfl
  refine ⟨?_, ?_, Ws', ?_, ?_, ?_⟩
  · exact (F.hs.fderiv_of_isOpen hUo (by simp)).clm_apply contDiffOn_const
  · exact Parameters.periodic_paramD hU F.hp v
  · intro p t y k
    have e : (fun x : Point d × Point d × ℝ => W (x + (0, lattice k, 0))) = W := by
      funext x
      have := F.Wp x.1 x.2.2 x.2.1 k
      simpa [Prod.add_def] using this
    have h1 := congrArg (fun G => fderiv ℝ G (p, y, t)) e
    simp only [fderiv_comp_add_right] at h1
    have h2 := congrArg (fun L => L ((v, 0) : Point d × Point d × ℝ)) h1
    simpa [Prod.add_def] using h2
  · intro p hp
    refine halfSolution_congr (u := fun w => fderiv ℝ V (p, w) (v, 0)) ?_
      (smoothNear_slice Ws' hp) fun w hw => ?_
    · have h0 : (fun (i : Fin d) (z : Point d × ℝ) => fderiv ℝ ((0 : Fin d → LayerField d m) i) (p, z) (v, 0))
          = 0 := by
        funext i z
        simp
      have := (hV p hp).2 v
      rwa [h0] at this
    · change fderiv ℝ V (p, w) (v, 0) = fderiv ℝ W (p, w) (v, 0)
      rw [hslow sV p hp w hw, hslow F.Ws p hp w hw]
      refine DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_) v
      filter_upwards [hU.mem_nhds hp] with q hq using eVW q hq hw
  · intro j
    obtain ⟨K, hK⟩ := F.bdd (j + 1)
    refine ⟨‖((v, 0) : Point d × Point d)‖ * K, fun z hz => ?_⟩
    have hz' : ContDiffAt ℝ ∞ (fderiv ℝ h) z :=
      (F.hs.contDiffAt (hUo.mem_nhds hz)).fderiv_right (by simp)
    refine (norm_iteratedFDeriv_clm_apply_const (N := ∞) hz' (by exact_mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hK z hz) (norm_nonneg _)

/-! ### Bounds of the data -/

/-- A scaled bound of all derivatives bounds the derivatives in the phase. -/
public theorem norm_dfast_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Point d)}
    (hU : IsOpen U) {G : Point d × E → Value m} (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ)) {lam Θ : ℝ} {n : ℕ}
    (hb : JetBound (slowScale d E lam) n (U ×ˢ univ) (fun _ => Θ) G) {f : List E} (hf : ∀ g ∈ f, ‖g‖ ≤ 1)
    (hn : f.length ≤ n) {z : Point d × E} (hz : z ∈ U ×ˢ (univ : Set E)) : ‖dfast f G z‖ ≤ Θ := by
  have hUo : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have e : ∀ f : List E, EqOn (dfast f G) (ds (f.map fun g => ((0, g) : Point d × E)) G) (U ×ˢ univ) := by
    intro f
    induction f with
    | nil => exact fun _ _ => rfl
    | cons g f ih =>
      intro y hy
      rw [dfast_cons_eqOn hUo (dfast_contDiffOn hUo hG f) g hy]
      refine DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_) ((0, g) : Point d × E)
      filter_upwards [hUo.mem_nhds hy] with x hx using ih hx
  rw [e f hz, ds_eq_iteratedFDeriv hUo hG _ hz]
  set f' := f.map fun g => ((0, g) : Point d × E) with hf'
  have hlen : f'.length ≤ n := by simpa [hf'] using hn
  have h1 := hb f'.length hlen z hz
  have h2 : ∀ k : Fin f'.length, slowScale d E lam (f'.get k) = f'.get k ∧ ‖f'.get k‖ ≤ 1 := by
    intro k
    obtain ⟨g, hg, hgk⟩ := List.mem_map.1 (List.get_mem f' k)
    rw [← hgk]
    exact ⟨by simp [slowScale], by simpa [Prod.norm_def] using hf g hg⟩
  have h3 : iteratedFDeriv ℝ f'.length G z f'.get =
      (iteratedFDeriv ℝ f'.length G z).compContinuousLinearMap (fun _ => slowScale d E lam) f'.get := by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun k => (h2 k).1.symm)
  rw [h3]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h1
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => (h2 k).2

public theorem cellDerivs_eq_ds (w : List (Fin d)) (u : Field d m) : cellDerivs w u = ds (w.map basis) u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, derivCoord, ih, List.map_cons, ds]

public theorem norm_basis_le (i : Fin d) : ‖basis i‖ ≤ 1 := by simp [basis]

public theorem cellJetBound_of {U : Set (Point d)} (hU : IsOpen U) {h : Point d × Point d → Value m}
    (hs : ContDiffOn ℝ ∞ h (U ×ˢ univ)) {lam Θ : ℝ} {n : ℕ}
    (hb : JetBound (slowScale d (Point d) lam) n (U ×ˢ univ) (fun _ => Θ) h) {p : Point d} (hp : p ∈ U) :
    CellJetBound n Θ fun y => h (p, y) := by
  intro w hw x
  rw [cellDerivs_eq_ds]
  refine norm_dfast_le hU hs hb (f := w.map basis) ?_ (by simpa using hw) (z := (p, x)) ⟨hp, mem_univ _⟩
  intro g hg
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  exact norm_basis_le i

public theorem slowScale_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    slowScale d E 1 = ContinuousLinearMap.id ℝ (Point d × E) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp [slowScale]

/-- The data of a family have a common bound of all derivatives up to a given order. -/
public theorem Family.exists_bound {A : Coeff d m} {ν : Point d} {U : Set (Point d)}
    {h : Point d × Point d → Value m} {W : LayerField d m} (F : Family A ν U h W) (n : ℕ) :
    ∃ Θ : ℝ, 0 ≤ Θ ∧ JetBound (slowScale d (Point d) 1) n (U ×ˢ univ) (fun _ => Θ) h := by
  choose K hK using F.bdd
  refine ⟨∑ j ∈ Finset.range (n + 1), |K j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [slowScale_one, JetBound.id_iff]
  intro j hj z hz
  refine (hK j z hz).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

end BoundaryLayers.LayerFirst
