/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Defs.Expansion.Recursion
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Expansion.Stages.Basic
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.Main

/-! The cell problem and the homogenized problem of one order of the recursion, for existence and uniqueness.
Expansion paper, Section 2.3, Steps 2 and 3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Solvable

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## Calculus of two-scale fields -/

/-- A two-scale field which is smooth and periodic in the phase over the slow set `U`. -/
public structure Nice (U : Set (Point d)) (K : TwoScale d m) : Prop where
  smooth : ContDiffOn ℝ ∞ K (U ×ˢ univ)
  periodic : ∀ x ∈ U, Periodic fun y => K (x, y)

public theorem Nice.mono {U V : Set (Point d)} {K : TwoScale d m} (h : Nice U K) (hV : V ⊆ U) : Nice V K :=
  ⟨h.smooth.mono (prod_mono hV Subset.rfl), fun x hx => h.periodic x (hV hx)⟩

public theorem nice_zero (U : Set (Point d)) : Nice U (0 : TwoScale d m) :=
  ⟨contDiffOn_const, fun _ _ _ _ => rfl⟩

public theorem Nice.add {U : Set (Point d)} {K L : TwoScale d m} (hK : Nice U K) (hL : Nice U L) :
    Nice U (fun z => K z + L z) :=
  ⟨hK.smooth.add hL.smooth, fun x hx y c => congrArg₂ (· + ·) (hK.periodic x hx y c) (hL.periodic x hx y c)⟩

public theorem Nice.smul {U : Set (Point d)} {K : TwoScale d m} (hK : Nice U K) (c : ℝ) :
    Nice U (fun z => c • K z) :=
  ⟨hK.smooth.const_smul c, fun x hx y k => congrArg (c • ·) (hK.periodic x hx y k)⟩

public theorem nice_sum {ι : Type*} (s : Finset ι) {U : Set (Point d)} {K : ι → TwoScale d m}
    (hK : ∀ i ∈ s, Nice U (K i)) : Nice U (fun z => ∑ i ∈ s, K i z) :=
  ⟨ContDiffOn.sum fun i hi => (hK i hi).smooth,
    fun x hx y c => Finset.sum_congr rfl fun i hi => (hK i hi).periodic x hx y c⟩

private theorem fderiv_periodic {U : Set (Point d)} (hU : IsOpen U) {K : TwoScale d m} (hK : Nice U K)
    {x : Point d} (hx : x ∈ U) (y : Point d) (c : Fin d → ℤ) :
    fderiv ℝ K (x, y + lattice c) = fderiv ℝ K (x, y) := by
  have he : (fun z => K (z + (0, lattice c))) =ᶠ[𝓝 (x, y)] K := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with z hz
    have := hK.periodic z.1 hz z.2 c
    simpa [Prod.add_def] using this
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  simpa [Prod.add_def] using h

private theorem Nice.fderiv_apply {U : Set (Point d)} (hU : IsOpen U) {K : TwoScale d m} (hK : Nice U K)
    (w : Point d × Point d) : Nice U (fun z => fderiv ℝ K z w) :=
  ⟨(hK.smooth.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const,
    fun x hx y c => congrArg (fun L => L w) (fderiv_periodic hU hK hx y c)⟩

public theorem Nice.slowD {U : Set (Point d)} (hU : IsOpen U) {K : TwoScale d m} (hK : Nice U K) (i : Fin d) :
    Nice U (BoundaryLayers.slowD i K) := hK.fderiv_apply hU _

public theorem Nice.fastD {U : Set (Point d)} (hU : IsOpen U) {K : TwoScale d m} (hK : Nice U K) (i : Fin d) :
    Nice U (BoundaryLayers.fastD i K) := hK.fderiv_apply hU _

public theorem nice_act {U : Set (Point d)} {A : Coeff d m} (hA : SmoothCoefficients A)
    {G : Fin d → TwoScale d m} (hG : ∀ k, Nice U (G k)) (i : Fin d) :
    Nice U (fun z => act (A z.2) (fun k => G k z) i) := by
  refine ⟨?_, fun x hx y c => ?_⟩
  · refine contDiffOn_euclidean.mpr fun α => ?_
    change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.2 i j α β * G j z β) (U ×ˢ univ)
    refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
    exact ((hA.2 i j α β).comp contDiff_snd).contDiffOn.mul (contDiffOn_euclidean.mp (hG j).smooth β)
  · have h1 : A (y + lattice c) = A y := hA.1 y c
    have h2 : (fun k => G k (x, y + lattice c)) = fun k => G k (x, y) :=
      funext fun k => (hG k).periodic x hx y c
    simp only [h1, h2]

private theorem act_add (A : Tensor d m) (G H : Fin d → Value m) (i : Fin d) :
    act A (fun k => G k + H k) i = act A G i + act A H i := by
  unfold act vec
  rw [← WithLp.toLp_add]
  congr 1
  funext α
  simp only [Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-! ## Averages over the cell -/

private theorem contDiffOn_average'
    {U : Set (Point d × Point d)} (hU : IsOpen U) {O : Set (Point d)} (hO : IsOpen O) (hOU : ∀ x ∈ O, ∀ y, (x, y) ∈ U)
    (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (h : Point d × Point d → F),
      ContDiffOn ℝ ∞ h U → ContDiffOn ℝ n (fun x => average fun y => h (x, y)) O := by
  induction n with
  | zero =>
    intro F _ _ h hh
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (Stages.continuousAt_average hU hh (hOU x hx)).continuousWithinAt
  | succ n ih =>
    intro F _ _ h hh
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun x hx =>
      (Stages.hasFDerivAt_average hU hh (hOU x hx)).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih _ (fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d)))
      ((hh.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const)).congr fun x hx => ?_
    exact (Stages.hasFDerivAt_average hU hh (hOU x hx)).2.fderiv

public theorem contDiffOn_average {U : Set (Point d)} (hU : IsOpen U) {h : TwoScale d m}
    (hh : ContDiffOn ℝ ∞ h (U ×ˢ univ)) : ContDiffOn ℝ ∞ (fun x => average fun y => h (x, y)) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_average' (hU.prod isOpen_univ) hU (fun x hx y => ⟨hx, mem_univ y⟩) n _ h hh

public theorem Nice.slice {U : Set (Point d)} (hU : IsOpen U) {K : TwoScale d m} (hK : Nice U K)
    {x : Point d} (hx : x ∈ U) : ContDiff ℝ ∞ (fun y => K (x, y)) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (hK.smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds (show (x, y) ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

public theorem integrable_cell {f : Point d → Value m} (hf : Continuous f) : Integrable f (torus d) := by
  have h := hf.continuousOn.integrableOn_compact (μ := volume) (Parameters.isCompact_unitBox d)
  exact h.mono_set fun y hy i => Ico_subset_Icc_self (hy i)

private theorem average_sub_average {f : Point d → Value m} (hf : Continuous f) :
    average (fun y => f y - average f) = 0 := by
  have h1 : (torus d).real univ = 1 := by
    rw [measureReal_def, (TorusQuotientMeasure.proof d).2, ENNReal.toReal_one]
  have : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; exact ENNReal.one_lt_top⟩
  unfold average
  rw [integral_sub (integrable_cell hf) (integrable_const _), integral_const, h1, one_smul, sub_self]

/-! ## Derivatives in one variable -/

public theorem fastD_eq {K : TwoScale d m} {x y : Point d} (h : DifferentiableAt ℝ K (x, y)) (i : Fin d) :
    fastD i K (x, y) = derivCoord i (fun y => K (x, y)) y := by
  have h2 : fderiv ℝ (fun y => K (x, y)) y =
      (fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inr ℝ (Point d) (Point d)) :=
    (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
  unfold fastD derivCoord
  rw [h2]
  rfl

/-! ## The cell problem -/

/-- The flux `A (∇ₓK + ∇_y c)`. -/
@[expose] public def cellFlux (A : Coeff d m) (K c : TwoScale d m) (i : Fin d) : TwoScale d m :=
  fun z => act (A z.2) (fun k => BoundaryLayers.slowD k K z + BoundaryLayers.fastD k c z) i

public theorem nice_cellFlux {U : Set (Point d)} (hU : IsOpen U) {A : Coeff d m} (hA : SmoothCoefficients A)
    {K c : TwoScale d m} (hK : Nice U K) (hc : Nice U c) (i : Fin d) : Nice U (cellFlux A K c i) :=
  nice_act hA (fun k => (hK.slowD hU k).add (hc.fastD hU k)) i

/-- The divergence in the phase of the cell flux. -/
private theorem div_cellFlux {U : Set (Point d)} (hU : IsOpen U) {A : Coeff d m} (hA : SmoothCoefficients A)
    {K c : TwoScale d m} (hK : Nice U K) (hc : Nice U c) {x : Point d} (hx : x ∈ U) (y : Point d) :
    ∑ i, fastD i (cellFlux A K c i) (x, y) =
      cellDiv (fun i y => act (A y) (fun k => BoundaryLayers.slowD k K (x, y)) i) y -
        ellipticOp A (fun y => c (x, y)) y := by
  set F : Fin d → TwoScale d m := fun i z => act (A z.2) (fun k => BoundaryLayers.slowD k K z) i with hF
  have hFn : ∀ i, Nice U (F i) := fun i => nice_act hA (fun k => hK.slowD hU k) i
  have hcs : ContDiff ℝ ∞ (fun y => c (x, y)) := hc.slice hU hx
  have hfl : ∀ i, ContDiff ℝ ∞ (flux A (fun y => c (x, y)) i) := by
    intro i
    refine contDiff_euclidean.mpr fun α => ?_
    change ContDiff ℝ ∞ fun y => ∑ j, ∑ β, A y i j α β * (fderiv ℝ (fun y => c (x, y)) y (basis j)) β
    refine ContDiff.sum fun j _ => ContDiff.sum fun β _ => (hA.2 i j α β).mul ?_
    exact contDiff_euclidean.mp ((hcs.fderiv_right (by simp)).clm_apply contDiff_const) β
  have hsl : ∀ i, (fun y => cellFlux A K c i (x, y)) = fun y => F i (x, y) + flux A (fun y => c (x, y)) i y := by
    intro i
    funext y'
    have h1 : (fun k => BoundaryLayers.fastD k c (x, y')) = fun k => derivCoord k (fun y => c (x, y)) y' := by
      funext k
      exact fastD_eq ((hc.smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show (x, y') ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩))).differentiableAt (by simp)) k
    simp only [cellFlux, act_add, hF, h1]
    rfl
  have hterm : ∀ i, fastD i (cellFlux A K c i) (x, y) =
      derivCoord i (fun y => F i (x, y)) y + derivCoord i (flux A (fun y => c (x, y)) i) y := by
    intro i
    have hn := nice_cellFlux hU hA hK hc i
    rw [fastD_eq ((hn.smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (x, y) ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩))).differentiableAt (by simp)), hsl i]
    unfold derivCoord
    rw [fderiv_fun_add (((hFn i).slice hU hx).differentiable (by simp) y) ((hfl i).differentiable (by simp) y),
      _root_.add_apply]
  simp only [hterm, Finset.sum_add_distrib, ellipticOp, cellDiv, sub_neg_eq_add]
  rfl

/-- One periodic cell problem for every slow point of `U`. -/
public theorem exists_cell {ell : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    {U : Set (Point d)} (hU : IsOpen U) {K G : TwoScale d m} (hK : Nice U K) (hG : Nice U G) :
    ∃ c : TwoScale d m, Nice U c ∧ (∀ x ∈ U, average (fun y => c (x, y)) = 0) ∧
      ∀ x ∈ U, average (fun y => G (x, y)) = 0 → ∀ y, ∑ i, fastD i (cellFlux A K c i) (x, y) = -G (x, y) := by
  set F : Fin d → TwoScale d m := fun i z => act (A z.2) (fun k => BoundaryLayers.slowD k K z) i with hF
  have hFn : ∀ i, Nice U (F i) := fun i => nice_act hA (fun k => hK.slowD hU k) i
  set g : TwoScale d m := fun z => G z - average (fun y => G (z.1, y)) with hg
  have hgs : ContDiffOn ℝ ∞ g (U ×ˢ univ) :=
    hG.smooth.sub ((contDiffOn_average hU hG.smooth).comp contDiff_fst.contDiffOn fun z hz => hz.1)
  have hgn : Nice U g := ⟨hgs, fun x hx y k => by simp only [hg, hG.periodic x hx y k]⟩
  have hgu : ∀ x ∈ U, CellUnknown fun y => g (x, y) := by
    intro x hx
    have hs := hgn.slice hU hx
    exact ⟨⟨hs, hgn.periodic x hx⟩, integrable_cell hs.continuous,
      average_sub_average (hG.slice hU hx).continuous⟩
  have hsn : ∀ {Y : TwoScale d m}, Nice U Y → SmoothNear (U ×ˢ (univ : Set (Point d))) Y :=
    fun h => ⟨_, hU.prod isOpen_univ, Subset.rfl, h.smooth⟩
  obtain ⟨w, ⟨V, -, hsub, hws⟩, hw⟩ := Expansion.CellParameter.proof ell A hd hE hA U hU F g
    (fun i => ⟨hsn (hFn i), (hFn i).periodic⟩) (hsn hgn) hgu
  have hwn : Nice U w := ⟨hws.mono hsub, fun x hx => (hw x hx).1.1.1.2⟩
  refine ⟨w, hwn, fun x hx => (hw x hx).1.1.2.2, fun x hx h0 y => ?_⟩
  rw [div_cellFlux hU hA hK hwn hx y, (hw x hx).1.2 y]
  simp only [hg, h0, sub_zero]
  abel

/-- Two solutions of the same cell problem agree. -/
public theorem cell_unique {ell : ℝ} {A : Coeff d m} (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    {U : Set (Point d)} (hU : IsOpen U) {K c c' : TwoScale d m} (hK : Nice U K)
    {x : Point d} (hx : x ∈ U)
    {V : Set (Point d × Point d)} (hV : IsOpen V) (hxV : ∀ y, (x, y) ∈ V) (hcs : ContDiffOn ℝ ∞ c V)
    (hcs' : ContDiffOn ℝ ∞ c' V) (hp : Periodic fun y => c (x, y)) (hp' : Periodic fun y => c' (x, y))
    (h0 : average (fun y => c (x, y)) = 0) (h0' : average (fun y => c' (x, y)) = 0)
    (he : ∀ y, ∑ i, fastD i (cellFlux A K c' i) (x, y) = ∑ i, fastD i (cellFlux A K c i) (x, y)) :
    ∀ y, c' (x, y) = c (x, y) := by
  -- the cell problem only sees the slice at `x`
  have slice : ∀ {e : TwoScale d m}, ContDiffOn ℝ ∞ e V → ContDiff ℝ ∞ (fun y => e (x, y)) := fun {e} hes =>
    contDiff_iff_contDiffAt.mpr fun y =>
      (hes.contDiffAt (hV.mem_nhds (hxV y))).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have unk : ∀ {e : TwoScale d m}, ContDiffOn ℝ ∞ e V → (Periodic fun y => e (x, y)) →
      average (fun y => e (x, y)) = 0 → CellUnknown fun y => e (x, y) := fun hes hep hea =>
    ⟨⟨slice hes, hep⟩, integrable_cell (slice hes).continuous, hea⟩
  have key : ∀ {L e : TwoScale d m}, Nice U L → ContDiffOn ℝ ∞ e V → ∀ y,
      ∑ i, fastD i (cellFlux A L e i) (x, y) =
        cellDiv (fun i y => act (A y) (fun k => BoundaryLayers.slowD k L (x, y)) i) y -
          ellipticOp A (fun y => e (x, y)) y := by
    intro L e hL hes y
    have hes' := slice hes
    have hfl : ∀ i, ContDiff ℝ ∞ (flux A (fun y => e (x, y)) i) := by
      intro i
      refine contDiff_euclidean.mpr fun α => ?_
      change ContDiff ℝ ∞ fun y => ∑ j, ∑ β, A y i j α β * (fderiv ℝ (fun y => e (x, y)) y (basis j)) β
      refine ContDiff.sum fun j _ => ContDiff.sum fun β _ => (hA.2 i j α β).mul ?_
      exact contDiff_euclidean.mp ((hes'.fderiv_right (by simp)).clm_apply contDiff_const) β
    have hFn : ∀ i, Nice U (fun z => act (A z.2) (fun k => BoundaryLayers.slowD k L z) i) :=
      fun i => nice_act hA (fun k => hL.slowD hU k) i
    have hde : ∀ y', DifferentiableAt ℝ e (x, y') := fun y' =>
      (hes.contDiffAt (hV.mem_nhds (hxV y'))).differentiableAt (by simp)
    have hsl : ∀ i, (fun y => cellFlux A L e i (x, y)) =
        fun y => act (A y) (fun k => BoundaryLayers.slowD k L (x, y)) i + flux A (fun y => e (x, y)) i y := by
      intro i
      funext y'
      have h1 : (fun k => BoundaryLayers.fastD k e (x, y')) = fun k => derivCoord k (fun y => e (x, y)) y' :=
        funext fun k => fastD_eq (hde y') k
      simp only [cellFlux, act_add, h1]
      rfl
    have hterm : ∀ i, fastD i (cellFlux A L e i) (x, y) =
        derivCoord i (fun y => act (A y) (fun k => BoundaryLayers.slowD k L (x, y)) i) y +
          derivCoord i (flux A (fun y => e (x, y)) i) y := by
      intro i
      have hdiff : DifferentiableAt ℝ (cellFlux A L e i) (x, y) := by
        have hW : IsOpen (V ∩ U ×ˢ univ) := hV.inter (hU.prod isOpen_univ)
        have hmem : (x, y) ∈ V ∩ U ×ˢ (univ : Set (Point d)) := ⟨hxV y, hx, mem_univ _⟩
        have hsm : ContDiffOn ℝ ∞ (cellFlux A L e i) (V ∩ U ×ˢ univ) := by
          refine contDiffOn_euclidean.mpr fun α => ?_
          change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.2 i j α β *
            (BoundaryLayers.slowD j L z + BoundaryLayers.fastD j e z) β) (V ∩ U ×ˢ univ)
          refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
            ((hA.2 i j α β).comp contDiff_snd).contDiffOn.mul (contDiffOn_euclidean.mp ?_ β)
          exact ((hL.slowD hU j).smooth.mono inter_subset_right).add
            (((hes.mono inter_subset_left).fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const)
        exact (hsm.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by simp)
      rw [fastD_eq hdiff, hsl i]
      unfold derivCoord
      rw [fderiv_fun_add (((hFn i).slice hU hx).differentiable (by simp) y) ((hfl i).differentiable (by simp) y),
        _root_.add_apply]
    simp only [hterm, Finset.sum_add_distrib, ellipticOp, cellDiv, sub_neg_eq_add]
  have hop : ∀ y, ellipticOp A (fun y => c' (x, y)) y = ellipticOp A (fun y => c (x, y)) y := by
    intro y
    have h := he y
    rw [key hK hcs', key hK hcs] at h
    exact sub_right_injective h
  exact fun y => congrFun (TorusPeriodicUnique.proof d m ell A _ _ hE hA (unk hcs' hp' h0') (unk hcs hp h0) hop) y

/-! ## The homogenized problem -/

/-- The equation with the flux `B ∇v + a` as the Dirichlet operator of `v`. -/
private theorem bulk_identity (B : Tensor d m) {v : Field d m} (hv : SmoothNear (closure Ω.interior) v)
    (a : Fin d → Field d m) {x : Point d} (hx : x ∈ Ω.interior) (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    -∑ i, derivCoord i (fun x => act B (fun k => derivCoord k v x) i + a i x) x =
      ellipticOp (fun _ => B) v x - ∑ i, derivCoord i (a i) x := by
  obtain ⟨V, hV, hsub, hs⟩ := hv
  have hfl : ∀ i, DifferentiableAt ℝ (flux (fun _ => B) v i) x := by
    intro i
    have : ContDiffOn ℝ ∞ (flux (fun _ => B) v i) V := by
      refine contDiffOn_euclidean.mpr fun α => ?_
      change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B i j α β * (fderiv ℝ v y (basis j)) β) V
      refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => contDiffOn_const.mul ?_
      exact contDiffOn_euclidean.mp ((hs.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const) β
    exact (this.contDiffAt (hV.mem_nhds (hsub (subset_closure hx)))).differentiableAt (by simp)
  have : ∀ i, derivCoord i (fun x => act B (fun k => derivCoord k v x) i + a i x) x =
      derivCoord i (flux (fun _ => B) v i) x + derivCoord i (a i) x := by
    intro i
    change derivCoord i (fun x => flux (fun _ => B) v i x + a i x) x = _
    unfold derivCoord
    rw [fderiv_fun_add (hfl i) (ha i), _root_.add_apply]
  simp only [this, Finset.sum_add_distrib, ellipticOp, neg_add, sub_eq_add_neg]

/-- A function which is smooth on the collar extends from the boundary to a smooth function everywhere. -/
private theorem exists_extension (col : Collar Ω) {S : Field d m} (hS : ContDiffOn ℝ ∞ S col.region) :
    ∃ h : Field d m, ContDiff ℝ ∞ h ∧ EqOn h S Ω.boundary := by
  classical
  have hr := col.radius_pos
  have hsub : col.region ⊆ thickening (2 * col.radius) Ω.boundary := thickening_mono (by linarith) _
  have hro : IsOpen col.region := isOpen_thickening
  refine ⟨fun x => if x ∈ col.region then col.ζ (col.depth x) • S x else 0, ?_, fun p hp => ?_⟩
  · rcases Ω.boundary.eq_empty_or_nonempty with hne | hne
    · have h0 : col.region = ∅ := by rw [Collar.region, hne, thickening_empty]
      simp only [h0, mem_empty_iff_false, ite_false]
      exact contDiff_const
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : infDist x Ω.boundary < col.radius * (3 / 4)
    · have hxr : x ∈ col.region := (mem_thickening_iff_infDist_lt hne).2 (by linarith)
      have h1 : ContDiffAt ℝ ∞ (fun x => col.ζ (col.depth x) • S x) x :=
        (col.smooth_cutoffs.1.contDiffAt.comp x (col.contDiffAt_depth (hsub hxr))).smul
          (hS.contDiffAt (hro.mem_nhds hxr))
      exact h1.congr_of_eventuallyEq (by
        filter_upwards [hro.mem_nhds hxr] with y hy
        rw [ite_eq_left hy])
    · have ho : IsOpen {y : Point d | col.radius / 2 < infDist y Ω.boundary} :=
        isOpen_lt continuous_const (continuous_infDist_pt _)
      refine (contDiffAt_const (c := (0 : Value m))).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds (show col.radius / 2 < infDist x Ω.boundary by linarith [not_lt.1 hx])]
        with y hy
      by_cases hyr : y ∈ col.region
      · have h0 : col.ζ (col.depth y) = 0 :=
          col.ζ_spec.2 _ (by rw [col.abs_depth_eq_infDist (hsub hyr)]; exact hy.le)
        rw [ite_eq_left hyr, h0, zero_smul]
      · rw [ite_eq_right hyr]
  · have hpr : p ∈ col.region := self_subset_thickening hr _ hp
    dsimp only
    rw [ite_eq_left hpr, col.depth_of_mem_boundary hp, col.ζ_spec.1 0 (by rw [abs_zero]; linarith), one_smul]

/-- The homogenized problem has a solution. -/
public theorem exists_bulk (hD : Expansion.DomainSolve.Stmt) (col : Collar Ω) (hd : 2 ≤ d) {ell : ℝ}
    {B : Tensor d m} (hB : Elliptic ell (fun _ => B)) {U : Set (Point d)} (hU : IsOpen U)
    (hΩU : closure Ω.interior ⊆ U) {a : Fin d → Field d m} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    {src : Field d m} (hsrc : ContDiffOn ℝ ∞ src U) {S : Field d m} (hS : ContDiffOn ℝ ∞ S col.region) :
    ∃ v : Field d m, SmoothNear (closure Ω.interior) v ∧ (∀ x ∈ Ω.interior,
      -∑ i, derivCoord i (fun x => act B (fun k => derivCoord k v x) i + a i x) x = src x) ∧
        ∀ p ∈ Ω.boundary, v p = S p := by
  obtain ⟨h, hh, hhS⟩ := exists_extension col hS
  have hF : ContDiffOn ℝ ∞ (fun x => src x + ∑ i, derivCoord i (a i) x) U :=
    hsrc.add (ContDiffOn.sum fun i _ =>
      ((ha i).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  obtain ⟨v, hv, hveq, hvtr, -⟩ := hD Ω ell (fun _ => B) hd hB
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) _ h ⟨U, hU, hΩU, hF⟩
    ⟨univ, isOpen_univ, subset_univ _, hh.contDiffOn⟩
  refine ⟨v, hv, fun x hx => ?_, fun p hp => (hvtr hp).trans (hhS hp)⟩
  have hax : ∀ i, DifferentiableAt ℝ (a i) x := fun i =>
    ((ha i).contDiffAt (hU.mem_nhds (hΩU (subset_closure hx)))).differentiableAt (by simp)
  rw [bulk_identity B hv a hx hax, hveq hx, add_sub_cancel_right]

/-- The homogenized problem has at most one solution. -/
public theorem bulk_unique (hD : Expansion.DomainSolve.Stmt) (hd : 2 ≤ d) {ell : ℝ}
    {B : Tensor d m} (hB : Elliptic ell (fun _ => B)) {a a' : Fin d → Field d m}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω.interior) (haa : ∀ i, EqOn (a' i) (a i) Ω.interior)
    {src v v' : Field d m} (hv : SmoothNear (closure Ω.interior) v) (hv' : SmoothNear (closure Ω.interior) v')
    (he : ∀ x ∈ Ω.interior,
      -∑ i, derivCoord i (fun x => act B (fun k => derivCoord k v x) i + a i x) x = src x)
    (he' : ∀ x ∈ Ω.interior,
      -∑ i, derivCoord i (fun x => act B (fun k => derivCoord k v' x) i + a' i x) x = src x)
    (htr : EqOn v' v Ω.boundary) : EqOn v' v (closure Ω.interior) := by
  have hΩ := Collar.isOpen_domain Ω
  have hax : ∀ x ∈ Ω.interior, ∀ i, DifferentiableAt ℝ (a i) x := fun x hx i =>
    ((ha i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hax' : ∀ x ∈ Ω.interior, ∀ i, a' i =ᶠ[𝓝 x] a i := fun x hx i => by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact haa i hy
  -- both solve the same Dirichlet problem, whose source is computed from `v`
  have hEq : EqOn (ellipticOp (fun _ => B) v') (ellipticOp (fun _ => B) v) Ω.interior := by
    intro x hx
    have h1 := bulk_identity B hv a hx (hax x hx)
    have h2 := bulk_identity B hv' a' hx
      (fun i => (hax x hx i).congr_of_eventuallyEq (hax' x hx i))
    have h3 : ∀ i, derivCoord i (a' i) x = derivCoord i (a i) x := fun i => by
      unfold derivCoord
      rw [(hax' x hx i).fderiv_eq]
    rw [he x hx] at h1
    rw [he' x hx] at h2
    simp only [h3] at h2
    exact sub_left_injective (h2.symm.trans h1)
  have hFs : SmoothNear (closure Ω.interior) (ellipticOp (fun _ => B) v) := by
    obtain ⟨V, hV, hsub, hs⟩ := hv
    refine ⟨V, hV, hsub, ?_⟩
    unfold ellipticOp
    refine (ContDiffOn.sum fun i _ => ?_).neg
    have : ContDiffOn ℝ ∞ (flux (fun _ => B) v i) V := by
      refine contDiffOn_euclidean.mpr fun α => ?_
      change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B i j α β * (fderiv ℝ v y (basis j)) β) V
      refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => contDiffOn_const.mul ?_
      exact contDiffOn_euclidean.mp ((hs.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const) β
    exact (this.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  obtain ⟨u, -, -, -, huniq⟩ := hD Ω ell (fun _ => B) hd hB
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) _ v hFs hv
  exact (huniq v' hv' hEq htr).trans (huniq v hv (fun _ _ => rfl) (fun _ _ => rfl)).symm

end BoundaryLayers.Solvable
