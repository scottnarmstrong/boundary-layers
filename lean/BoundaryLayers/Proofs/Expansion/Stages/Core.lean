/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Stages.Words
public import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.Main

/-! Cell problems with a slow parameter: all mixed derivatives of the solution are bounded by those of the data.
Expansion paper, (II) and the proof of (7.6). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Stages

variable {d m : ℕ}

/-- `A(y)` applied to the fast gradient, component `i`. -/
@[expose] public def fastFlux (A : Coeff d m) (i : Fin d) (h : TwoScale d m) : TwoScale d m :=
  fun z => act (A z.2) (fun k => words [Sum.inr k] h z) i

private def actCLM (T : Tensor d m) (i : Fin d) : (Fin d → Value m) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => act T G i
      map_add' := fun G G' => by
        ext α
        simp only [act, vec, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c G => by
        ext α
        simp only [act, vec, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring }

private theorem smooth_act_on {A : Coeff d m} (hA : SmoothCoefficients A) {U : Set (Point d × Point d)}
    {G : Fin d → TwoScale d m} (hG : ∀ k, ContDiffOn ℝ ∞ (G k) U) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun z => act (A z.2) (fun k => G k z) i) U := by
  refine contDiffOn_euclidean.mpr fun α => ?_
  change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.2 i j α β * G j z β) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
  exact ((hA.2 i j α β).comp contDiff_snd).contDiffOn.mul (contDiffOn_euclidean.mp (hG j) β)

public theorem contDiffOn_fastFlux {A : Coeff d m} (hA : SmoothCoefficients A) {U : Set (Point d × Point d)}
    (hU : IsOpen U) {h : TwoScale d m} (hh : ContDiffOn ℝ ∞ h U) (i : Fin d) :
    ContDiffOn ℝ ∞ (fastFlux A i h) U :=
  smooth_act_on hA (fun k => contDiffOn_words hU hh [Sum.inr k]) i

/-- A slow derivative does not see the coefficient. -/
private theorem words_slow_fastFlux {A : Coeff d m} (hA : SmoothCoefficients A) {U : Set (Point d × Point d)}
    (hU : IsOpen U) {h : TwoScale d m} (hh : ContDiffOn ℝ ∞ h U) (i : Fin d) (xs : List (Fin d)) :
    EqOn (words (xs.map Sum.inl) (fastFlux A i h)) (fastFlux A i (words (xs.map Sum.inl) h)) U := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons a xs ih =>
    intro z hz
    set w := words (xs.map Sum.inl) h with hw
    have hws : ContDiffOn ℝ ∞ w U := contDiffOn_words hU hh _
    change fderiv ℝ (words (xs.map Sum.inl) (fastFlux A i h)) z (dir (Sum.inl a)) =
      fastFlux A i (words (Sum.inl a :: xs.map Sum.inl) h) z
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq]
    set G : Point d × Point d → Fin d → Value m := fun z k => words [Sum.inr k] w z with hG
    have hGd : DifferentiableAt ℝ G z := differentiableAt_pi.2 fun k =>
      ((contDiffOn_words hU hws [Sum.inr k]).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hFd : DifferentiableAt ℝ (fastFlux A i w) z :=
      ((contDiffOn_fastFlux hA hU hws i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun t : ℝ => z + t • dir (Sum.inl a)) (dir (Sum.inl a)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir (Sum.inl a))).const_add z
    have hz0 : z + (0 : ℝ) • dir (Sum.inl a) = z := by rw [zero_smul, add_zero]
    have hfdG : HasFDerivAt G (fderiv ℝ G z) (z + (0 : ℝ) • dir (Sum.inl a)) := by
      rw [hz0]
      exact hGd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => G (z + t • dir (Sum.inl a))) (fderiv ℝ G z (dir (Sum.inl a))) 0 :=
      hfdG.comp_hasDerivAt (f := fun t : ℝ => z + t • dir (Sum.inl a)) 0 hpath
    have h1 : HasDerivAt (fun t : ℝ => fastFlux A i w (z + t • dir (Sum.inl a)))
        (actCLM (A z.2) i (fderiv ℝ G z (dir (Sum.inl a)))) 0 := by
      have he : (fun t : ℝ => fastFlux A i w (z + t • dir (Sum.inl a))) =
          fun t : ℝ => actCLM (A z.2) i (G (z + t • dir (Sum.inl a))) := by
        funext t
        have : (z + t • dir (Sum.inl a)).2 = z.2 := by simp [dir]
        change act (A (z + t • dir (Sum.inl a)).2) _ i = _
        rw [this]
        rfl
      rw [he]
      exact (actCLM (A z.2) i).hasFDerivAt.comp_hasDerivAt 0 hline
    have hfdF : HasFDerivAt (fastFlux A i w) (fderiv ℝ (fastFlux A i w) z) (z + (0 : ℝ) • dir (Sum.inl a)) := by
      rw [hz0]
      exact hFd.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fastFlux A i w (z + t • dir (Sum.inl a)))
        (fderiv ℝ (fastFlux A i w) z (dir (Sum.inl a))) 0 :=
      hfdF.comp_hasDerivAt (f := fun t : ℝ => z + t • dir (Sum.inl a)) 0 hpath
    rw [h2.unique h1]
    change act (A z.2) (fderiv ℝ G z (dir (Sum.inl a))) i =
      act (A z.2) (fun k => words [Sum.inr k] (words (Sum.inl a :: xs.map Sum.inl) h) z) i
    congr 1
    funext k
    have h3 : fderiv ℝ G z (dir (Sum.inl a)) k = words [Sum.inl a, Sum.inr k] w z := by
      have hk : ∀ k, DifferentiableAt ℝ (fun z => G z k) z := differentiableAt_pi.1 hGd
      rw [show fderiv ℝ G z = ContinuousLinearMap.pi fun k => fderiv ℝ (fun z => G z k) z from fderiv_pi hk]
      rfl
    rw [h3]
    exact words_perm hU hws (List.Perm.swap _ _ _) hz

/-- Periodicity in the phase passes to the slow derivatives. -/
public theorem periodic_words {O : Set (Point d)} (hO : IsOpen O) {h : TwoScale d m}
    (hp : ∀ x ∈ O, Periodic fun y => h (x, y)) (xs : List (Fin d)) :
    ∀ x ∈ O, Periodic fun y => words (xs.map Sum.inl) h (x, y) := by
  induction xs with
  | nil => exact hp
  | cons a xs ih => exact fun x hx => periodic_fderiv hO ih (dir (Sum.inl a)) hx

/-- A continuous identity which holds over the open domain holds over its closure. -/
private theorem eq_closure {F : Type*} [NormedAddCommGroup F] {Ω : SmoothDomain d} {U : Set (Point d × Point d)}
    (hsub : closedSet Ω ⊆ U) {u v : Point d × Point d → F} (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    {y y' : Point d} (he : ∀ x ∈ Ω.interior, u (x, y) = v (x, y')) {x : Point d} (hx : x ∈ closure Ω.interior) :
    u (x, y) = v (x, y') := by
  have h : ∀ {w : Point d × Point d → F}, ContinuousOn w U → ∀ y : Point d,
      ContinuousOn (fun x => w (x, y)) (closure Ω.interior) := fun hw y =>
    hw.comp (Continuous.prodMk_left y).continuousOn fun x hx => hsub ⟨hx, mem_univ _⟩
  exact EqOn.of_subset_closure (s := Ω.interior) (f := fun x => u (x, y)) (g := fun x => v (x, y')) he
    (h hu y) (h hv y') subset_closure Subset.rfl hx

/-- The mean of the slow derivatives of a function with mean zero vanishes. -/
private theorem average_words_zero {Ω : SmoothDomain d} {U : Set (Point d × Point d)} (hU : IsOpen U)
    (hsub : closedSet Ω ⊆ U) {h : TwoScale d m} (hh : ContDiffOn ℝ ∞ h U)
    (h0 : ∀ x ∈ Ω.interior, average (fun y => h (x, y)) = 0) (xs : List (Fin d)) :
    ∀ x ∈ closure Ω.interior, average (fun y => words (xs.map Sum.inl) h (x, y)) = 0 := by
  have hcl : ∀ w : TwoScale d m, ContDiffOn ℝ ∞ w U → (∀ x ∈ Ω.interior, average (fun y => w (x, y)) = 0) →
      ∀ x ∈ closure Ω.interior, average (fun y => w (x, y)) = 0 := by
    intro w hw h0 x hx
    refine EqOn.of_subset_closure (s := Ω.interior) (f := fun x => average fun y => w (x, y))
      (g := fun _ => (0 : Value m)) h0 (fun x hx => ?_) continuousOn_const subset_closure Subset.rfl hx
    exact (continuousAt_average hU hw fun y => hsub ⟨hx, mem_univ _⟩).continuousWithinAt
  induction xs with
  | nil => exact hcl h hh h0
  | cons a xs ih =>
    refine hcl _ (contDiffOn_words hU hh _) fun x hx => ?_
    have h1 := derivCoord_average hU (contDiffOn_words hU hh (xs.map Sum.inl))
      (fun y => hsub ⟨subset_closure hx, mem_univ y⟩) a
    refine h1.symm.trans ?_
    have h2 : (fun x => average fun y => words (xs.map Sum.inl) h (x, y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(Collar.isOpen_domain Ω).mem_nhds hx] with x' hx'
      exact ih x' (subset_closure hx')
    rw [derivCoord, h2.fderiv_eq]
    simp

/-- All mixed derivatives of the solution of a cell problem with a slow parameter. -/
public theorem cell_core (ell M₀ : ℝ) (hell : 0 < ell) (hM : 0 ≤ M₀) (d m K : ℕ) : ∃ C > 0,
    ∀ (Ω : SmoothDomain d) (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (K + d + 2) M₀ A →
    ∀ (c g : TwoScale d m) (G : Fin d → TwoScale d m) (U : Set (Point d × Point d)), IsOpen U →
      closedSet Ω ⊆ U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ g U → (∀ i, ContDiffOn ℝ ∞ (G i) U) →
      (∀ x ∈ Ω.interior, Periodic fun y => c (x, y)) → (∀ x ∈ Ω.interior, Periodic fun y => g (x, y)) →
      (∀ i, ∀ x ∈ Ω.interior, Periodic fun y => G i (x, y)) →
      (∀ x ∈ Ω.interior, average (fun y => c (x, y)) = 0) →
      (∀ x ∈ Ω.interior, ∀ y, -∑ i, words [Sum.inr i] (fastFlux A i c) (x, y) =
        (∑ i, words [Sum.inr i] (G i) (x, y)) + g (x, y)) →
    ∀ x ∈ closure Ω.interior, ∀ s Bd : ℝ, 0 < s → 0 ≤ Bd →
      (∀ l : List (Fin d ⊕ Fin d), l.length ≤ K + (K + d + 2) → ∀ y,
        ‖words l g (x, y)‖ ≤ Bd / s ^ slowCount l) →
      (∀ i, ∀ l : List (Fin d ⊕ Fin d), l.length ≤ K + (K + d + 2) → ∀ y,
        ‖words l (G i) (x, y)‖ ≤ Bd / s ^ slowCount l) →
      ∀ l : List (Fin d ⊕ Fin d), l.length ≤ K → ∀ y, ‖words l c (x, y)‖ ≤ C * Bd / s ^ slowCount l := by
  obtain ⟨C, hC, hb⟩ := TorusPeriodicBounds.proof d m K ell M₀ hell hM
  refine ⟨C, hC, ?_⟩
  intro Ω A hE hA hcoef c g G U hU hsub hc hg hG hpc hpg hpG h0 heq x hx s Bd hs hBd hbg hbG l hl y
  obtain ⟨xs, ys, hperm, hxs, hlen⟩ := exists_sorted l
  have hmem : ∀ y, (x, y) ∈ U := fun y => hsub ⟨hx, mem_univ _⟩
  set X : TwoScale d m → TwoScale d m := words (xs.map Sum.inl) with hX
  have hXs : ∀ w : TwoScale d m, ContDiffOn ℝ ∞ w U → ContDiffOn ℝ ∞ (X w) U :=
    fun w hw => contDiffOn_words hU hw _
  have hV : IsOpen (U ∩ Prod.fst ⁻¹' Ω.interior) :=
    hU.inter ((Collar.isOpen_domain Ω).preimage continuous_fst)
  -- the differentiated equation
  have hXeq : ∀ x ∈ Ω.interior, ∀ y, -∑ i, words [Sum.inr i] (fastFlux A i (X c)) (x, y) =
      (∑ i, words [Sum.inr i] (X (G i)) (x, y)) + X g (x, y) := by
    intro x hx y
    have hz : (x, y) ∈ U ∩ Prod.fst ⁻¹' Ω.interior := ⟨hsub ⟨subset_closure hx, mem_univ _⟩, hx⟩
    have hflux : ∀ i, ContDiffOn ℝ ∞ (words [Sum.inr i] (fastFlux A i c)) U :=
      fun i => contDiffOn_words hU (contDiffOn_fastFlux hA hU hc i) _
    have hGd : ∀ i, ContDiffOn ℝ ∞ (words [Sum.inr i] (G i)) U := fun i => contDiffOn_words hU (hG i) _
    have he : EqOn (fun z => -∑ i, words [Sum.inr i] (fastFlux A i c) z)
        (fun z => (∑ i, words [Sum.inr i] (G i) z) + g z) (U ∩ Prod.fst ⁻¹' Ω.interior) := by
      intro z hz
      exact heq z.1 hz.2 z.2
    have h1 := words_congr hV he (xs.map Sum.inl) hz
    rw [words_neg] at h1
    have h2 := words_sum hU Finset.univ hflux (xs.map Sum.inl) hz.1
    have h3 := words_add hU (h := fun z => ∑ i, words [Sum.inr i] (G i) z) (h' := g)
      (ContDiffOn.sum fun i _ => hGd i) hg (xs.map Sum.inl) hz.1
    have h4 := words_sum hU Finset.univ hGd (xs.map Sum.inl) hz.1
    simp only at h1 h2 h3 h4
    rw [h2, h3, h4] at h1
    have hcomm : ∀ (i : Fin d) (w : TwoScale d m), ContDiffOn ℝ ∞ w U →
        words (xs.map Sum.inl) (words [Sum.inr i] w) (x, y) = words [Sum.inr i] (X w) (x, y) := by
      intro i w hw
      rw [hX, ← words_append, ← words_append]
      exact words_perm hU hw List.perm_append_comm hz.1
    have hA' : ∀ i, words (xs.map Sum.inl) (words [Sum.inr i] (fastFlux A i c)) (x, y) =
        words [Sum.inr i] (fastFlux A i (X c)) (x, y) := by
      intro i
      rw [hcomm i _ (contDiffOn_fastFlux hA hU hc i)]
      exact words_congr hU (words_slow_fastFlux hA hU hc i xs) [Sum.inr i] hz.1
    simp only [hA', fun i => hcomm i (G i) (hG i)] at h1
    exact h1
  -- it holds up to the boundary
  have hcont : ∀ w : TwoScale d m, ContDiffOn ℝ ∞ w U → ContinuousOn w U := fun w hw => hw.continuousOn
  have hXeq' : ∀ y, -∑ i, words [Sum.inr i] (fastFlux A i (X c)) (x, y) =
      (∑ i, words [Sum.inr i] (X (G i)) (x, y)) + X g (x, y) := by
    intro y
    refine eq_closure hsub (u := fun z => -∑ i, words [Sum.inr i] (fastFlux A i (X c)) z)
      (v := fun z => (∑ i, words [Sum.inr i] (X (G i)) z) + X g z) ?_ ?_ (fun x hx => hXeq x hx y) hx
    · exact (continuousOn_finsetSum _ fun i _ =>
        hcont _ (contDiffOn_words hU (contDiffOn_fastFlux hA hU (hXs c hc) i) _)).neg
    · exact (continuousOn_finsetSum _ fun i _ => hcont _ (contDiffOn_words hU (hXs _ (hG i)) _)).add
        (hcont _ (hXs g hg))
  have hper : ∀ w : TwoScale d m, ContDiffOn ℝ ∞ w U → (∀ x ∈ Ω.interior, Periodic fun y => w (x, y)) →
      TorusSmooth fun y => X w (x, y) := by
    intro w hw hp
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun y z => ?_⟩
    · exact ((hXs w hw).contDiffAt (hU.mem_nhds (hmem y))).comp y (contDiffAt_const.prodMk contDiffAt_id)
    · exact eq_closure hsub (u := X w) (v := X w) (hcont _ (hXs w hw)) (hcont _ (hXs w hw))
        (y := y + lattice z) (y' := y)
        (fun x hx => periodic_words (Collar.isOpen_domain Ω) hp xs x hx y z) hx
  have hslice : ∀ w : TwoScale d m, ContDiffOn ℝ ∞ w U → ∀ n,
      (∀ l : List (Fin d ⊕ Fin d), l.length ≤ K + (K + d + 2) → ∀ y, ‖words l w (x, y)‖ ≤ Bd / s ^ slowCount l) →
      xs.length + n ≤ K + (K + d + 2) → CellJetBound n (Bd / s ^ xs.length) fun y => X w (x, y) := by
    intro w hw n hbw hn ws hws y
    rw [cellDerivs_slice hU (hXs w hw) hmem ws]
    change ‖words (ws.map Sum.inr) (words (xs.map Sum.inl) w) (x, y)‖ ≤ _
    rw [← words_append]
    have hcount : slowCount (ws.map Sum.inr ++ xs.map Sum.inl) = xs.length := by
      simp [slowCount, List.countP_eq_length_filter, List.filter_map, Function.comp_def]
    refine (hbw _ (by simp only [List.length_append, List.length_map]; omega) y).trans_eq ?_
    rw [hcount]
  have hXc : TorusSmooth fun y => X c (x, y) := hper c hc hpc
  have hunknown : CellUnknown fun y => X c (x, y) :=
    ⟨hXc, integrable_torus hXc.1.continuous, average_words_zero hU hsub hc h0 xs x hx⟩
  have hsol : ∀ y, ellipticOp A (fun y => X c (x, y)) y =
      cellDiv (fun i y => X (G i) (x, y)) y + X g (x, y) := by
    intro y
    have hgrad : ∀ (y : Point d) (k : Fin d),
        derivCoord k (fun y => X c (x, y)) y = words [Sum.inr k] (X c) (x, y) := by
      intro y k
      exact congrFun (cellDerivs_slice hU (hXs c hc) hmem [k]) y
    have hflux : ∀ i, flux A (fun y => X c (x, y)) i = fun y => fastFlux A i (X c) (x, y) := by
      intro i
      funext y
      change act (A y) (fun k => derivCoord k (fun y => X c (x, y)) y) i = act (A y) _ i
      simp only [hgrad]
    have h1 : ∀ i, derivCoord i (flux A (fun y => X c (x, y)) i) y =
        words [Sum.inr i] (fastFlux A i (X c)) (x, y) := by
      intro i
      rw [hflux]
      exact congrFun (cellDerivs_slice hU (contDiffOn_fastFlux hA hU (hXs c hc) i) hmem [i]) y
    have h2 : ∀ i, derivCoord i (fun y => X (G i) (x, y)) y = words [Sum.inr i] (X (G i)) (x, y) :=
      fun i => congrFun (cellDerivs_slice hU (hXs _ (hG i)) hmem [i]) y
    unfold ellipticOp cellDiv
    simp only [h1, h2]
    exact hXeq' y
  have hlenK : xs.length ≤ K := by omega
  have hres := hb A (fun i y => X (G i) (x, y)) (fun y => X g (x, y)) (fun y => X c (x, y)) (Bd / s ^ xs.length)
    hE hA hcoef
    (fun i => ⟨hper _ (hG i) (hpG i), hslice _ (hG i) _ (hbG i) (by omega)⟩) (hper g hg hpg)
    (hslice g hg _ hbg (by omega)) hunknown hsol ys (by omega) y
  rw [cellDerivs_slice hU (hXs c hc) hmem ys] at hres
  rw [words_perm hU hc hperm (hmem y), words_append, ← hxs, mul_div_assoc]
  exact hres

end BoundaryLayers.Stages
