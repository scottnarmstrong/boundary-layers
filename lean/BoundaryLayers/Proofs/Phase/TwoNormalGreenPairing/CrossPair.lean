/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Reciprocity
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §6; SZ17 L505–509, L565–585, L881–923, L1415–1428.
Finite-slab Green comparison in a common moving phase. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

private abbrev Arg (d : ℕ) := Point d × ℝ
variable {d m : ℕ}

private def moveMap (n : Point d) : Arg d →L[ℝ] Arg d :=
  (ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.snd ℝ _ _).smulRight n).prod
    (ContinuousLinearMap.snd ℝ _ _)

private def moving {F : Type} (n : Point d) (v : Arg d → F) : Arg d → F :=
  fun z => v (moveMap n z)

private theorem moveNear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : Point d) {v : Arg d → F} (hv : SmoothNear (cylinder d) v) :
    SmoothNear (cylinder d) (moving n v) := by
  obtain ⟨O, hO, hsub, hv⟩ := hv
  exact ⟨moveMap n ⁻¹' O, hO.preimage (moveMap n).continuous,
    fun z hz => hsub (show 0 ≤ (moveMap n z).2 from hz),
    hv.comp (moveMap n).contDiff.contDiffOn (fun _ hz => hz)⟩

private theorem movePeriodic {F : Type} (n : Point d) {v : Arg d → F}
    (hv : ∀ t ≥ 0, Periodic (fun y => v (y,t))) :
    ∀ t ≥ 0, Periodic (fun y => moving n v (y,t)) := by
  intro t ht y k
  change v (y + lattice k + t • n,t) = v (y + t • n,t)
  rw [show y + lattice k + t • n = y + t • n + lattice k by abel]
  exact hv t ht _ _

private def movingD (n : Point d) (i : Fin d) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Arg d → F) (z : Arg d) : F :=
  fderiv ℝ u z (basis i, -n i)

private theorem moveDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : Point d) {v : Arg d → F} (hv : SmoothNear (cylinder d) v)
    (i : Fin d) {z : Arg d} (hz : 0 ≤ z.2) :
    movingD n i (moving n v) z = moving n (liftDeriv n i v) z := by
  unfold movingD moving liftDeriv
  change fderiv ℝ (v ∘ moveMap n) z _ = _
  rw [fderiv_comp z ((TailAux.nearAt hv (z := moveMap n z) hz).differentiableAt (by simp))
    (moveMap n).differentiableAt, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  change (basis i + (-n i) • n, -n i) = (project n (basis i), -n i)
  simp [project, basis, EuclideanSpace.inner_single_right, sub_eq_add_neg, neg_smul]

private theorem moveDepth (n : Point d) (hn : ‖n‖ = 1) {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) {y : Point d} {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ u (y,t) (0,1) =
      fderiv ℝ (fun x => u (x,t)) y n - ∑ i, n i • movingD n i u (y,t) := by
  rw [phase_derivative ((TailAux.nearAt hu ht).differentiableAt (by simp))]
  simp only [movingD, ← map_smul, ← map_sum, ← map_sub]
  congr 1
  have hsum : (∑ i : Fin d, n i • ((basis i, -n i) : Arg d)) = (n,-1) := by
    have hnorm := EuclideanSpace.real_norm_sq_eq n
    rw [hn] at hnorm
    apply Prod.ext
    · simpa [Prod.fst_sum, Prod.smul_fst] using sum_basis n
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      simp_rw [← pow_two]
      rw [← hnorm]
      norm_num
  rw [hsum]
  simp

private def box (d : ℕ) : Set (Point d) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}

private theorem box_compact (d : ℕ) : IsCompact (box d) := by
  rw [show box d = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
    (univ.pi fun _ => Icc (0 : ℝ) 1) by
      ext x
      exact (mem_univ_pi : (PiLp.homeomorph 2 (fun _ : Fin d => ℝ) x) ∈
        univ.pi (fun _ => Icc (0 : ℝ) 1) ↔ _).symm]
  exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem box_cell (d : ℕ) : cell d ⊆ box d :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

private theorem averageDepth {f : Arg d → ℝ} (hf : SmoothNear (cylinder d) f)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => average (fun y => f (y,s)))
      (average (fun y => fderiv ℝ f (y,t) (0,1))) t := by
  obtain ⟨O,hO,hsub,hf⟩ := hf
  let S : (ℝ × Point d) ≃L[ℝ] Arg d := ContinuousLinearEquiv.prodComm ℝ ℝ (Point d)
  let W : Set ℝ := {s | ∀ y ∈ box d, (y,s) ∈ O}
  have hW : IsOpen W :=
    isOpen_segmentDomain (box_compact d) (hO.preimage S.continuous)
  have htW : t ∈ W := fun y _ => hsub ht
  have hs : SmoothNear (W ×ˢ box d) (f ∘ S) :=
    ⟨S ⁻¹' O, hO.preimage S.continuous, fun z hz => hz.1 _ hz.2,
      hf.comp S.contDiff.contDiffOn (fun _ hz => hz)⟩
  have hd := (hasFDerivAt_compactIntegral (μ := (volume : Measure (Point d)))
    (box_compact d) (cell_measurable d) (box_cell d) hW hs htW).hasDerivAt
  change HasDerivAt (fun s => average (fun y => f (y,s))) _ t at hd
  convert hd using 1
  have hi : Integrable (fun y => partialFirst (f ∘ S) (t,y)) (torus d) := by
    apply IntegrableOn.mono_set _ (box_cell d)
    apply ContinuousOn.integrableOn_compact (box_compact d)
    intro y hy
    have hc := smoothNear_at hs (show (t,y) ∈ W ×ˢ box d from ⟨htW,hy⟩)
    exact (((hc.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  change (∫ y, fderiv ℝ f (y,t) (0,1) ∂torus d) =
    (∫ y, partialFirst (f ∘ S) (t,y) ∂torus d) 1
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) (cell_measurable d)] with y hy
  rw [partialFirst, ContinuousLinearMap.comp_apply, fderiv_comp (t,y)
    ((hf.contDiffAt (hO.mem_nhds (htW y (box_cell d hy)))).differentiableAt (by simp))
    S.differentiableAt, ContinuousLinearEquiv.fderiv]
  rfl

private theorem sliceInt {f : Arg d → ℝ} (hf : SmoothNear (cylinder d) f)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun y => f (y,t)) (torus d) :=
  ((sliceSmooth hf ht).continuous.continuousOn.integrableOn_compact (box_compact d)).mono_set (box_cell d)

private theorem innerNear {f g : LiftFunction d m}
    (hf : SmoothNear (cylinder d) f) (hg : SmoothNear (cylinder d) g) :
    SmoothNear (cylinder d) (fun z => inner ℝ (f z) (g z)) := by
  obtain ⟨U,hU,hsub,hf⟩ := hf
  obtain ⟨V,hV,hsub',hg⟩ := hg
  exact ⟨U ∩ V,hU.inter hV,subset_inter hsub hsub',
    (hf.mono inter_subset_left).inner ℝ (hg.mono inter_subset_right)⟩

private theorem averageMovingD (n : Point d) (i : Fin d) {f : Arg d → ℝ}
    (hf : SmoothNear (cylinder d) f) (hp : ∀ t ≥ 0, Periodic (fun y => f (y,t)))
    {t : ℝ} (ht : 0 ≤ t) :
    average (fun y => movingD n i f (y,t)) =
      -n i * average (fun y => fderiv ℝ f (y,t) (0,1)) := by
  have he (y : Point d) : movingD n i f (y,t) =
      derivCoord i (fun x => f (x,t)) y - n i * fderiv ℝ f (y,t) (0,1) := by
    rw [movingD, show ((basis i,-n i) : Arg d) = (basis i,0) - n i • ((0,1) : Arg d) by
      ext <;> simp, map_sub, map_smul, ← phase_derivative
        ((TailAux.nearAt hf ht).differentiableAt (by simp))]
    rfl
  have h := TorusAverageDeriv.proof d _ (TailAux.sliceSmooth hf hp ht) i
  simp_rw [he]
  unfold average at *
  rw [integral_sub h.1 ((sliceInt (TailAux.nearDirection hf (0,1)) ht).const_mul _),
    h.2, integral_const_mul]
  ring

private theorem greenDeriv (n : Point d) (q : Fin d → LiftFunction d m)
    (u : LiftFunction d m) (hq : ∀ i, SmoothNear (cylinder d) (q i))
    (hu : SmoothNear (cylinder d) u)
    (hqp : ∀ i t, 0 ≤ t → Periodic (fun y => q i (y,t)))
    (hup : ∀ t ≥ 0, Periodic (fun y => u (y,t)))
    (he : ∀ y t, 0 < t → ∑ i, movingD n i (q i) (y,t) = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∑ i, n i * phasePair (fun y => q i (y,r)) (fun y => u (y,r)))
      (-(∑ i, phasePair (fun y => q i (y,t)) (fun y => movingD n i u (y,t)))) t := by
  let F := fun (i : Fin d) (z : Arg d) => inner ℝ (q i z) (u z)
  have hF (i : Fin d) : SmoothNear (cylinder d) (F i) := innerNear (hq i) hu
  have hp (i : Fin d) (r : ℝ) (hr : 0 ≤ r) : Periodic (fun y => F i (y,r)) := by
    intro y k
    exact congrArg₂ (inner ℝ) (hqp i r hr y k) (hup r hr y k)
  have hd := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    (averageDepth (hF i) ht.le).const_mul (n i)
  change HasDerivAt (fun r => ∑ i, n i * phasePair (fun y => q i (y,r)) (fun y => u (y,r))) _ t at hd
  have havg (i : Fin d) := averageMovingD n i (hF i) (hp i) ht.le
  have hsum (y : Point d) : ∑ i, movingD n i (F i) (y,t) =
      ∑ i, inner ℝ (q i (y,t)) (movingD n i u (y,t)) := by
    have hprod (i : Fin d) : movingD n i (F i) (y,t) =
        inner ℝ (movingD n i (q i) (y,t)) (u (y,t)) +
        inner ℝ (q i (y,t)) (movingD n i u (y,t)) := by
      unfold F movingD
      rw [fderiv_inner_apply ℝ ((TailAux.nearAt (hq i) ht.le).differentiableAt (by simp))
        ((TailAux.nearAt hu ht.le).differentiableAt (by simp)), add_comm]
    simp_rw [hprod, Finset.sum_add_distrib, ← sum_inner, he y t ht, inner_zero_left, zero_add]
  convert hd using 1
  have hI (i : Fin d) : Integrable (fun y => movingD n i (F i) (y,t)) (torus d) :=
    sliceInt (TailAux.nearDirection (hF i) _) ht.le
  have hJ (i : Fin d) : Integrable (fun y => inner ℝ (q i (y,t)) (movingD n i u (y,t))) (torus d) :=
    sliceInt (innerNear (hq i) (TailAux.nearDirection hu _)) ht.le
  have hEq : ∑ i, average (fun y => movingD n i (F i) (y,t)) =
      ∑ i, phasePair (fun y => q i (y,t)) (fun y => movingD n i u (y,t)) := by
    unfold phasePair average
    rw [← integral_finsetSum _ (fun i _ => hI i), ← integral_finsetSum _ (fun i _ => hJ i)]
    simp_rw [hsum]
  rw [← hEq]
  simp_rw [havg, neg_mul, Finset.sum_neg_distrib, neg_neg]


private def crossRow (f : Point d → Vec (Fin d × Fin m)) (i : Fin d) : Field d m :=
  fun y => vec fun α => f y (i,α)

private def stack (f : Fin d → LiftFunction d m) (t : ℝ) : Point d → Vec (Fin d × Fin m) :=
  fun y => vec fun a => f a.1 (y,t) a.2

private theorem stackSmooth {f : Fin d → LiftFunction d m} (t : ℝ)
    (hf : ∀ i, TorusSmooth (fun y => f i (y,t))) : TorusSmooth (stack f t) := by
  refine ⟨(contDiff_piLp 2).2 fun a => (contDiff_piLp 2).1 (hf a.1).1 a.2, ?_⟩
  intro y k
  apply PiLp.ext
  intro a
  exact congrArg (fun x : Value m => x a.2) ((hf a.1).2 y k)

private theorem normCompare (hSpec : PhaseSpectrumParseval.Stmt)
    {ι κ : Type} [Fintype ι] [Fintype κ] (f : Point d → Vec ι) (g : Point d → Vec κ)
    (hf : TorusSmooth f) (s r : ℤ) (hsr : s ≤ r)
    (hn : ∀ k, ‖phaseSlice g k‖ ≤ ‖phaseSlice f k‖) :
    phaseNorm s (phaseSlice g) ≤ phaseNorm r (phaseSlice f) := by
  obtain ⟨x,hx,_⟩ := (hSpec f hf).2.2 1 r zero_lt_one
  have hsum : Summable (fun k => (phaseWeight 1 r k * ‖phaseSlice f k‖)^2) := by
    have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    convert h using 1
    ext k
    rw [hx k, norm_smul, Real.norm_of_nonneg (by unfold phaseWeight; positivity)]
    norm_num
  unfold phaseNorm
  apply Real.sqrt_le_sqrt
  have hle (k : PhaseMode d) :
      (phaseWeight 1 s k * ‖phaseSlice g k‖)^2 ≤ (phaseWeight 1 r k * ‖phaseSlice f k‖)^2 := by
    have hw : phaseWeight 1 s k ≤ phaseWeight 1 r k := by
      unfold phaseWeight
      apply zpow_le_zpow_right₀
      · simp
      · exact hsr
    have hpos : 0 ≤ phaseWeight 1 s k := by unfold phaseWeight; positivity
    have hpos' : 0 ≤ phaseWeight 1 r k := hpos.trans hw
    gcongr
    exact hn k
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hle) hsum

private theorem normRow (hSpec : PhaseSpectrumParseval.Stmt)
    (f : Point d → Vec (Fin d × Fin m)) (hf : TorusSmooth f)
    (i : Fin d) (s r : ℤ) (hsr : s ≤ r) :
    phaseNorm s (phaseSlice (crossRow f i)) ≤ phaseNorm r (phaseSlice f) := by
  apply normCompare hSpec f _ hf s r hsr
  intro k
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j : Fin d => ∑ α : Fin m, ‖phaseSlice f k (j,α)‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem phaseNorm_pos {ι : Type} [Fintype ι] (s : ℤ) (f : Point d → Vec ι) :
    0 ≤ phaseNorm s (phaseSlice f) := Real.sqrt_nonneg _

private theorem pairInt {f g : Field d m}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun y => inner ℝ (f y) (g y)) (torus d) :=
  ((hf.inner ℝ hg).continuous.continuousOn.integrableOn_compact (box_compact d)).mono_set (box_cell d)

private theorem pairComm (f g : Field d m) : phasePair f g = phasePair g f := by
  unfold phasePair
  simp_rw [real_inner_comm (f _) (g _)]

private theorem pairSum {ι : Type} [Fintype ι] (q : Field d m) (v : ι → Field d m)
    (hq : ContDiff ℝ ∞ q) (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    phasePair q (fun y => ∑ i, v i y) = ∑ i, phasePair q (v i) := by
  unfold phasePair average
  simp_rw [inner_sum]
  exact integral_finsetSum _ fun i _ => pairInt hq (hv i)

private theorem pairSub (q f g : Field d m) (hq : ContDiff ℝ ∞ q)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    phasePair q (fun y => f y - g y) = phasePair q f - phasePair q g := by
  unfold phasePair average
  simp_rw [inner_sub_right]
  exact integral_sub (pairInt hq hf) (pairInt hq hg)

private theorem pairSmul (a : ℝ) (q f : Field d m) :
    phasePair q (fun y => a • f y) = a * phasePair q f := by
  unfold phasePair average
  simp_rw [real_inner_smul_right]
  exact integral_const_mul _ _

private theorem depthPair (n : Point d) (hn : ‖n‖ = 1) {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (q : Field d m) (hq : TorusSmooth q)
    {t : ℝ} (ht : 0 ≤ t) :
    phasePair q (fun y => fderiv ℝ u (y,t) (0,1)) =
      phasePair q (fun y => fderiv ℝ (fun x => u (x,t)) y n) -
        ∑ j, n j * phasePair q (fun y => movingD n j u (y,t)) := by
  simp_rw [moveDepth n hn hu ht]
  have hD (j : Fin d) : ContDiff ℝ ∞ (fun y => movingD n j u (y,t)) :=
    sliceSmooth (TailAux.nearDirection hu _) ht
  let f := fun y => fderiv ℝ (fun x => u (x,t)) y n
  let g := fun (j : Fin d) y => n j • movingD n j u (y,t)
  have hf : ContDiff ℝ ∞ f := ((sliceSmooth hu ht).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg (j : Fin d) : ContDiff ℝ ∞ (g j) := by
    exact (hD j).const_smul (n j)
  rw [pairSub q f (fun y => ∑ j, g j y) hq.1 hf (ContDiff.sum fun j _ => hg j),
    pairSum q g hq.1 hg]
  simp only [f, g, pairSmul]


private abbrev N {ι : Type} [Fintype ι] (s : ℤ) (f : Point d → Vec ι) :=
  phaseNorm s (phaseSlice f)

private theorem stackRow (f : Fin d → LiftFunction d m) (t : ℝ) (i : Fin d) :
    crossRow (stack f t) i = fun y => f i (y,t) := by
  funext y
  apply PiLp.ext
  intro α
  rfl

private theorem pairDepthEstimate (hSpec : PhaseSpectrumParseval.Stmt)
    (hPair : PhaseSlicePair.Stmt) (a : ℤ) :
    ∃ K > 0, ∀ (n : Point d) (u : LiftFunction d m) (q : Fin d → LiftFunction d m)
      (t : ℝ), ‖n‖ = 1 → 0 ≤ t → SmoothNear (cylinder d) u →
      (∀ r ≥ 0, Periodic (fun y => u (y,r))) →
      (∀ i, TorusSmooth (fun y => q i (y,t))) →
      ∀ i, |phasePair (fun y => q i (y,t)) (fun y => u (y,t))| ≤
        N a (stack q t) * N (1-a) (fun y => u (y,t)) ∧
        |phasePair (fun y => q i (y,t)) (fun y => fderiv ℝ u (y,t) (0,1))| ≤
        K * N a (stack q t) * N (1-a) (fun y => u (y,t)) +
        d * N a (stack q t) * N (1-a) (stack (fun j => movingD n j u) t) := by
  obtain ⟨K,hK,hpair⟩ := hPair d (a-1) (ι := Fin m)
  obtain ⟨L,_,hp⟩ := hPair d a (ι := Fin m)
  refine ⟨K,hK,?_⟩
  intro n u q t hn ht hu hup hq i
  let U := fun y => u (y,t)
  let Q := stack q t
  let E := stack (fun j => movingD n j u) t
  have hU : TorusSmooth U := TailAux.sliceSmooth hu hup ht
  have hQ : TorusSmooth Q := stackSmooth t hq
  have hErow (j : Fin d) : TorusSmooth (fun y => movingD n j u (y,t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hu _) (TailAux.directionPeriodic hu hup _) ht
  have hE : TorusSmooth E := stackSmooth t hErow
  have hQr : N a (fun y => q i (y,t)) ≤ N a Q := by
    rw [← stackRow q t i]
    exact normRow hSpec Q hQ i a a le_rfl
  have hUr : N (-a) U ≤ N (1-a) U := normCompare hSpec U U hU _ _ (by omega) fun _ => le_rfl
  have hEr (j : Fin d) : N (-a) (fun y => movingD n j u (y,t)) ≤ N (1-a) E := by
    rw [← stackRow (fun j => movingD n j u) t j]
    exact normRow hSpec E hE j _ _ (by omega)
  refine ⟨(hp _ _ (hq i) hU).1.trans
    (mul_le_mul hQr hUr (phaseNorm_pos _ _) (phaseNorm_pos _ _)), ?_⟩
  rw [depthPair n hn hu _ (hq i) ht]
  have hder := (hpair _ _ (hq i) hU).2 n
  rw [hn, mul_one, show a - 1 + 1 = a by omega, show -(a-1) = 1-a by omega] at hder
  refine (abs_sub _ _).trans (add_le_add (hder.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQr hK.le) (phaseNorm_pos _ _))) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin d, N a Q * N (1-a) E := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hj : |n j| ≤ 1 := hn ▸ PiLp.norm_apply_le n j
      have h := (hp _ _ (hq i) (hErow j)).1.trans
        (mul_le_mul hQr (hEr j) (phaseNorm_pos _ _) (phaseNorm_pos _ _))
      calc
        _ ≤ 1 * (N a Q * N (1-a) E) := mul_le_mul hj h (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = _ := by simp [mul_assoc, Q, E]


private theorem pairDChange (n p : Point d) (i : Fin d) {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) {t : ℝ} (ht : 0 ≤ t)
    (q : Field d m) (hq : ContDiff ℝ ∞ q) :
    phasePair q (fun y => movingD n i u (y,t)) =
      phasePair q (fun y => movingD p i u (y,t)) -
        (n i - p i) * phasePair q (fun y => fderiv ℝ u (y,t) (0,1)) := by
  have he (y : Point d) : movingD n i u (y,t) =
      movingD p i u (y,t) - (n i - p i) • fderiv ℝ u (y,t) (0,1) := by
    simp only [movingD, ← map_smul, ← map_sub]
    congr 1
    apply Prod.ext
    · simp
    · simp; ring
  simp_rw [he]
  let f := fun y => movingD p i u (y,t)
  let g := fun y => (n i - p i) • fderiv ℝ u (y,t) (0,1)
  have hf : ContDiff ℝ ∞ f := sliceSmooth (TailAux.nearDirection hu _) ht
  have hg : ContDiff ℝ ∞ g := (sliceSmooth (TailAux.nearDirection hu (0,1)) ht).const_smul _
  rw [pairSub q f g hq hf hg]
  exact congrArg (fun x => phasePair q f - x) (pairSmul _ _ _)

private theorem fluxAction (A : Coeff d m) (n : Point d) {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {t : ℝ} (ht : 0 ≤ t) :
    stack (fun i => moving n (liftFlux A n v i)) t =
      actOnGradient A (stack (fun j => movingD n j (moving n v)) t) := by
  funext y
  apply PiLp.ext
  rintro ⟨i,α⟩
  change ∑ j, ∑ β, A (y + t • n - t • n) i j α β *
      liftDeriv n j v (y + t • n,t) β =
    ∑ j, ∑ β, A y i j α β * movingD n j (moving n v) (y,t) β
  simp only [add_sub_cancel_right]
  simp_rw [moveDeriv n hv _ (z := (y,t)) ht]
  rfl

private theorem gradientSpectrum (n : Point d) {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {t : ℝ} (ht : 0 ≤ t) :
    phaseSlice (stack (fun i => movingD n i (moving n v)) t) = phaseE n v t := by
  unfold phaseE phaseMoving
  congr 1
  funext y
  apply PiLp.ext
  intro a
  change movingD n a.1 (moving n v) (y,t) a.2 = _
  rw [moveDeriv n hv _ ht]
  rfl

private theorem adjointCancel (A : Coeff d m) (E F : Point d → Vec (Fin d × Fin m))
    (y : Point d) :
    inner ℝ (actOnGradient A E y) (F y) =
      inner ℝ (actOnGradient (adjoint A) F y) (E y) := by
  let f (a b : Fin d × Fin m) := A y a.1 b.1 a.2 b.2 * E y b * F y a
  calc
    _ = ∑ a, ∑ b, f a b := by
      simp only [actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, vec, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ b, ∑ a, f a b := Finset.sum_comm
    _ = _ := by
      simp only [actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, vec, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring

private theorem stackPair (q e : Fin d → LiftFunction d m) (t : ℝ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun y => q i (y,t)))
    (he : ∀ i, ContDiff ℝ ∞ (fun y => e i (y,t))) :
    ∑ i, phasePair (fun y => q i (y,t)) (fun y => e i (y,t)) =
      phasePair (stack q t) (stack e t) := by
  unfold phasePair average
  rw [← integral_finsetSum _ (fun i _ => pairInt (hq i) (he i))]
  congr 1
  funext y
  simp [stack, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, vec]

private theorem facePair (n : Point d) (q : Fin d → Field d m) (u : Field d m)
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) (hu : ContDiff ℝ ∞ u) :
    phasePair (fun y => ∑ i, n i • q i y) u = ∑ i, n i * phasePair (q i) u := by
  rw [pairComm, pairSum u (fun i y => n i • q i y) hu (fun i => (hq i).const_smul _)]
  simp_rw [pairSmul, pairComm u]

private abbrev depthMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem l1Depth {f : ℝ → ℝ} {B : ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : LpBound 1 depthMeasure f B) :
    Integrable f depthMeasure ∧ (∫ t, f t ∂depthMeasure) ≤ B := by
  have hi : Integrable f depthMeasure := memLp_one_iff_integrable.1 (by simpa [exponent] using h.1)
  refine ⟨hi, ?_⟩
  have hnorm := h.2
  rw [normLp, show exponent 1 = 1 by simp [exponent], lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hnorm
  simpa only [Real.norm_of_nonneg (hf _)] using hnorm

private theorem l2Product {f g : ℝ → ℝ} {B B' : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (h : LpBound 2 depthMeasure f B) (h' : LpBound 2 depthMeasure g B') :
    Integrable (fun t => f t * g t) depthMeasure ∧
      (∫ t, f t * g t ∂depthMeasure) ≤ B * B' := by
  have h2 : MemLp f 2 depthMeasure := by simpa [exponent] using h.1
  have h2' : MemLp g 2 depthMeasure := by simpa [exponent] using h'.1
  refine ⟨h2.integrable_mul h2', ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hf) (ae_of_all _ hg) h.1 h'.1
  have he {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t) (hm : MemLp p (exponent 2) depthMeasure) :
      (∫ t, p t ^ (2 : ℝ) ∂depthMeasure) ^ (1 / (2 : ℝ)) = normLp 2 depthMeasure p := by
    rw [normLp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num [exponent])
      (by norm_num [exponent]) hm.aestronglyMeasurable]
    simp only [exponent, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_of_nonneg (hp _)]
    norm_num
  rw [he hf h.1, he hg h'.1] at hh
  exact hh.trans (mul_le_mul h.2 h'.2 lpNorm_nonneg (lpNorm_nonneg.trans h.2))

private theorem slabLimit {F G P D : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 0)) (hd : ∀ t > 0, HasDerivAt F (G t) t)
    (hP : Integrable P depthMeasure) (hD : Integrable D depthMeasure)
    (hPbound : ∀ t > 0, |F t| ≤ P t) (hDbound : ∀ t > 0, |G t| ≤ D t)
    (hG : ContinuousOn G (Ici 0)) :
    |F 0| ≤ ∫ t, D t ∂depthMeasure := by
  have hDpos : 0 ≤ᵐ[depthMeasure] D := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (abs_nonneg _).trans (hDbound t ht)
  have hf (t : ℝ) (ht : 0 < t) : |F 0| ≤ P t + ∫ r, D r ∂depthMeasure := by
    have hsub : Ioc 0 t ⊆ Ioi (0 : ℝ) := fun _ h => h.1
    have hμ : volume.restrict (Ioc 0 t) ≤ depthMeasure := Measure.restrict_mono hsub le_rfl
    have hGint : IntervalIntegrable G volume 0 t :=
      (hG.mono fun _ h => h.1).intervalIntegrable_of_Icc ht.le
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      (hc.mono fun _ h => h.1) (fun r hr => hd r hr.1) hGint
    rw [intervalIntegral.integral_of_le ht.le] at hft
    have hb : |F t - F 0| ≤ ∫ r, D r ∂depthMeasure := by
      rw [← hft]
      refine (norm_integral_le_of_norm_le (f := G) (hD.mono_measure hμ) ?_).trans
        (integral_mono_measure hμ hDpos hD)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      exact hDbound r hr.1
    calc
      |F 0| = |F t - (F t - F 0)| := by ring_nf
      _ ≤ |F t| + |F t - F 0| := abs_sub _ _
      _ ≤ _ := add_le_add (hPbound t ht) hb
  by_contra! hbad
  let c := |F 0| - ∫ r, D r ∂depthMeasure
  have hcpos : 0 < c := sub_pos.mpr hbad
  have hi : Integrable (fun _ : ℝ => c) depthMeasure := by
    apply hP.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg hcpos.le]
    linarith [hf t ht]
  have hfin := (integrable_const_iff_isFiniteMeasure hcpos.ne').mp hi
  have hlt := hfin.measure_univ_lt_top
  simp [depthMeasure, Real.volume_Ioi] at hlt


private theorem sumAbsBound {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)
    (hf : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ Fintype.card ι * c := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hf i).trans (by simp))

/-- The moving-phase comparison; boundary terms at large depths are removed
using finite slabs and integrable majorants. NOTE §6. -/
public theorem PhaseCrossPair.of_inputs (hSpec : PhaseSpectrumParseval.Stmt)
    (hPair : PhaseSlicePair.Stmt) (hMul : PhaseMultiplier.Stmt) : PhaseCrossPair.Stmt := by
  intro d s hd
  obtain ⟨r₁,hm₁⟩ := hMul d (s+1)
  obtain ⟨r₂,hm₂⟩ := hMul d (-s)
  refine ⟨max r₁ r₂, ?_⟩
  intro m M hM
  obtain ⟨C₁,hC₁,hm₁⟩ := hm₁ m M hM
  obtain ⟨C₂,hC₂,hm₂⟩ := hm₂ m M hM
  obtain ⟨K₁,hK₁,hp₁⟩ := pairDepthEstimate (d := d) (m := m) hSpec hPair (s+1)
  obtain ⟨K₂,hK₂,hp₂⟩ := pairDepthEstimate (d := d) (m := m) hSpec hPair (-s)
  let C := (d : ℝ) * (K₁*C₁ + K₂*C₂ + d*(C₁+C₂)) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A hA hAb n p v w B B' hn hp hv hev hw hew hB hB'
  have hA' := (CellAdjointCoefficients.proof d m 1 A).2.1 hA
  have hb₁ : CoefficientBound r₁ M A :=
    fun k hk => hAb k (hk.trans (le_max_left _ _))
  have hb₂ : CoefficientBound r₂ M (adjoint A) :=
    (CellAdjointCoefficients.proof d m 1 A).2.2 _ _
      (fun k hk => hAb k (hk.trans (le_max_right _ _)))
  let U := moving n v
  let W := moving p w
  let Q := fun i => moving n (liftFlux A n v i)
  let S := fun i => moving p (liftFlux (adjoint A) p w i)
  let E := fun i => movingD n i U
  let J := fun i => movingD p i W
  have hU : SmoothNear (cylinder d) U := moveNear n hv.1
  have hW : SmoothNear (cylinder d) W := moveNear p hw.1
  have hUp := movePeriodic n hv.2.1
  have hWp := movePeriodic p hw.2.1
  have hQ (i : Fin d) : SmoothNear (cylinder d) (Q i) := moveNear n (TailAux.fluxNear hA hv i)
  have hS (i : Fin d) : SmoothNear (cylinder d) (S i) := moveNear p (TailAux.fluxNear hA' hw i)
  have hQp (i : Fin d) := movePeriodic n (TailAux.fluxPeriodic hA hv i)
  have hSp (i : Fin d) := movePeriodic p (TailAux.fluxPeriodic hA' hw i)
  have hQsl (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : TorusSmooth (fun y => Q i (y,t)) :=
    TailAux.sliceSmooth (hQ i) (hQp i) ht
  have hSsl (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : TorusSmooth (fun y => S i (y,t)) :=
    TailAux.sliceSmooth (hS i) (hSp i) ht
  have hEsl (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : TorusSmooth (fun y => E i (y,t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hU _) (TailAux.directionPeriodic hU hUp _) ht
  have hJsl (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : TorusSmooth (fun y => J i (y,t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hW _) (TailAux.directionPeriodic hW hWp _) ht
  have hQdiv (y : Point d) (t : ℝ) (ht : 0 < t) : ∑ i, movingD n i (Q i) (y,t) = 0 := by
    dsimp [Q]
    simp_rw [fun i => moveDeriv n (TailAux.fluxNear hA hv i) i (z := (y,t)) ht.le]
    exact hev (y+t • n) t ht
  have hSdiv (y : Point d) (t : ℝ) (ht : 0 < t) : ∑ i, movingD p i (S i) (y,t) = 0 := by
    dsimp [S]
    simp_rw [fun i => moveDeriv p (TailAux.fluxNear hA' hw i) i (z := (y,t)) ht.le]
    exact hew (y+t • p) t ht
  have hcancel (t : ℝ) (ht : 0 ≤ t) :
      ∑ i, phasePair (fun y => Q i (y,t)) (fun y => J i (y,t)) =
        ∑ i, phasePair (fun y => S i (y,t)) (fun y => E i (y,t)) := by
    rw [stackPair Q J t (fun i => (hQsl t ht i).1) (fun i => (hJsl t ht i).1),
      stackPair S E t (fun i => (hSsl t ht i).1) (fun i => (hEsl t ht i).1)]
    rw [show stack Q t = actOnGradient A (stack E t) from fluxAction A n hv.1 ht,
      show stack S t = actOnGradient (adjoint A) (stack J t) from fluxAction (adjoint A) p hw.1 ht]
    unfold phasePair
    simp_rw [adjointCancel A]
  let F : ℝ → ℝ := fun t =>
    (∑ i, n i * phasePair (fun y => Q i (y,t)) (fun y => W (y,t))) -
      ∑ i, p i * phasePair (fun y => S i (y,t)) (fun y => U (y,t))
  let G : ℝ → ℝ := fun t => ∑ i, (n i - p i) *
    (phasePair (fun y => Q i (y,t)) (fun y => fderiv ℝ W (y,t) (0,1)) +
      phasePair (fun y => S i (y,t)) (fun y => fderiv ℝ U (y,t) (0,1)))
  have hFcont : ContinuousOn F (Ici 0) := by
    intro t ht
    exact ((HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
        (averageDepth (innerNear (hQ i) hW) ht).const_mul (n i)).sub
      (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
        (averageDepth (innerNear (hS i) hU) ht).const_mul (p i))).continuousAt.continuousWithinAt
  have hGcont : ContinuousOn G (Ici 0) := by
    intro t ht
    exact (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      ((averageDepth (innerNear (hQ i) (TailAux.nearDirection hW (0,1))) ht).add
        (averageDepth (innerNear (hS i) (TailAux.nearDirection hU (0,1))) ht)).const_mul
        (n i - p i)).continuousAt.continuousWithinAt
  have hFd (t : ℝ) (ht : 0 < t) : HasDerivAt F (G t) t := by
    have h := (greenDeriv n Q W hQ hW hQp hWp hQdiv ht).sub
      (greenDeriv p S U hS hU hSp hUp hSdiv ht)
    convert h using 1
    have h₁ (i : Fin d) := pairDChange n p i hW ht.le _ (hQsl t ht.le i).1
    have h₂ (i : Fin d) := pairDChange p n i hU ht.le _ (hSsl t ht.le i).1
    rw [show G t = ∑ i, ((n i - p i) *
      phasePair (fun y => Q i (y,t)) (fun y => fderiv ℝ W (y,t) (0,1)) -
        (p i - n i) * phasePair (fun y => S i (y,t)) (fun y => fderiv ℝ U (y,t) (0,1))) by
      apply Finset.sum_congr rfl; intro i _; ring]
    simp_rw [h₁, h₂, Finset.sum_sub_distrib]
    have hc := hcancel t ht.le
    dsimp [J,E] at hc
    rw [hc]
    ring
  let f := fun t => phaseNorm (s+1) (phaseE n v t)
  let g := fun t => phaseNorm (-s) (phaseE p w t)
  have hf (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
  have hg (t : ℝ) : 0 ≤ g t := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB.1 0 le_rfl)
  have hB'0 : 0 ≤ B' := (Real.sqrt_nonneg _).trans (hB'.1 0 le_rfl)
  have hEN (t : ℝ) (ht : 0 ≤ t) : N (s+1) (stack E t) = f t := by
    rw [N, gradientSpectrum n hv.1 ht]
  have hJN (t : ℝ) (ht : 0 ≤ t) : N (-s) (stack J t) = g t := by
    rw [N, gradientSpectrum p hw.1 ht]
  have hQN (t : ℝ) (ht : 0 ≤ t) : N (s+1) (stack Q t) ≤ C₁ * f t := by
    rw [show stack Q t = actOnGradient A (stack E t) from fluxAction A n hv.1 ht, ← hEN t ht]
    exact hm₁ A hA hb₁ _ (stackSmooth t (hEsl t ht))
  have hSN (t : ℝ) (ht : 0 ≤ t) : N (-s) (stack S t) ≤ C₂ * g t := by
    rw [show stack S t = actOnGradient (adjoint A) (stack J t) from fluxAction (adjoint A) p hw.1 ht,
      ← hJN t ht]
    exact hm₂ (adjoint A) hA' hb₂ _ (stackSmooth t (hJsl t ht))
  have hUN (t : ℝ) (ht : 0 ≤ t) : N (s+1) (fun y => U (y,t)) ≤ B := hB.1 t ht
  have hWN (t : ℝ) (ht : 0 ≤ t) : N (-s) (fun y => W (y,t)) ≤ B' := hB'.1 t ht
  have hq (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
      |phasePair (fun y => Q i (y,t)) (fun y => W (y,t))| ≤ C₁ * f t * B' ∧
      |phasePair (fun y => Q i (y,t)) (fun y => fderiv ℝ W (y,t) (0,1))| ≤
        K₁*C₁*f t*B' + d*C₁*f t*g t := by
    have h := hp₁ p W Q t hp.1 ht hW hWp (hQsl t ht) i
    rw [show 1-(s+1) = -s by omega, hJN t ht] at h
    constructor
    · exact h.1.trans (mul_le_mul (hQN t ht) (hWN t ht) (Real.sqrt_nonneg _) (mul_nonneg hC₁.le (hf t)))
    · refine h.2.trans ?_
      calc
        _ ≤ K₁*(C₁*f t)*B' + d*(C₁*f t)*g t := by
          apply add_le_add
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hQN t ht) hK₁.le) (hWN t ht)
              (Real.sqrt_nonneg _) (mul_nonneg hK₁.le (mul_nonneg hC₁.le (hf t)))
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQN t ht) (Nat.cast_nonneg _)) (hg t)
        _ = _ := by ring
  have hs (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
      |phasePair (fun y => S i (y,t)) (fun y => U (y,t))| ≤ C₂ * g t * B ∧
      |phasePair (fun y => S i (y,t)) (fun y => fderiv ℝ U (y,t) (0,1))| ≤
        K₂*C₂*g t*B + d*C₂*g t*f t := by
    have h := hp₂ n U S t hn.1 ht hU hUp (hSsl t ht) i
    rw [show 1-(-s) = s+1 by omega, hEN t ht] at h
    constructor
    · exact h.1.trans (mul_le_mul (hSN t ht) (hUN t ht) (Real.sqrt_nonneg _) (mul_nonneg hC₂.le (hg t)))
    · refine h.2.trans ?_
      calc
        _ ≤ K₂*(C₂*g t)*B + d*(C₂*g t)*f t := by
          apply add_le_add
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hSN t ht) hK₂.le) (hUN t ht)
              (Real.sqrt_nonneg _) (mul_nonneg hK₂.le (mul_nonneg hC₂.le (hg t)))
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSN t ht) (Nat.cast_nonneg _)) (hf t)
        _ = _ := by ring
  let P := fun t => (d : ℝ) * (C₁*B'*f t + C₂*B*g t)
  let D := fun t => ‖n-p‖ * (d : ℝ) *
    (K₁*C₁*B'*f t + K₂*C₂*B*g t + d*(C₁+C₂)*(f t*g t))
  have hPb (t : ℝ) (ht : 0 < t) : |F t| ≤ P t := by
    refine (abs_sub _ _).trans (add_le_add
      (sumAbsBound _ (C₁*f t*B') ?_) (sumAbsBound _ (C₂*g t*B) ?_) |>.trans ?_)
    · intro i
      rw [abs_mul]
      exact (mul_le_mul (hn.1 ▸ PiLp.norm_apply_le n i) (hq t ht.le i).1 (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    · intro i
      rw [abs_mul]
      exact (mul_le_mul (hp.1 ▸ PiLp.norm_apply_le p i) (hs t ht.le i).1 (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    · simp [P]; ring_nf; rfl
  have hDb (t : ℝ) (ht : 0 < t) : |G t| ≤ D t := by
    refine (sumAbsBound _ (‖n-p‖ * (K₁*C₁*f t*B' + d*C₁*f t*g t +
      (K₂*C₂*g t*B + d*C₂*g t*f t))) ?_).trans ?_
    · intro i
      rw [abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le (n-p) i)
        ((abs_add_le _ _).trans (add_le_add (hq t ht.le i).2 (hs t ht.le i).2))
        (abs_nonneg _) (norm_nonneg _)
    · dsimp [D]
      rw [Fintype.card_fin]
      ring_nf
      rfl
  obtain ⟨hf1,hfi⟩ := l1Depth hf hB.2.1
  obtain ⟨hg1,hgi⟩ := l1Depth hg hB'.2.1
  obtain ⟨hfg,hfgi⟩ := l2Product hf hg hB.2.2 hB'.2.2
  have hPi : Integrable P depthMeasure :=
    ((hf1.const_mul (C₁*B')).add (hg1.const_mul (C₂*B))).const_mul d
  have hDi : Integrable D depthMeasure :=
    (((hf1.const_mul (K₁*C₁*B')).add (hg1.const_mul (K₂*C₂*B))).add
      (hfg.const_mul (d*(C₁+C₂)))).const_mul (‖n-p‖*d)
  have hface := slabLimit hFcont hFd hPi hDi hPb hDb hGcont
  have hDiB : (∫ t, D t ∂depthMeasure) ≤ C * B * B' * ‖n-p‖ := by
    dsimp [D]
    have hsum : Integrable (fun t => K₁*C₁*B'*f t + K₂*C₂*B*g t) depthMeasure :=
      (hf1.const_mul _).add (hg1.const_mul _)
    rw [integral_const_mul, integral_add hsum (hfg.const_mul (d*(C₁+C₂))),
      integral_add (hf1.const_mul (K₁*C₁*B')) (hg1.const_mul (K₂*C₂*B))]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ‖n-p‖*d*(K₁*C₁*B'*B + K₂*C₂*B*B' + d*(C₁+C₂)*(B*B')) := by gcongr
      _ ≤ _ := by
        dsimp [C]
        nlinarith [mul_nonneg (mul_nonneg hB0 hB'0) (norm_nonneg (n-p))]
  have hbottom : F 0 = phasePair (traceFlux A n v) (fun y => w (y,0)) -
      phasePair (fun y => v (y,0)) (traceFlux (adjoint A) p w) := by
    have hzero {u : LiftFunction d m} (a : Point d) (y : Point d) : moving a u (y,0) = u (y,0) := by
      change u (y + (0:ℝ) • a,0) = _
      simp
    dsimp [F, Q, S, U, W]
    simp_rw [hzero]
    rw [pairComm (fun y => v (y,0))]
    change _ = phasePair (fun y => ∑ i, n i • liftFlux A n v i (y,0)) (fun y => w (y,0)) -
      phasePair (fun y => ∑ i, p i • liftFlux (adjoint A) p w i (y,0)) (fun y => v (y,0))
    rw [facePair n _ _ (fun i => sliceSmooth (TailAux.fluxNear hA hv i) le_rfl) (sliceSmooth hw.1 le_rfl),
      facePair p _ _ (fun i => sliceSmooth (TailAux.fluxNear hA' hw i) le_rfl) (sliceSmooth hv.1 le_rfl)]
  rw [← hbottom]
  exact hface.trans hDiB

end BoundaryLayers
