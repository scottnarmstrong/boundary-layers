/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
public import BoundaryLayers.Statements.Phase.Dictionary
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet

/-! NOTE §4, SZ16 L736–753 and L3510–3524.
Componentwise weighted pairings for the corrected adjoint probe. -/

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

private theorem weight_pos {d : ℕ} (s : ℤ) (k : PhaseMode d) :
    0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem norm_nonnegative {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (s : ℤ) (u : PhaseMode d → F) : 0 ≤ phaseNorm s u :=
  Real.sqrt_nonneg _

private theorem coordinate_norm {d : ℕ} {ι : Type} [Fintype ι]
    {s : ℤ} {u : PhaseMode d → PhaseVec ι}
    (h : Summable (fun k => (phaseWeight 1 s k * ‖u k‖) ^ 2)) (i : ι) :
    phaseNorm s (fun k => u k i) ≤ phaseNorm s u := by
  unfold phaseNorm
  apply Real.sqrt_le_sqrt
  have hp (k : PhaseMode d) :
      (phaseWeight 1 s k * ‖u k i‖) ^ 2 ≤
        (phaseWeight 1 s k * ‖u k‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (weight_pos s k).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (weight_pos s k).le) 2
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hp h).tsum_le_tsum hp h

private theorem rep_summable {d : ℕ} {ι : Type} [Fintype ι]
    {s : ℤ} {u : PhaseMode d → PhaseVec ι}
    {x : PhaseSeq d (PhaseVec ι)} (h : PhaseRep 1 s u x) :
    Summable (fun k => (phaseWeight 1 s k * ‖u k‖) ^ 2) := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hx
  convert hx using 1
  ext k
  rw [h k, norm_smul, Real.norm_of_nonneg (weight_pos s k).le]
  norm_num


private theorem component_smooth {d : ℕ} {ι : Type} [Fintype ι]
    {u : Point d → Vec ι} (hu : TorusSmooth u) (i : ι) :
    TorusSmooth (fun y => u y i) :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu.1,
    fun y j => congrArg (fun v : Vec ι => v i) (hu.2 y j)⟩

private theorem modulated_component {d : ℕ} {ι : Type} [Fintype ι]
    {s : ℤ} {r : ℕ} {C : ℝ} (hC : 0 < C)
    (hp : ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
      ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
        C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ))))
    (hspec : PhaseSpectrumParseval.Stmt)
    {u : Point d → Vec ι} (hu : TorusSmooth u)
    {a : Point d → ℂ} (ha : TorusSmooth a) {B : ℝ} (hB : 0 ≤ B)
    (hj : CellJetBound r B a) (i : ι) (k : PhaseMode d) :
    phaseWeight 1 s k *
        ‖average (fun y => (u y i : ℂ) * a y * cellCharacter k y)‖ ≤
      C * B * phaseNorm s (phaseSlice u) := by
  obtain ⟨x, hx, _⟩ := (hspec u hu).2.2 1 s zero_lt_one
  exact (hp a (fun y => u y i) B ha hj (component_smooth hu i) k).trans
    (mul_le_mul_of_nonneg_left (coordinate_norm (rep_summable hx) i)
      (mul_nonneg hC.le hB))


private theorem modulated_sum {d : ℕ} {ι J : Type} [Fintype ι] [Fintype J]
    {s : ℤ} {r : ℕ} {C : ℝ} (hC : 0 < C)
    (hp : ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
      ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
        C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ))))
    (hspec : PhaseSpectrumParseval.Stmt)
    {u : Point d → Vec ι} (hu : TorusSmooth u)
    (a : J → Point d → ℂ) (ha : ∀ j, TorusSmooth (a j))
    (i : J → ι) (c : J → ℂ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hj : ∀ j, CellJetBound r B (a j)) (hc : ∀ j, ‖c j‖ ≤ D)
    (k : PhaseMode d)
    (hInt : ∀ j, Integrable (fun y => (u y (i j) : ℂ) * a j y * cellCharacter k y)
      (torus d)) :
    phaseWeight 1 s k *
      ‖average (fun y => ∑ j, c j * ((u y (i j) : ℂ) * a j y * cellCharacter k y))‖ ≤
      (Fintype.card J : ℝ) * C * B * D * phaseNorm s (phaseSlice u) := by
  classical
  unfold average
  rw [integral_finsetSum _ (fun j _ => (hInt j).const_mul (c j))]
  simp only [integral_const_mul]
  calc
    _ ≤ phaseWeight 1 s k * ∑ j, ‖c j * ∫ y, (u y (i j) : ℂ) * a j y *
        cellCharacter k y ∂torus d‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos s k).le
    _ = ∑ j, ‖c j‖ * (phaseWeight 1 s k *
        ‖average (fun y => (u y (i j) : ℂ) * a j y * cellCharacter k y)‖) := by
      rw [Finset.mul_sum]
      simp only [norm_mul, average]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ _j : J, D * (C * B * phaseNorm s (phaseSlice u)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (hc j)
        (modulated_component hC hp hspec hu (ha j) hB (hj j) (i j) k)
        (mul_nonneg (weight_pos s k).le (norm_nonneg _)) hD
    _ = _ := by simp; ring


private theorem depth_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure ℝ} {e : ℝ → E} {g : ℝ → F}
    (he : MemLp e 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => ‖e t‖ * ‖g t‖) μ ∧
      (∫ t, ‖e t‖ * ‖g t‖ ∂μ) ≤ normLp 2 μ e * normLp 2 μ g := by
  let a := he.norm
  let b := hg.norm
  have heq : (fun t => inner ℝ (a.toLp _ t) (b.toLp _ t)) =ᵐ[μ]
      (fun t => ‖e t‖ * ‖g t‖) := by
    filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with t ht ht'
    rw [ht, ht']
    simp [mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← L2.inner_def]
  have ha : ‖a.toLp _‖ = normLp 2 μ e := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      ← toReal_eLpNorm, ← eLpNorm_norm e he.aestronglyMeasurable, ← Lp.norm_toLp _ a]
  have hb : ‖b.toLp _‖ = normLp 2 μ g := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      ← toReal_eLpNorm, ← eLpNorm_norm g hg.aestronglyMeasurable, ← Lp.norm_toLp _ b]
  rw [← ha, ← hb]
  exact real_inner_le_norm _ _

private theorem depth_error {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {e e' : ℝ → E} {g : ℝ → ℝ} {R : ℝ → ℂ} {p C w : ℝ}
    (he : MemLp e 2 μ) (he' : MemLp e' 2 μ) (hg : MemLp g 2 μ)
    (hR : Integrable R μ) (hp : 0 ≤ p) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h : ∀ᵐ t ∂μ, w * ‖R t‖ ≤ C * (p * ‖e t‖ + ‖e' t‖) * ‖g t‖) :
    w * ‖∫ t, R t ∂μ‖ ≤ C * (p * normLp 2 μ e + normLp 2 μ e') *
      normLp 2 μ g := by
  obtain ⟨hi, hb⟩ := depth_pair he hg
  obtain ⟨hi', hb'⟩ := depth_pair he' hg
  have heq (t : ℝ) : C * (p * ‖e t‖ + ‖e' t‖) * ‖g t‖ =
      C * (p * (‖e t‖ * ‖g t‖) + ‖e' t‖ * ‖g t‖) := by ring
  have hint : Integrable (fun t => C * (p * (‖e t‖ * ‖g t‖) + ‖e' t‖ * ‖g t‖)) μ :=
    ((hi.const_mul p).add hi').const_mul C
  calc
    _ ≤ w * ∫ t, ‖R t‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw
    _ = ∫ t, w * ‖R t‖ ∂μ := by rw [integral_const_mul]
    _ ≤ ∫ t, C * (p * (‖e t‖ * ‖g t‖) + ‖e' t‖ * ‖g t‖) ∂μ := by
      apply integral_mono_ae (hR.norm.const_mul w) hint
      filter_upwards [h] with t ht
      exact (heq t) ▸ ht
    _ = C * (p * (∫ t, ‖e t‖ * ‖g t‖ ∂μ) + ∫ t, ‖e' t‖ * ‖g t‖ ∂μ) := by
      rw [integral_const_mul, integral_add (hi.const_mul p) hi', integral_const_mul]
    _ ≤ _ := by
      rw [mul_assoc C, add_mul, mul_assoc p]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hb hp) hb') hC


-- Coordinate jet calculus, from BoundaryLayers/Proofs/Cell/HigherBounds/HigherBounds.lean.
section Jets
variable {d m : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem word_apply (w : List (Fin d)) {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (fun j => basis w[j]) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f) :=
      hf.iteratedFDeriv_right (by simp)
    have hd := hs.differentiable (by simp) x
    have ht : Fin.tail (fun j : Fin (w.length + 1) => basis (i :: w)[j]) =
        fun j : Fin w.length => basis w[j] := by
      funext j
      rfl
    change derivCoord i (cellDerivs w f) x =
      iteratedFDeriv ℝ (w.length + 1) f x (fun j => basis (i :: w)[j])
    rw [hd.iteratedFDeriv_succ_apply_left', ht, ← funext (fun y => ih y)]
    rfl

private theorem coefficient_jet (hrep : TorusCellRepresentative.Stmt)
    {A : Coeff d m} {k : ℕ} {M : ℝ} (hs : SmoothCoefficients A)
    (hA : CoefficientBound k M A) (i j : Fin d) (α β : Fin m) :
    CellJetBound k M (fun x => A x i j α β) := by
  intro w hw x
  let a : Point d → ℝ := fun y => A y i j α β
  obtain ⟨y, hy, z, rfl⟩ := hrep d x
  have hp : (fun t => a (t + lattice z)) = a :=
    funext fun t => congrArg (fun a : Tensor d m => a i j α β) (hs.1 t z)
  change ‖cellDerivs w a (y + lattice z)‖ ≤ M
  rw [word_apply w (hs.2 i j α β), ← iteratedFDeriv_comp_add_right, hp]
  have h := (iteratedFDeriv ℝ w.length a y).le_opNorm (fun j => basis w[j])
  exact (by simpa [basis, PiLp.norm_single] using h :
    ‖iteratedFDeriv ℝ w.length a y (fun j => basis w[j])‖ ≤
      ‖iteratedFDeriv ℝ w.length a y‖).trans (hA w.length hw y hy i j α β)

private theorem smooth_coord (i : Fin d) {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (derivCoord i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_word (w : List (Fin d)) {f : Point d → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cellDerivs w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact smooth_coord i ih

private theorem word_add (w : List (Fin d)) {f g : Point d → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    cellDerivs w (fun x => f x + g x) = fun x => cellDerivs w f x + cellDerivs w g x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord,
      fderiv_fun_add ((smooth_word w hf).differentiable (by simp) x)
        ((smooth_word w hg).differentiable (by simp) x), add_apply]

private theorem word_append (w v : List (Fin d)) (f : Point d → E) :
    cellDerivs (w ++ v) f = cellDerivs w (cellDerivs v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, cellDerivs, ih]

private theorem jet_mul {k : ℕ} {M B : ℝ} {f g : Point d → ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfj : CellJetBound k M f) (hgj : CellJetBound k B g) :
    CellJetBound k (2 ^ k * (M * B)) (fun x => f x * g x) := by
  have step (w : List (Fin d)) {f g : Point d → ℝ}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hfj : CellJetBound w.length M f) (hgj : CellJetBound w.length B g) (x : Point d) :
      ‖cellDerivs w (fun y => f y * g y) x‖ ≤ 2 ^ w.length * (M * B) := by
    induction w using List.reverseRecOn generalizing f g with
    | nil =>
      simpa only [cellDerivs, List.length_nil, pow_zero, one_mul, norm_mul] using
        mul_le_mul (hfj [] (by simp) x) (hgj [] (by simp) x) (norm_nonneg _) hM
    | append_singleton w i ih =>
      have restrictJet {D : ℝ} {u : Point d → ℝ}
          (hu : CellJetBound (w ++ [i]).length D u) : CellJetBound w.length D u :=
        fun v hv y => hu v (by simp; omega) y
      have diffJet {D : ℝ} {u : Point d → ℝ}
          (hu : CellJetBound (w ++ [i]).length D u) : CellJetBound w.length D (derivCoord i u) := by
        intro v hv y
        change ‖cellDerivs v (cellDerivs [i] u) y‖ ≤ D
        rw [← word_append v [i] u]
        exact hu (v ++ [i]) (by simpa using hv) y
      have hp : derivCoord i (fun y => f y * g y) =
          fun y => f y * derivCoord i g y + derivCoord i f y * g y := by
        funext y
        simp only [derivCoord, fderiv_fun_mul (hf.differentiable (by simp) y)
          (hg.differentiable (by simp) y), add_apply, smul_apply, smul_eq_mul]
        rw [mul_comm (g y)]
      rw [word_append]
      change ‖cellDerivs w (derivCoord i (fun y => f y * g y)) x‖ ≤ _
      rw [hp, word_add w (hf.mul (smooth_coord i hg)) ((smooth_coord i hf).mul hg)]
      calc
        _ ≤ 2 ^ w.length * (M * B) + 2 ^ w.length * (M * B) :=
          norm_add_le_of_le
            (ih hf (smooth_coord i hg) (restrictJet hfj) (diffJet hgj))
            (ih (smooth_coord i hf) hg (diffJet hfj) (restrictJet hgj))
        _ = _ := by simp [pow_succ]; ring
  intro w hw x
  exact (step w hf hg (fun v hv => hfj v (hv.trans hw))
    (fun v hv => hgj v (hv.trans hw)) x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hM hB))

private theorem word_comp (w : List (Fin d)) (L : E →L[ℝ] F) {u : Point d → E}
    (hu : ContDiff ℝ ∞ u) (x : Point d) :
    cellDerivs w (L ∘ u) x = L (cellDerivs w u x) := by
  rw [word_apply w (L.contDiff.comp hu), word_apply w hu,
    L.iteratedFDeriv_comp_left hu.contDiffAt (by simp)]
  rfl

private theorem jet_proj {u : Field d m} {p : ℕ} {B : ℝ} (α : Fin m)
    (hu : ContDiff ℝ ∞ u) (h : CellJetBound p B u) :
    CellJetBound p B (fun x => u x α) := by
  intro w hw x
  change ‖cellDerivs w (EuclideanSpace.proj α ∘ u) x‖ ≤ B
  rw [word_comp w _ hu]
  exact (PiLp.norm_apply_le _ α).trans (h w hw x)


private theorem complex_jet {r : ℕ} {B : ℝ} {f : Point d → ℝ}
    (hf : TorusSmooth f) (hj : CellJetBound r B f) :
    TorusSmooth (fun x => (f x : ℂ)) ∧ CellJetBound r B (fun x => (f x : ℂ)) := by
  let L := Complex.ofRealCLM
  have hs : TorusSmooth (L ∘ f) :=
    ⟨L.contDiff.comp hf.1, fun y j => congrArg L (hf.2 y j)⟩
  refine ⟨hs, ?_⟩
  intro w hw x
  change ‖cellDerivs w (L ∘ f) x‖ ≤ B
  rw [word_comp w L hf.1]
  simpa [L] using hj w hw x

private theorem shift_jet {r : ℕ} {B : ℝ} {f : Point d → ℂ}
    (hf : TorusSmooth f) (hj : CellJetBound r B f) (a : Point d) :
    TorusSmooth (fun x => f (x + a)) ∧ CellJetBound r B (fun x => f (x + a)) := by
  have hs : TorusSmooth (fun x => f (x + a)) :=
    ⟨hf.1.comp (contDiff_id.add contDiff_const), fun y j => by
      change f (y + lattice j + a) = f (y + a)
      rw [show y + lattice j + a = y + a + lattice j by abel, hf.2]⟩
  refine ⟨hs, ?_⟩
  intro w hw x
  rw [word_apply w hs.1, iteratedFDeriv_comp_add_right, ← word_apply w hf.1]
  exact hj w hw (x + a)

end Jets


private theorem quotient_add {d : ℕ} (x y : Point d) :
    cellQuotient (x + y) = cellQuotient x + cellQuotient y := by
  funext i
  exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

private theorem character_add {d : ℕ} (k : PhaseMode d) (x a : Point d) :
    cellCharacter k (x + a) = cellCharacter k x * cellCharacter k a := by
  rw [cellCharacter, quotient_add]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    ← Finset.prod_mul_distrib, cellCharacter]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private theorem average_shift {d : ℕ} {f : Point d → ℂ}
    (hf : TorusSmooth f) (a : Point d) :
    average (fun y => f (y + a)) = average f := by
  obtain ⟨g, hg⟩ := TorusContinuousDescend.proof d f hf.1.continuous hf.2
  unfold average
  simp_rw [← hg, quotient_add]
  have hq := (TorusQuotientMeasure.proof d).1
  let G : UnitAddTorus (Fin d) → ℂ := fun x => g (x + cellQuotient a)
  have hG : AEStronglyMeasurable G (Measure.map cellQuotient (torus d)) :=
    (g.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hg' : AEStronglyMeasurable (fun x => g x) (Measure.map cellQuotient (torus d)) :=
    g.continuous.aestronglyMeasurable
  change (∫ y, G (cellQuotient y) ∂torus d) = _
  rw [← integral_map hq.measurable.aemeasurable hG,
    ← integral_map hq.measurable.aemeasurable hg', hq.map_eq]
  exact integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin d)))) (f := fun x => g x) (cellQuotient a)

private theorem coefficient_shift_norm {d : ℕ} {f : Point d → ℂ}
    (hf : TorusSmooth f) (a : Point d) (k : PhaseMode d) :
    ‖cellCoeff (fun x => f (x + a)) k‖ = ‖cellCoeff f k‖ := by
  have hc := (TorusCharacterCalc.proof d (-k)).1
  have hprod : TorusSmooth (fun x => cellCharacter (-k) x * f x) :=
    ⟨hc.1.mul hf.1, fun y j => by simp only [hc.2 y j, hf.2 y j]⟩
  have h := average_shift hprod a
  have heq : average (fun x => cellCharacter (-k) (x + a) * f (x + a)) =
      cellCharacter (-k) a * cellCoeff (fun x => f (x + a)) k := by
    unfold cellCoeff average
    rw [← integral_const_mul]
    congr 1
    funext x
    change cellCharacter (-k) (x + a) * f (x + a) =
      cellCharacter (-k) a * (cellCharacter (-k) x * f (x + a))
    rw [character_add]
    ring
  rw [heq] at h
  have hn := congrArg norm h
  simpa only [norm_mul, (TorusCharacterCalc.proof d (-k)).2.1 a, one_mul, cellCoeff] using hn


private theorem slice_shift_norm {d : ℕ} {ι : Type} [Fintype ι]
    {u : Point d → Vec ι} (hu : TorusSmooth u) (a : Point d) (s : ℤ) :
    phaseNorm s (phaseSlice (fun x => u (x + a))) = phaseNorm s (phaseSlice u) := by
  unfold phaseNorm
  congr 1
  apply tsum_congr
  intro k
  congr 2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖cellCoeff (fun x => (u (x + a) i : ℂ)) k‖ ^ 2 =
    ‖cellCoeff (fun x => (u x i : ℂ)) k‖ ^ 2
  have hs := component_smooth hu i
  have hsc : TorusSmooth (fun x => (u x i : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hs.1, fun x z => congrArg Complex.ofReal (hs.2 x z)⟩
  rw [coefficient_shift_norm hsc a k]


private theorem coefficient_bounds_mono {d m r q : ℕ} {A : Coeff d m} {M : ℝ}
    (h : CoefficientBound r M A) (hq : q ≤ r) : CoefficientBound q M A :=
  fun j hj => h j (hj.trans hq)

private theorem probe_cell_bounds (d m r : ℕ) (ell M : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (r + 2 * d + 6) M A →
      IsCorrector (adjoint A) χ →
      ∃ Φ : FluxPotential d m, HasFluxPotential (adjoint A) (effective (adjoint A) χ) χ Φ ∧
        (∀ j β α, CellJetBound r K (fun y => (χ j β y α : ℂ))) ∧
        (∀ l i j β α, CellJetBound r K (fun y => (Φ l i j β y α : ℂ))) ∧
        (∀ i l α γ j β,
          CellJetBound r K (fun y => ((adjoint A y i l α γ * χ j β y γ : ℝ) : ℂ))) := by
  obtain ⟨X, hX, hx⟩ := CellCorrectorBounds.proof d m r ell M hell hM
  obtain ⟨B, hB, hb⟩ := CellFluxDefectBounds.proof d m (r + d + 3) ell M hell hM
  obtain ⟨P, hP, hp⟩ := CellFluxPotential.proof d m
  let K := X + P r * B + 2 ^ r * (M * X)
  have hpx : 0 ≤ P r * B := mul_nonneg (hP r).le hB.le
  have hmx : 0 ≤ 2 ^ r * (M * X) := by positivity
  refine ⟨K, by dsimp [K]; linarith, ?_⟩
  intro A χ hAE hAS hAJ hχ
  have ha := CellAdjointCoefficients.proof d m ell A
  have hE := ha.1 hAE
  have hS := ha.2.1 hAS
  have hJ := ha.2.2 _ _ hAJ
  have hχj := hx (adjoint A) χ hE hS
    (coefficient_bounds_mono hJ (by omega)) hχ
  obtain ⟨Φ, hΦ, hΦj⟩ := hp (adjoint A) χ hS hχ
  have hφ := hΦj r B (hb (adjoint A) χ hE hS
    (coefficient_bounds_mono hJ (by omega)) hχ)
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · intro j β α
    have hs : TorusSmooth (χ j β) := ⟨(hχ j β).1, (hχ j β).2.1⟩
    have hj := (complex_jet (component_smooth hs α)
      (jet_proj α hs.1 (hχj j β))).2
    exact fun w hw y => (hj w hw y).trans (by dsimp [K]; linarith)
  · intro l i j β α
    have hs : TorusSmooth (Φ l i j β) :=
      ⟨(hΦ.1 l i j β).1, (hΦ.1 l i j β).2.1⟩
    have hj := (complex_jet (component_smooth hs α)
      (jet_proj α hs.1 (hφ l i j β))).2
    exact fun w hw y => (hj w hw y).trans (by dsimp [K]; linarith)
  · intro i l α γ j β
    have hs : TorusSmooth (χ j β) := ⟨(hχ j β).1, (hχ j β).2.1⟩
    have hχs := component_smooth hs γ
    have hAs : TorusSmooth (fun y => adjoint A y i l α γ) :=
      ⟨hS.2 i l α γ, fun y z => congrArg (fun a : Tensor d m => a i l α γ) (hS.1 y z)⟩
    have hAj := coefficient_jet TorusCellRepresentative.proof hS
      (coefficient_bounds_mono hJ (by omega : r ≤ r + 2 * d + 6)) i l α γ
    have hj := (complex_jet
      (show TorusSmooth (fun y => adjoint A y i l α γ * χ j β y γ) from
        ⟨hAs.1.mul hχs.1, fun y z => by simp only [hAs.2 y z, hχs.2 y z]⟩)
      (jet_mul hM hX.le hAs.1 hχs.1 hAj (jet_proj γ hs.1 (hχj j β)))).2
    exact fun w hw y => (hj w hw y).trans (by dsimp [K]; linarith)


private theorem modulation_integrable {d : ℕ} {u : Point d → ℝ} {a : Point d → ℂ}
    (hu : TorusSmooth u) (ha : TorusSmooth a) (k : PhaseMode d) :
    Integrable (fun y => (u y : ℂ) * a y * cellCharacter k y) (torus d) := by
  have hc := (TorusCharacterCalc.proof d k).1
  have h : TorusSmooth (fun y => (u y : ℂ) * a y * cellCharacter k y) :=
    ⟨((Complex.ofRealCLM.contDiff.comp hu.1).mul ha.1).mul hc.1,
      fun y z => by simp only [hu.2 y z, ha.2 y z, hc.2 y z]⟩
  exact ((TorusSmoothData.proof d _ h).1 []).2

private theorem corrector_face_bound {d m : ℕ} {s : ℤ} {r : ℕ} {C : ℝ}
    (hC : 0 < C)
    (hp : ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
      ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
        C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ))))
    (hspec : PhaseSpectrumParseval.Stmt)
    {χ : Corrector d m} (hχ : ∀ j β, TorusSmooth (χ j β))
    {B : ℝ} (hB : 0 ≤ B)
    (hχj : ∀ j β α, CellJetBound r B (fun y => (χ j β y α : ℂ)))
    {u : Field d m} (hu : TorusSmooth u) (k : PhaseMode d) (e : PhaseGrad d m) :
    phaseWeight 1 s k *
      ‖average (fun y => inner ℂ (phaseComplex (u y))
        (phaseChiAct χ y (cellCharacter k y • e)))‖ ≤
      ((m * d * m : ℕ) : ℝ) * C * B * ‖e‖ * phaseNorm s (phaseSlice u) := by
  classical
  let J := Fin m × Fin d × Fin m
  let a (j : J) (y : Point d) : ℂ := χ j.2.1 j.2.2 y j.1
  let i (j : J) := j.1
  let c (j : J) := e (j.2.1, j.2.2)
  have ha (j : J) : TorusSmooth (a j) := by
    have hs := component_smooth (hχ j.2.1 j.2.2) j.1
    exact ⟨Complex.ofRealCLM.contDiff.comp hs.1,
      fun y z => congrArg Complex.ofReal (hs.2 y z)⟩
  have h := modulated_sum hC hp hspec hu a ha i c hB (norm_nonneg e)
    (fun j => hχj j.2.1 j.2.2 j.1) (fun j => PiLp.norm_apply_le e _)
    k (fun j => modulation_integrable (component_smooth hu (i j)) (ha j) k)
  have heq (y : Point d) : inner ℂ (phaseComplex (u y))
        (phaseChiAct χ y (cellCharacter k y • e)) =
      ∑ j : J, c j * ((u y (i j) : ℂ) * a j y * cellCharacter k y) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    simp only [phaseComplex, phaseChiAct, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
      Complex.conj_ofReal, Fintype.sum_prod_type, J, a, i, c]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro β _
    ring
  simp_rw [heq]
  simpa [J, Fintype.card_prod, Nat.mul_assoc] using h


private theorem skew_face_bound {d m : ℕ} {s : ℤ} {r : ℕ} {C : ℝ}
    (hC : 0 < C)
    (hp : ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
      ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
        C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ))))
    (hspec : PhaseSpectrumParseval.Stmt)
    {Φ : FluxPotential d m} (hΦ : ∀ l i j β, TorusSmooth (Φ l i j β))
    {B : ℝ} (hB : 0 ≤ B)
    (hΦj : ∀ l i j β α, CellJetBound r B (fun y => (Φ l i j β y α : ℂ)))
    {u : Point d → Vec (Fin d × Fin m)} (hu : TorusSmooth u)
    (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d) (e : PhaseGrad d m) :
    phaseWeight 1 s k *
      ‖average (fun y => inner ℂ (phaseComplex (u y))
        (phaseProbeFace Φ n y (cellCharacter k y • e)))‖ ≤
      ((d * m * d * d * m : ℕ) : ℝ) * C * B * ‖e‖ * phaseNorm s (phaseSlice u) := by
  classical
  let J := (Fin d × Fin m) × Fin d × Fin d × Fin m
  let a (j : J) (y : Point d) : ℂ := Φ j.2.1 j.1.1 j.2.2.1 j.2.2.2 y j.1.2
  let i (j : J) := j.1
  let c (j : J) := (n j.2.1 : ℂ) * e (j.2.2.1, j.2.2.2)
  have ha (j : J) : TorusSmooth (a j) := by
    have hs := component_smooth (hΦ j.2.1 j.1.1 j.2.2.1 j.2.2.2) j.1.2
    exact ⟨Complex.ofRealCLM.contDiff.comp hs.1,
      fun y z => congrArg Complex.ofReal (hs.2 y z)⟩
  have hc (j : J) : ‖c j‖ ≤ ‖e‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real]
    have hn' := PiLp.norm_apply_le n j.2.1
    rw [hn] at hn'
    simpa using mul_le_mul hn' (PiLp.norm_apply_le e (j.2.2.1,j.2.2.2))
      (norm_nonneg _) zero_le_one
  have h := modulated_sum hC hp hspec hu a ha i c hB (norm_nonneg e)
    (fun j => hΦj j.2.1 j.1.1 j.2.2.1 j.2.2.2 j.1.2) hc
    k (fun j => modulation_integrable (component_smooth hu (i j)) (ha j) k)
  have heq (y : Point d) : inner ℂ (phaseComplex (u y))
        (phaseProbeFace Φ n y (cellCharacter k y • e)) =
      ∑ j : J, c j * ((u y (i j) : ℂ) * a j y * cellCharacter k y) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, phaseComplex, phaseProbeFace,
      phasePhiAct, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Complex.conj_ofReal,
      Fintype.sum_prod_type, J, a, i, c, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k' _
    apply Finset.sum_congr rfl
    intro β _
    ring
  simp_rw [heq]
  simpa [J, Fintype.card_prod, Nat.mul_assoc] using h


private theorem probe_symbol {d : ℕ} (n : Point d) (k : PhaseMode d) (i : Fin d) :
    cellSymbol k (project n (basis i)) =
      Complex.I * (project n (phaseFreq k) i : ℂ) := by
  have h : inner ℝ (lattice k) (project n (basis i)) =
      inner ℝ (basis i) (project n (lattice k)) := by
    simp only [project, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (lattice k) (basis i), real_inner_comm (lattice k) n,
      real_inner_comm (basis i) n]
    ring
  rw [cellSymbol, h]
  simp [phaseFreq, project, basis, EuclideanSpace.inner_single_left,
    real_inner_smul_right, mul_sub]
  ring

private theorem probe_gradient_deriv {d m : ℕ} (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (z : Point d × ℝ)
    (he : DifferentiableAt ℝ (phaseProbeE n k u) z.2) (i : Fin d) (a : Fin d × Fin m) :
    liftDeriv n i (phaseProbeGradient n k u) z a =
      cellCharacter k z.1 * (Complex.I * (project n (phaseFreq k) i : ℂ) *
        phaseProbeE n k u z.2 a - (n i : ℂ) * deriv (phaseProbeE n k u) z.2 a) := by
  have hc := ((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).hasFDerivAt.comp
    z hasFDerivAt_fst
  have hv := he.hasFDerivAt.comp z hasFDerivAt_snd
  have hd := hc.smul hv
  rw [liftDeriv, show fderiv ℝ (phaseProbeGradient n k u) z = _ from hd.fderiv]
  change cellCharacter k z.1 * (fderiv ℝ (phaseProbeE n k u) z.2 (-n i)) a +
      fderiv ℝ (cellCharacter k) z.1 (project n (basis i)) * phaseProbeE n k u z.2 a = _
  rw [(TorusCharacterCalc.proof d k).2.2, probe_symbol, ← fderiv_apply_one_eq_deriv]
  have ht : (-n i : ℝ) = (-n i : ℝ) • (1 : ℝ) := by simp
  conv_lhs => rw [ht, map_smul]
  simp [PiLp.smul_apply, Complex.real_smul]
  ring

private theorem derivative_coefficient_bound {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (k : PhaseMode d) (e e' : PhaseGrad d m) (i : Fin d) (a : Fin d × Fin m) :
    ‖Complex.I * (project n (phaseFreq k) i : ℂ) * e a - (n i : ℂ) * e' a‖ ≤
      phaseP n k * ‖e‖ + ‖e'‖ := by
  have h1 : ‖project n (phaseFreq k) i‖ ≤ phaseP n k := PiLp.norm_apply_le _ _
  have h2 := PiLp.norm_apply_le n i
  rw [hn] at h2
  calc
    _ ≤ ‖Complex.I * (project n (phaseFreq k) i : ℂ) * e a‖ + ‖(n i : ℂ) * e' a‖ :=
      norm_sub_le _ _
    _ = ‖project n (phaseFreq k) i‖ * ‖e a‖ + ‖n i‖ * ‖e' a‖ := by
      simp
    _ ≤ _ := by
      simpa using add_le_add (mul_le_mul h1 (PiLp.norm_apply_le e a) (norm_nonneg _)
        (norm_nonneg _)) (mul_le_mul h2 (PiLp.norm_apply_le e' a) (norm_nonneg _) zero_le_one)


private theorem rem_slice_bound {d m : ℕ} {s : ℤ} {r : ℕ} {C : ℝ}
    (hC : 0 < C)
    (hp : ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
      ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
        C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ))))
    (hspec : PhaseSpectrumParseval.Stmt)
    {A : Coeff d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    (hA : SmoothCoefficients A) (hχ : ∀ j β, TorusSmooth (χ j β))
    (hΦ : ∀ l i j β, TorusSmooth (Φ l i j β))
    {B : ℝ} (hB : 0 ≤ B)
    (hΦj : ∀ l i j β α, CellJetBound r B (fun y => (Φ l i j β y α : ℂ)))
    (hAj : ∀ i l α γ j β, CellJetBound r B
      (fun y => ((A y i l α γ * χ j β y γ : ℝ) : ℂ)))
    {g : Point d → Vec (Fin d × Fin m)} (hg : TorusSmooth g)
    (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (t : ℝ)
    (he : DifferentiableAt ℝ (phaseProbeE n k u) t) :
    phaseWeight 1 s k * ‖average (fun y => inner ℂ (phaseComplex (g y))
      (phaseProbeR A χ Φ n (phaseProbeGradient n k u) (y, t)))‖ ≤
      (((d * m * d * m * d * m : ℕ) : ℝ) + ((d * m * d * d * m : ℕ) : ℝ)) * C * B *
        (phaseP n k * ‖phaseProbeE n k u t‖ + ‖deriv (phaseProbeE n k u) t‖) *
        phaseNorm s (phaseSlice g) := by
  classical
  let J := (Fin d × Fin m) × (Fin d × Fin m) × Fin d × Fin m
  let L := (Fin d × Fin m) × Fin d × Fin d × Fin m
  let a (j : J) (y : Point d) : ℂ :=
    (A (y - t • n) j.1.1 j.2.1.1 j.1.2 j.2.1.2 * χ j.2.2.1 j.2.2.2 (y - t • n) j.2.1.2 : ℝ)
  let b (j : L) (y : Point d) : ℂ :=
    Φ j.2.1 j.1.1 j.2.2.1 j.2.2.2 (y - t • n) j.1.2
  let c (l : Fin d) (j : Fin d × Fin m) :=
    Complex.I * (project n (phaseFreq k) l : ℂ) * phaseProbeE n k u t j -
      (n l : ℂ) * deriv (phaseProbeE n k u) t j
  let D := phaseP n k * ‖phaseProbeE n k u t‖ + ‖deriv (phaseProbeE n k u) t‖
  have hD : 0 ≤ D := by dsimp [D, phaseP]; positivity
  have ha (j : J) : TorusSmooth (a j) ∧ CellJetBound r B (a j) := by
    have hAs : TorusSmooth (fun y => A y j.1.1 j.2.1.1 j.1.2 j.2.1.2) :=
      ⟨hA.2 _ _ _ _, fun y z => congrArg (fun T : Tensor d m => T j.1.1 j.2.1.1 j.1.2 j.2.1.2) (hA.1 y z)⟩
    have hcs := component_smooth (hχ j.2.2.1 j.2.2.2) j.2.1.2
    have hs : TorusSmooth (fun y => (A y j.1.1 j.2.1.1 j.1.2 j.2.1.2 *
        χ j.2.2.1 j.2.2.2 y j.2.1.2 : ℝ)) :=
      ⟨hAs.1.mul hcs.1, fun y z => by simp only [hAs.2 y z, hcs.2 y z]⟩
    have hsc : TorusSmooth (fun y => ((A y j.1.1 j.2.1.1 j.1.2 j.2.1.2 *
        χ j.2.2.1 j.2.2.2 y j.2.1.2 : ℝ) : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp hs.1, fun y z => congrArg Complex.ofReal (hs.2 y z)⟩
    simpa only [a, sub_eq_add_neg] using shift_jet hsc
      (hAj j.1.1 j.2.1.1 j.1.2 j.2.1.2 j.2.2.1 j.2.2.2) (-(t • n))

  have hb (j : L) : TorusSmooth (b j) ∧ CellJetBound r B (b j) := by
    have hs := component_smooth (hΦ j.2.1 j.1.1 j.2.2.1 j.2.2.2) j.1.2
    have hsc : TorusSmooth (fun y => (Φ j.2.1 j.1.1 j.2.2.1 j.2.2.2 y j.1.2 : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp hs.1, fun y z => congrArg Complex.ofReal (hs.2 y z)⟩
    simpa only [b, sub_eq_add_neg] using shift_jet hsc
      (hΦj j.2.1 j.1.1 j.2.2.1 j.2.2.2 j.1.2) (-(t • n))
  have h₁ := modulated_sum hC hp hspec hg a (fun j => (ha j).1) (fun j => j.1)
    (fun j => c j.2.1.1 (j.2.2.1,j.2.2.2)) hB hD (fun j => (ha j).2)
    (fun j => derivative_coefficient_bound n hn k _ _ _ _) k
    (fun j => modulation_integrable (component_smooth hg j.1) (ha j).1 k)
  have h₂ := modulated_sum hC hp hspec hg b (fun j => (hb j).1) (fun j => j.1)
    (fun j => c j.2.1 (j.2.2.1,j.2.2.2)) hB hD (fun j => (hb j).2)
    (fun j => derivative_coefficient_bound n hn k _ _ _ _) k
    (fun j => modulation_integrable (component_smooth hg j.1) (hb j).1 k)
  let U (y : Point d) := ∑ j : J, c j.2.1.1 (j.2.2.1,j.2.2.2) *
    ((g y j.1 : ℂ) * a j y * cellCharacter k y)
  let V (y : Point d) := ∑ j : L, c j.2.1 (j.2.2.1,j.2.2.2) *
    ((g y j.1 : ℂ) * b j y * cellCharacter k y)
  have hiU : Integrable U (torus d) := integrable_finsetSum _ fun j _ =>
    (modulation_integrable (component_smooth hg j.1) (ha j).1 k).const_mul _
  have hiV : Integrable V (torus d) := integrable_finsetSum _ fun j _ =>
    (modulation_integrable (component_smooth hg j.1) (hb j).1 k).const_mul _
  have heq (y : Point d) : inner ℂ (phaseComplex (g y))
      (phaseProbeR A χ Φ n (phaseProbeGradient n k u) (y,t)) = U y - V y := by
    simp only [phaseProbeR, phaseTensor, phaseChiAct, phasePhiAct,
      PiLp.inner_apply, RCLike.inner_apply, phaseComplex, WithLp.ofLp_toLp,
      PiLp.sub_apply, Complex.conj_ofReal, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [U, J, Fintype.sum_prod_type, a, c, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      simp_rw [probe_gradient_deriv n k u (y,t) he]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro γ _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring
    · simp only [V, L, Fintype.sum_prod_type, b, c, Finset.sum_mul]
      simp_rw [probe_gradient_deriv n k u (y,t) he]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring
  simp_rw [heq]
  unfold average
  rw [integral_sub hiU hiV]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos s k).le).trans
  rw [mul_add]
  have hh := add_le_add h₁ h₂
  change phaseWeight 1 s k * ‖average U‖ + phaseWeight 1 s k * ‖average V‖ ≤ _ at hh
  apply hh.trans
  dsimp only [D]
  simp only [J, L, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring_nf
  rfl


private def real_gradient {d m : ℕ} (n : Point d) (v : LiftFunction d m) (t : ℝ) :
    Point d → Vec (Fin d × Fin m) := fun y => vec fun a => liftDeriv n a.1 v (y,t) a.2

private theorem real_gradient_smooth {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (real_gradient n v t) := by
  have hs (i : Fin d) := TailAux.sliceSmooth
    (TailAux.nearDirection hv.1 (project n (basis i), -n i))
    (TailAux.directionPeriodic hv.1 hv.2.1 _) ht
  refine ⟨(contDiff_piLp 2).2 (fun a => (component_smooth (hs a.1) a.2).1), ?_⟩
  intro y j
  apply PiLp.ext
  intro a
  exact (component_smooth (hs a.1) a.2).2 y j

private def tangential_gradient {d m : ℕ} (n : Point d) (v : LiftFunction d m) :
    Point d → Vec (Fin d × Fin m) :=
  fun y => vec fun a => fderiv ℝ (fun x => v (x,0)) y (project n (basis a.1)) a.2

private theorem tangential_gradient_smooth {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) : TorusSmooth (tangential_gradient n v) := by
  have hs := TailAux.sliceSmooth hv.1 hv.2.1 (t := 0) le_rfl
  refine ⟨(contDiff_piLp 2).2 fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp
      ((hs.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const), ?_⟩
  intro y j
  apply PiLp.ext
  intro a
  let f : Point d → Value m := fun x => v (x,0)
  have h : (fun x => f (x + lattice j)) = f := funext fun x => hs.2 x j
  have hh := congrArg (fun f : Point d → Value m => fderiv ℝ f y) h
  rw [fderiv_comp_add_right (f := f)] at hh
  exact congrArg (fun D : Point d →L[ℝ] Value m => D (project n (basis a.1)) a.2) hh

private theorem tangent_fourier_norm {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (s : ℤ) :
    phaseNorm s (phaseSlice (tangential_gradient n v)) =
      phaseNorm s (fun j => phaseP n j • phaseU n v 0 j) := by
  have hs := TailAux.sliceSmooth hv.1 hv.2.1 (t := 0) le_rfl
  have hcoeff (j : PhaseMode d) :
      phaseSlice (tangential_gradient n v) j =
        Complex.I • phaseNormal (project n (phaseFreq j)) (phaseU n v 0 j) := by
    apply PiLp.ext
    intro a
    let f := fun y : Point d => (v (y,0) a.2 : ℂ)
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) a.2)
    have hf : TorusSmooth f := ⟨L.contDiff.comp hs.1, fun y z => congrArg L (hs.2 y z)⟩
    have hd (y : Point d) : (tangential_gradient n v y a : ℂ) =
        fderiv ℝ f y (project n (basis a.1)) := by
      rw [show f = L ∘ (fun y => v (y,0)) from rfl,
        (L.hasFDerivAt.comp y ((hs.1.differentiable (by simp) y).hasFDerivAt)).fderiv]
      rfl
    change cellCoeff (fun y => (tangential_gradient n v y a : ℂ)) j = _
    simp_rw [hd]
    rw [TorusFourierDerivative.proof d f hf, probe_symbol]
    simp [phaseNormal, phaseU, phaseMoving, phaseSlice, f, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  unfold phaseNorm
  congr 1
  apply tsum_congr
  intro j
  rw [hcoeff j, norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (show 0 ≤ phaseP n j from norm_nonneg _)]
  have hnorm : ‖phaseNormal (project n (phaseFreq j)) (phaseU n v 0 j)‖ =
      phaseP n j * ‖phaseU n v 0 j‖ := by
    rw [EuclideanSpace.norm_eq, phaseP, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    simp only [phaseNormal, PiLp.toLp_apply, Fintype.sum_prod_type, norm_mul, Complex.norm_real,
      mul_pow, ← Finset.mul_sum, Finset.sum_mul]
  rw [hnorm]

private theorem tangent_gradient_complex {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (hn : ‖n‖ = 1) (y : Point d) :
    phaseComplex (tangential_gradient n v y) =
      phaseLiftE n v (y,0) - phaseNormal n (phaseContract n (phaseLiftE n v (y,0))) := by
  have hn' : ∑ i, n i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hsum : ∑ i, n i • (project n (basis i), -n i) = ((0,-1) : Point d × ℝ) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, project, basis, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, smul_sub, Finset.sum_sub_distrib, smul_smul, ← pow_two]
      rw [sub_eq_zero, ← Finset.sum_smul, hn', one_smul]
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
    · simp [Prod.snd_sum, ← pow_two, hn']
  have hL := ((TailAux.nearAt hv.1 (z := (y,0)) le_rfl).differentiableAt (by simp)).hasFDerivAt
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
  have hmap : HasFDerivAt (fun x : Point d => (x, (0 : ℝ))) L y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const (0 : ℝ) y)
  have hslice : fderiv ℝ (fun x => v (x,0)) y = _ := (hL.comp y hmap).fderiv
  have hsum' := congrArg (fderiv ℝ v (y,0)) hsum
  simp only [map_sum, map_smul] at hsum'
  apply PiLp.ext
  intro a
  change ((fderiv ℝ (fun x => v (x,0)) y (project n (basis a.1)) a.2 : ℝ) : ℂ) = _
  rw [hslice]
  simp only [phaseLiftE, phaseNormal, phaseContract, PiLp.toLp_apply, PiLp.sub_apply,
    liftDeriv, ContinuousLinearMap.comp_apply]
  have hh := congrArg (EuclideanSpace.proj (𝕜 := ℝ) a.2) hsum'
  simp only [map_sum, map_smul, smul_eq_mul] at hh
  change (∑ i, n i * fderiv ℝ v (y,0) (project n (basis i), -n i) a.2) =
    fderiv ℝ v (y,0) (0,-1) a.2 at hh
  push_cast [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  rw [hh]
  congr 1
  have he : ((project n (basis a.1), 0) : Point d × ℝ) =
      (project n (basis a.1), -n a.1) - n a.1 • ((0,-1) : Point d × ℝ) := by ext <;> simp
  change fderiv ℝ v (y,0) (project n (basis a.1),0) a.2 = _
  rw [he, map_sub, map_smul]
  rfl


/-- NOTE §4. Weighted errors in the concentrated adjoint probe identity. -/
public theorem PhaseProbeError.of_inputs
    (hid : PhaseProbeIdentity.Stmt) (hpair : PhaseModulatedPair.Stmt)
    (hdepth : PhaseDepthSpectra.Stmt) : PhaseProbeError.Stmt := by
  have hspec : PhaseSpectrumParseval.Stmt := PhaseSpectrumParseval.proof
  have hface : PhaseFaceJet.Stmt := PhaseFaceJet.proof
  intro d s hd
  obtain ⟨r, C, hC, hp⟩ := hpair d s
  refine ⟨r + 2 * d + 6, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨B, hB, hcell⟩ := probe_cell_bounds d m r ell M hell hM
  let K₁ : ℝ := ((m * d * m : ℕ) : ℝ) * C * B
  let K₂ : ℝ := ((d * m * d * d * m : ℕ) : ℝ) * C * B
  let K₃ : ℝ := (((d * m * d * m * d * m : ℕ) : ℝ) +
    ((d * m * d * d * m : ℕ) : ℝ)) * C * B
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  let K := 1 + K₁ + K₂ + K₃
  refine ⟨K, by dsimp [K]; linarith, ?_⟩
  intro A hAS hAE hAJ χ hχ n v hn hv hEq k u hk _ hprobe
  dsimp only
  obtain ⟨Φ, hΦ, hχj, hΦj, hAj⟩ := hcell A χ hAE hAS hAJ hχ
  have hχs (j : Fin d) (β : Fin m) : TorusSmooth (χ j β) :=
    ⟨(hχ j β).1, (hχ j β).2.1⟩
  have hΦs (l i j : Fin d) (β : Fin m) : TorusSmooth (Φ l i j β) :=
    ⟨(hΦ.1 l i j β).1, (hΦ.1 l i j β).2.1⟩
  have hAstar := (CellAdjointCoefficients.proof d m ell A).2.1 hAS
  let e := phaseProbeE n k u
  let g := fun t => phaseNorm s (phaseE n v t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let face := fun y => inner ℂ (phaseComplex (tangential_gradient n v y))
    (phaseProbeFace Φ n y (cellCharacter k y • e 0))
  let corr := fun y => inner ℂ (phaseComplex (traceFlux A n v y))
    (phaseChiAct χ y (cellCharacter k y • e 0))
  let rem := fun z => inner ℂ (phaseLiftE n v z)
    (phaseProbeR (adjoint A) χ Φ n (phaseProbeGradient n k u) z)
  obtain ⟨_, _, hrem, hidentity⟩ := hid A χ Φ hAS hχ hΦ n v hn hv hEq k u hk hprobe
  change _ = _ at hidentity
  have hfaceEq (y : Point d) := tangent_gradient_complex hv hn.1 y
  simp_rw [← hfaceEq] at hidentity
  change _ = average face - average corr + ∫ z, rem z ∂cylinderMeasure d at hidentity
  have hf := skew_face_bound hC hp hspec hΦs hB.le hΦj (tangential_gradient_smooth hv)
    n hn.1 k (e 0)
  rw [tangent_fourier_norm hv s] at hf
  have hc := corrector_face_bound hC hp hspec hχs hB.le hχj (hface A n v hAS hv).1 k (e 0)
  change phaseWeight 1 s k * ‖average face‖ ≤
    K₂ * ‖e 0‖ * phaseNorm s (fun j => phaseP n j • phaseU n v 0 j) at hf
  change phaseWeight 1 s k * ‖average corr‖ ≤
    K₁ * ‖e 0‖ * phaseNorm s (phaseSlice (traceFlux A n v)) at hc
  obtain ⟨E, Q, _, _, hE, _, hrep, _⟩ :=
    hdepth A n v hd hm hAS ⟨ell, hell, hAE⟩ hn hv hEq 1 s zero_lt_one
  have hEμ := hE.mono_measure (Measure.restrict_le_self (s := Ioi (0 : ℝ)))
  have hg : MemLp g 2 μ := by
    have hEn : MemLp (fun t => ‖E t‖) 2 μ := hEμ.norm
    refine (memLp_congr_ae ?_).1 hEn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hgs := real_gradient_smooth hv ht.le
    have hgs' : TorusSmooth (fun y => real_gradient n v t (y + t • n)) :=
      ⟨hgs.1.comp (contDiff_id.add contDiff_const), fun y z => by
        change real_gradient n v t (y + lattice z + t • n) = _
        rw [show y + lattice z + t • n = y + t • n + lattice z by abel, hgs.2]⟩
    obtain ⟨x, hx, hnorm⟩ := (hspec _ hgs').2.2 1 s zero_lt_one
    have heq : E t = x := by
      apply Subtype.ext
      funext j
      exact ((hrep t ht).1 j).trans (hx j).symm
    rw [heq, hnorm rfl]
    rfl
  have hed (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ e t := by
    obtain ⟨U, hU, hsub, hu⟩ := hprobe.1
    have htU := hU.mem_nhds (hsub (show t ∈ Ici (0 : ℝ) from ht.le))
    have hu' := (hu.deriv_of_isOpen (m := ∞) hU (by simp)).contDiffAt htU
    have hu₀ := hu.contDiffAt htU
    apply (differentiableAt_piLp 2).2
    intro a
    change DifferentiableAt ℝ (fun t => Complex.I *
      ((project n (phaseFreq k) a.1 : ℂ) * u t a.2) - (n a.1 : ℂ) * deriv u t a.2) t
    exact (((((EuclideanSpace.proj (𝕜 := ℂ) a.2).restrictScalars ℝ).differentiableAt.comp t
        (hu₀.differentiableAt (by simp))).const_mul _).const_mul _).sub
      ((((EuclideanSpace.proj (𝕜 := ℂ) a.2).restrictScalars ℝ).differentiableAt.comp t
        (hu'.differentiableAt (by simp))).const_mul _)

  let := TailAux.torusFinite (d := d)
  have hR : Integrable (fun t => average (fun y => rem (y,t))) μ := hrem.integral_prod_right
  have hRbound : ∀ᵐ t ∂μ, phaseWeight 1 s k * ‖average (fun y => rem (y,t))‖ ≤
      K₃ * (phaseP n k * ‖e t‖ + ‖deriv e t‖) * ‖g t‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hgs := real_gradient_smooth hv ht.le
    have h := rem_slice_bound hC hp hspec hAstar hχs hΦs hB.le hΦj hAj hgs n hn.1 k u t (hed t ht)
    have hh := slice_shift_norm hgs (t • n) s
    change g t = phaseNorm s (phaseSlice (real_gradient n v t)) at hh
    rw [← hh] at h
    rw [Real.norm_of_nonneg (show 0 ≤ g t from norm_nonnegative s _)]
    exact h
  have hr := depth_error hprobe.2.2.1 hprobe.2.2.2.1 hg hR
    (norm_nonneg _) hK₃ (weight_pos s k).le hRbound
  change Integrable rem ((torus d).prod μ) at hrem
  change phaseWeight 1 s k * ‖∫ t, (∫ y, rem (y,t) ∂torus d) ∂μ‖ ≤ _ at hr
  rw [← integral_prod_symm _ hrem] at hr
  rw [hidentity]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le (average face - average corr) (∫ z, rem z ∂cylinderMeasure d)).trans
    (add_le_add (norm_sub_le (average face) (average corr)) le_rfl)) (weight_pos s k).le).trans
  rw [mul_add, mul_add]
  have htotal := add_le_add (add_le_add hf hc) hr
  refine htotal.trans ?_
  have h1 : K₁ ≤ K := by dsimp [K]; linarith
  have h2 : K₂ ≤ K := by dsimp [K]; linarith
  have h3 : K₃ ≤ K := by dsimp [K]; linarith
  have hfp := norm_nonnegative s (fun j => phaseP n j • phaseU n v 0 j)
  have hhp := norm_nonnegative s (phaseSlice (traceFlux A n v))
  have hD : 0 ≤ phaseP n k * normLp 2 μ e + normLp 2 μ (deriv e) :=
    add_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hg' : 0 ≤ normLp 2 μ g := ENNReal.toReal_nonneg
  calc
    _ ≤ K * ‖e 0‖ * phaseNorm s (fun j => phaseP n j • phaseU n v 0 j) +
        K * ‖e 0‖ * phaseNorm s (phaseSlice (traceFlux A n v)) +
        K * (phaseP n k * normLp 2 μ e + normLp 2 μ (deriv e)) * normLp 2 μ g :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hfp)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hhp))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hD) hg')
    _ = _ := by ring

end BoundaryLayers
