/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Reciprocity
public import BoundaryLayers.Statements.Phase.Bounds
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §6. SZ17 L1280–1310 and L1415–1428.
The two tangential directions in the cross pairing must both be corrected
when passing to the difference of the true tangential traces. -/

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem nNormNonneg (s : ℤ) (u : PhaseMode d → PhaseVec (Fin m)) :
    0 ≤ phaseNorm s u := Real.sqrt_nonneg _

private theorem dirSmooth {u : Field d m} (hu : TorusSmooth u) (a : Point d) :
    TorusSmooth (fun y => fderiv ℝ u y a) := by
  refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro x z
  have h : (fun y => u (y + lattice z)) = u := funext fun y => hu.2 y z
  change fderiv ℝ u (x + lattice z) a = fderiv ℝ u x a
  rw [← fderiv_comp_add_right, h]

private theorem pairIntegrable {ι : Type} [Fintype ι]
    (parseval : PhaseSpectrumParseval.Stmt) {u v : Point d → Vec ι}
    (hu : TorusSmooth u) (hv : TorusSmooth v) :
    Integrable (fun y => inner ℝ (u y) (v y)) (torus d) := by
  have hf := (parseval u hu).1
  have hg := (parseval v hv).1
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

private theorem pairComm {ι : Type} [Fintype ι] (u v : Point d → Vec ι) :
    phasePair u v = phasePair v u := by
  unfold phasePair average
  congr 1
  funext y
  exact real_inner_comm _ _

private theorem pairSub {ι : Type} [Fintype ι] (p : PhaseSpectrumParseval.Stmt)
    {u v f : Point d → Vec ι} (hu : TorusSmooth u) (hv : TorusSmooth v)
    (hf : TorusSmooth f) :
    phasePair (u - v) f = phasePair u f - phasePair v f := by
  unfold phasePair average
  simp only [Pi.sub_apply, inner_sub_left]
  exact integral_sub (pairIntegrable p hu hf) (pairIntegrable p hv hf)

private def dirPair (f u : Field d m) (a : Point d) : ℝ :=
  phasePair f (fun y => fderiv ℝ u y a)

private theorem dirPairSub (p : PhaseSpectrumParseval.Stmt)
    {f u : Field d m} (hf : TorusSmooth f) (hu : TorusSmooth u) (a b : Point d) :
    dirPair f u (a - b) = dirPair f u a - dirPair f u b := by
  unfold dirPair phasePair average
  simp only [map_sub, inner_sub_right]
  exact integral_sub (pairIntegrable p hf (dirSmooth hu a))
    (pairIntegrable p hf (dirSmooth hu b))

private theorem dirPairTangent (p : PhaseSpectrumParseval.Stmt)
    {f u : Field d m} (hf : TorusSmooth f) (hu : TorusSmooth u)
    (n : Point d) (i j : Fin d) :
    dirPair f u (tangent n i j) =
      n i * dirPair f u (basis j) - n j * dirPair f u (basis i) := by
  unfold tangent dirPair phasePair average
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
  rw [integral_sub ((pairIntegrable p hf (dirSmooth hu (basis j))).const_mul _)
      ((pairIntegrable p hf (dirSmooth hu (basis i))).const_mul _),
    integral_const_mul, integral_const_mul]

private theorem tangentIBP (p : PhaseSpectrumParseval.Stmt)
    {f u : Field d m} (hf : TorusSmooth f) (hu : TorusSmooth u)
    (n : Point d) (i j : Fin d) :
    dirPair u f (tangent n i j) = -dirPair f u (tangent n i j) := by
  have h (a : Fin d) : dirPair u f (basis a) = -dirPair f u (basis a) := by
    have h := (TorusInnerIBP.proof d m f u hf hu a).2.2
    simpa only [dirPair, phasePair, average, derivCoord, real_inner_comm] using h
  rw [dirPairTangent p hu hf, dirPairTangent p hf hu, h, h]
  ring

private def testBlock (φ : Point d → Vec (NeumannIndex d m)) (i j : Fin d) : Field d m :=
  fun y => vec fun α => φ y (i, j, α)

private theorem testBlockSmooth {φ : Point d → Vec (NeumannIndex d m)}
    (hφ : TorusSmooth φ) (i j : Fin d) : TorusSmooth (testBlock φ i j) := by
  refine ⟨(contDiff_piLp 2).2 fun α => ?_, fun y z => by simp [testBlock, hφ.2 y z]⟩
  exact (contDiff_piLp 2).1 hφ.1 (i, j, α)

private theorem testBlockNorm (p : PhaseSpectrumParseval.Stmt)
    {φ : Point d → Vec (NeumannIndex d m)} (hφ : TorusSmooth φ) (i j : Fin d) :
    normLp 2 (torus d) (testBlock φ i j) ≤ normLp 2 (torus d) φ := by
  unfold normLp
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [hp]
  rw [← lpNorm_norm (p φ hφ).1.aestronglyMeasurable 2]
  apply lpNorm_mono_real (p φ hφ).1.norm
  intro y
  change ‖testBlock φ i j y‖ ≤ ‖φ y‖
  have hsq : ‖testBlock φ i j y‖ ^ 2 ≤ ‖φ y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type]
    change (∑ α : Fin m, φ y (i, j, α) ^ 2) ≤ _
    apply le_trans (Finset.single_le_sum (f := fun j => ∑ α : Fin m, φ y (i, j, α) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun a : Fin d => ∑ b : Fin d, ∑ α : Fin m, φ y (a, b, α) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (testBlock φ i j y), norm_nonneg (φ y)]

private theorem tangentNorm (n : Point d) (i j : Fin d) :
    ‖tangent n i j‖ ≤ 2 * ‖n‖ := by
  calc
    _ ≤ ‖n i • basis j‖ + ‖n j • basis i‖ := norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, basis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      linarith [PiLp.norm_apply_le n i, PiLp.norm_apply_le n j]

private theorem tangentDiff (n n' : Point d) (i j : Fin d) :
    tangent n i j - tangent n' i j = tangent (n - n') i j := by
  simp only [tangent, PiLp.sub_apply, sub_smul]
  abel

private theorem phaseAtZero (n : Point d) (v : LiftFunction d m) :
    phaseU n v 0 = phaseSlice (fun y => v (y, 0)) := by
  unfold phaseU phaseMoving
  simp only [zero_smul, add_zero]

private theorem datumPair (p : PhaseSpectrumParseval.Stmt)
    (n : Point d) {g : Fin d → Fin d → Field d m} {u : Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hu : TorusSmooth u) :
    phasePair (liftTangentDatum n g) u =
      -(∑ i, ∑ j, dirPair (g i j) u (tangent n i j)) := by
  rw [pairComm]
  have he : phasePair u (liftTangentDatum n g) =
      ∑ i, ∑ j, dirPair u (g i j) (tangent n i j) := by
    unfold phasePair average liftTangentDatum dirPair
    simp only [inner_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact integral_finsetSum _ (fun j _ => pairIntegrable p hu (dirSmooth (hg i j) _))
    · intro i hi
      exact integrable_finsetSum _ fun j _ => pairIntegrable p hu (dirSmooth (hg i j) _)
  rw [he]
  simp_rw [tangentIBP p (hg _ _) hu, Finset.sum_neg_distrib]

private theorem tracePair (p : PhaseSpectrumParseval.Stmt)
    (n : Point d) (v : LiftFunction d m) (φ : Point d → Vec (NeumannIndex d m))
    (hv : TorusSmooth (fun y => v (y, 0))) (hφ : TorusSmooth φ) :
    phasePair (traceTangents n v) φ =
      ∑ i, ∑ j, dirPair (testBlock φ i j) (fun y => v (y, 0)) (tangent n i j) := by
  rw [pairComm]
  unfold phasePair average dirPair
  have he (y : Point d) : inner ℝ (φ y) (traceTangents n v y) =
      ∑ i, ∑ j, inner ℝ (testBlock φ i j y)
        (fderiv ℝ (fun y => v (y, 0)) y (tangent n i j)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      traceTangents, testBlock, vec, mul_comm]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ fun j _ => pairIntegrable p (testBlockSmooth hφ i j)
      (dirSmooth hv _)
  · intro i hi
    exact integrable_finsetSum _ fun j _ => pairIntegrable p (testBlockSmooth hφ i j)
      (dirSmooth hv _)

private def sumDir (n : Point d) (g : Fin d → Fin d → Field d m) (u : Field d m) : ℝ :=
  ∑ i, ∑ j, dirPair (g i j) u (tangent n i j)

private theorem sumDirDiff (p : PhaseSpectrumParseval.Stmt) (n n' : Point d)
    {g : Fin d → Fin d → Field d m} {u : Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hu : TorusSmooth u) :
    sumDir n g u - sumDir n' g u = sumDir (n - n') g u := by
  unfold sumDir
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← dirPairSub p (hg i j) hu, tangentDiff]

private theorem sumBound (f : Fin d → Fin d → ℝ) (K : ℝ)
    (h : ∀ i j, f i j ≤ K) : ∑ i, ∑ j, f i j ≤ (d : ℝ) * d * K := by
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, K :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [mul_assoc]

private theorem sumDirBound (n : Point d) (g : Fin d → Fin d → Field d m)
    (u : Field d m) (K : ℝ) (h : ∀ i j, |dirPair (g i j) u (tangent n i j)| ≤ K) :
    |sumDir n g u| ≤ (d : ℝ) * d * K := by
  unfold sumDir
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  exact sumBound _ _ h

private theorem dualSelf {ι : Type} [Fintype ι] (p : PhaseSpectrumParseval.Stmt)
    (f : Point d → Vec ι) (hf : TorusSmooth f) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ φ, TorusSmooth φ → |phasePair f φ| ≤ B * normLp 2 (torus d) φ) :
    LpBound 2 (torus d) f B := by
  have hm := (p f hf).1
  have he : phasePair f f = normLp 2 (torus d) f ^ 2 := by
    rw [TailAux.normLpTwoSq hm]
    simp only [phasePair, average, real_inner_self_eq_norm_sq]
  have hself := h f hf
  rw [he, abs_of_nonneg (sq_nonneg _)] at hself
  refine ⟨by simpa [exponent] using hm, ?_⟩
  by_contra! hc
  have hn : 0 < normLp 2 (torus d) f := hB.trans_lt hc
  nlinarith [mul_pos (sub_pos.mpr hc) hn]

private theorem layerMono {n : Point d} {v : LiftFunction d m} {s : ℤ} {B D : ℝ}
    (h : PhaseLayerBound s n v B) (hle : B ≤ D) : PhaseLayerBound s n v D :=
  ⟨fun t ht => (h.1 t ht).trans hle, ⟨h.2.1.1, h.2.1.2.trans hle⟩,
    ⟨h.2.2.1, h.2.2.2.trans hle⟩⟩

public theorem PhaseNeumannPair.of_inputs
    (layer : PhaseLayerEstimates.Stmt) (cross : PhaseCrossPair.Stmt)
    (sizes : PhaseInputSizes.Stmt) (solve : PhaseInputSolve.Stmt)
    (face : PhaseFaceJet.Stmt) (parseval : PhaseSpectrumParseval.Stmt)
    (pair : PhaseSlicePair.Stmt) : PhaseNeumannPair.Stmt := by
  intro d hd
  have hdpos : 0 < d := by omega
  let D : ℝ := (d : ℝ) * d
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨loss, hlayer⟩ := layer d hd
  let s : ℤ := (loss : ℤ) + 1
  obtain ⟨rs, hs⟩ := hlayer (s + 1)
  obtain ⟨rr, hr⟩ := hlayer (-s)
  obtain ⟨rc, hc⟩ := cross d s hd
  obtain ⟨rg, hg⟩ := sizes d (s + 1 + loss)
  obtain ⟨_, h0⟩ := sizes d 0
  obtain ⟨_, hpot⟩ := sizes d (s + 1)
  let k := rs + rr + rc + rg
  refine ⟨k, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨Cs, hCs, Hs⟩ := hs m ell M hm hell hM
  obtain ⟨Cr, hCr, Hr⟩ := hr m ell M hm hell hM
  obtain ⟨Cc, hCc, Hc⟩ := hc m M hM
  obtain ⟨Cg, hCg, Hg⟩ := hg (ι := Fin m)
  obtain ⟨_, _, H0⟩ := h0 (ι := Fin m)
  obtain ⟨_, _, Hpot⟩ := hpot (ι := Fin m)
  obtain ⟨Cp, hCp, Hp⟩ := pair d s (ι := Fin m)
  obtain ⟨C0, hC0, Hp0⟩ := pair d 0 (ι := Fin m)
  let S := Cs * D * Cg
  let R := Cr * D
  let K := D * (C0 * 2 * S)
  let L := D * (Cp * 2 * Cg * R)
  let J := Cc * S * R
  have hS : 0 < S := by dsimp [S]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J + L + K, by positivity, ?_⟩
  intro A g B hA hEll hCoeff hgjet n n' v v' hn hn' hv hv'
  let i0 : Fin d := ⟨0, hdpos⟩
  have hB : 0 ≤ B := (norm_nonneg (g i0 i0 0)).trans ((hgjet i0 i0).2 [] (by simp) 0)
  have hgS (i j) := (hgjet i j).1
  have hcoeff (r : ℕ) (h : r ≤ k) : CoefficientBound r M A :=
    fun a ha => hCoeff a (ha.trans h)
  have hsCoeff := hcoeff rs (by dsimp [k]; omega)
  have hrCoeff := hcoeff rr (by dsimp [k]; omega)
  have hcCoeff := hcoeff rc (by dsimp [k]; omega)
  obtain ⟨hEllAdj, hAAdj, hCoeffAdj⟩ := CellAdjointCoefficients.proof d m ell A
  have hgB i j := (Hg (g i j) (hgS i j)).1 B
    (fun w hw => (hgjet i j).2 w (by dsimp [k]; omega))
  have hg1 i j : phaseNorm (s + 1) (phaseSlice (g i j)) ≤ Cg * B :=
    ((Hg (g i j) (hgS i j)).2 _ (by omega)).trans (hgB i j)
  have hgInput : phaseInputNorm (s + 1 + (loss : ℤ)) (Sum.inr g) ≤ D * (Cg * B) :=
    sumBound _ _ hgB
  have hbudget : Cs * phaseInputNorm (s + 1 + (loss : ℤ)) (Sum.inr g) ≤ S * B := by
    calc
      _ ≤ Cs * (D * (Cg * B)) := mul_le_mul_of_nonneg_left hgInput hCs.le
      _ = _ := by dsimp [S]; ring
  have hvS := layerMono (Hs A hA hEll hsCoeff n (.inr g) v hn ⟨hgS, hv⟩).1 hbudget
  have hv'S := layerMono (Hs A hA hEll hsCoeff n' (.inr g) v' hn' ⟨hgS, hv'⟩).1 hbudget
  let u : Field d m := fun y => v (y, 0)
  let u' : Field d m := fun y => v' (y, 0)
  have hu : TorusSmooth u := TailAux.sliceSmooth hv.1.1 hv.1.2.1 le_rfl
  have hu' : TorusSmooth u' := TailAux.sliceSmooth hv'.1.1 hv'.1.2.1 le_rfl
  have huS : phaseNorm (s + 1) (phaseSlice u) ≤ S * B := by
    have h := hvS.1 0 le_rfl
    rwa [phaseAtZero] at h
  have hu1 : phaseNorm 1 (phaseSlice u) ≤ S * B :=
    ((Hpot u hu).2 _ (by dsimp [s]; omega)).trans huS
  have hf := (face A n v hA hv.1).2
  have hf' := (face A n' v' hA hv'.1).2
  have hpair0 (a : Point d) (φ : Point d → Vec (NeumannIndex d m)) (hφ : TorusSmooth φ) :
      |sumDir a (testBlock φ) u| ≤ K * B * ‖a‖ * normLp 2 (torus d) φ := by
    calc
      _ ≤ D * (C0 * (2 * ‖a‖) * (S * B) * normLp 2 (torus d) φ) := by
        apply sumDirBound
        intro i j
        have h := ((Hp0 u (testBlock φ i j) hu (testBlockSmooth hφ i j)).2 (tangent a i j))
        rw [show (0 : ℤ) + 1 = 1 from rfl, neg_zero,
          (parseval _ (testBlockSmooth hφ i j)).2.1] at h
        have he : |dirPair (testBlock φ i j) u (tangent a i j)| =
            |phasePair u (fun y => fderiv ℝ (testBlock φ i j) y (tangent a i j))| := by
          change |dirPair (testBlock φ i j) u (tangent a i j)| =
            |dirPair u (testBlock φ i j) (tangent a i j)|
          rw [tangentIBP parseval (testBlockSmooth hφ i j) hu a i j, abs_neg]
        rw [he]
        have ht := tangentNorm a i j
        have hb := testBlockNorm parseval hφ i j
        have hn0 : 0 ≤ normLp 2 (torus d) (testBlock φ i j) := lpNorm_nonneg
        have hN : 0 ≤ normLp 2 (torus d) φ := lpNorm_nonneg
        have hu0 := nNormNonneg 1 (phaseSlice u)
        exact h.trans (by gcongr)
      _ = _ := by dsimp [K]; ring
  have hKle : K ≤ J + L + K := by linarith
  refine ⟨⟨hf.1.sub hf'.1, fun y z => by simp only [Pi.sub_apply, hf.2 y z, hf'.2 y z]⟩, ?_, ?_⟩
  · refine dualSelf parseval _ hf _ (by positivity) ?_
    intro φ hφ
    rw [tracePair parseval n v φ hu hφ]
    change |sumDir n (testBlock φ) u| ≤ _
    have h := hpair0 n φ hφ
    rw [hn.1, mul_one] at h
    have hN : 0 ≤ normLp 2 (torus d) φ := lpNorm_nonneg
    exact h.trans (by gcongr)
  · intro φ hφ
    let f := testBlock φ
    have hfS : ∀ i j, TorusSmooth (f i j) := testBlockSmooth hφ
    have hfR i j : phaseNorm (-s + (loss : ℤ)) (phaseSlice (f i j)) ≤ normLp 2 (torus d) φ := by
      calc
        _ ≤ phaseNorm 0 (phaseSlice (f i j)) := (H0 _ (hfS i j)).2 _ (by dsimp [s]; omega)
        _ = normLp 2 (torus d) (f i j) := (parseval _ (hfS i j)).2.1
        _ ≤ _ := testBlockNorm parseval hφ i j
    have hφInput : phaseInputNorm (-s + (loss : ℤ)) (Sum.inr f) ≤ D * normLp 2 (torus d) φ :=
      sumBound _ _ hfR
    obtain ⟨w, hw⟩ := (solve d m ell hd hm hell (adjoint A) n'
      (hAAdj hA) (hEllAdj hEll) hn').2 f hfS
    have hwN : NeumannLift (adjoint A) n' (liftTangentDatum n' f) w := hw.2
    have hwR := layerMono (Hr (adjoint A) (hAAdj hA) (hEllAdj hEll)
      (hCoeffAdj rr M hrCoeff) n' (.inr f) w hn' hw).1
      (show Cr * phaseInputNorm (-s + (loss : ℤ)) (.inr f) ≤ R * normLp 2 (torus d) φ from
        (mul_le_mul_of_nonneg_left hφInput hCr.le).trans_eq (by dsimp [R]; ring))
    let W : Field d m := fun y => w (y, 0)
    have hW : TorusSmooth W := TailAux.sliceSmooth hwN.1.1 hwN.1.2.1 le_rfl
    have hWR : phaseNorm (-s) (phaseSlice W) ≤ R * normLp 2 (torus d) φ := by
      have h := hwR.1 0 le_rfl
      rwa [phaseAtZero] at h
    have H := Hc A hA hcCoeff n n' v w _ _ hn hn' hv.1 hv.2.1 hwN.1 hwN.2.1 hvS hwR
    have H' := Hc A hA hcCoeff n' n' v' w _ _ hn' hn' hv'.1 hv'.2.1 hwN.1 hwN.2.1 hv'S hwR
    have hvFlux : traceFlux A n v = liftTangentDatum n g := funext hv.2.2.2.2.2.2
    have hv'Flux : traceFlux A n' v' = liftTangentDatum n' g := funext hv'.2.2.2.2.2.2
    have hwFlux : traceFlux (adjoint A) n' w = liftTangentDatum n' f :=
      funext hwN.2.2.2.2.2.2
    have heq (a : Field d m) (ha : TorusSmooth a) :
        phasePair a (liftTangentDatum n' f) = -sumDir n' f a := by
      rw [pairComm, datumPair parseval n' hfS ha]
      rfl
    change |phasePair (traceFlux A n v) W - phasePair u (traceFlux (adjoint A) n' w)| ≤ _ at H
    change |phasePair (traceFlux A n' v') W - phasePair u' (traceFlux (adjoint A) n' w)| ≤ _ at H'
    rw [hvFlux, hwFlux, datumPair parseval n hgS hW, heq u hu] at H
    rw [hv'Flux, hwFlux, datumPair parseval n' hgS hW, heq u' hu',
      sub_self, norm_zero, mul_zero] at H'
    change |-sumDir n g W - -sumDir n' f u| ≤ _ at H
    change |-sumDir n' g W - -sumDir n' f u'| ≤ 0 at H'
    have hrec := abs_nonpos_iff.mp H'
    have hmismatch : |sumDir (n - n') g W| ≤ L * B * ‖n - n'‖ * normLp 2 (torus d) φ := by
      calc
        _ ≤ D * (Cp * (2 * ‖n - n'‖) * (Cg * B) * (R * normLp 2 (torus d) φ)) := by
          apply sumDirBound
          intro i j
          have h := (Hp (g i j) W (hgS i j) hW).2 (tangent (n - n') i j)
          have ht := tangentNorm (n - n') i j
          have hw0 := nNormNonneg (-s) (phaseSlice W)
          have hg0 := nNormNonneg (s + 1) (phaseSlice (g i j))
          have hg' := hg1 i j
          exact h.trans (by gcongr)
        _ = _ := by dsimp [L]; ring
    rw [pairSub parseval hf hf' hφ, tracePair parseval n v φ hu hφ,
      tracePair parseval n' v' φ hu' hφ]
    change |sumDir n f u - sumDir n' f u'| ≤ _
    have hid : sumDir n f u - sumDir n' f u' =
        (-sumDir n g W - -sumDir n' f u) + sumDir (n - n') g W + sumDir (n - n') f u := by
      rw [← sumDirDiff parseval n n' hgS hW, ← sumDirDiff parseval n n' hfS hu]
      linarith only [hrec]
    rw [hid]
    calc
      _ ≤ |-sumDir n g W - -sumDir n' f u| + |sumDir (n - n') g W| +
          |sumDir (n - n') f u| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ Cc * (S * B) * (R * normLp 2 (torus d) φ) * ‖n - n'‖ +
          L * B * ‖n - n'‖ * normLp 2 (torus d) φ +
          K * B * ‖n - n'‖ * normLp 2 (torus d) φ :=
        add_le_add (add_le_add H hmismatch) (hpair0 (n - n') φ hφ)
      _ = _ := by dsimp [J]; ring

end BoundaryLayers
