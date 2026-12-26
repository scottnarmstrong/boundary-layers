/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Galerkin
public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Metrizable.Basic

/-! Smooth compactness for the periodic cell construction of SLN L839–865.
The Fourier normalization is the one used for the periodic expansion in AKMP L444–465. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace BoundaryLayers

private theorem weight_pos {d : ℕ} (z : Fin d → ℤ) : 0 < cellWeight z := by
  unfold cellWeight
  positivity

private theorem summable_weight_inv (d : ℕ) :
    Summable (fun z : Fin d → ℤ => (cellWeight z ^ (d + 2))⁻¹) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Submodule ℤ (Point d) := Submodule.span ℤ (Set.range b)
  let e (z : Fin d → ℤ) : L := ZSpan.floor b (lattice z)
  have hre (z : Fin d → ℤ) (i : Fin d) : b.repr (e z : Point d) i = (z i : ℝ) := by
    rw [ZSpan.repr_floor_apply]
    simp [b, lattice, vec]
  have he (z : Fin d → ℤ) : (e z : Point d) = lattice z := by
    apply b.ext_elem
    intro i
    rw [hre]
    simp [b, lattice, vec]
  have hinj : Function.Injective e := by
    intro z w h
    funext i
    exact Int.cast_injective (α := ℝ) (by rw [← hre z i, h, hre])
  have hr : (-(d + 2 : ℕ) : ℝ) < - (Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L]
    simp
  have hs := (ZLattice.summable_norm_rpow L _ hr).comp_injective hinj
  refine hs.of_norm_bounded_eventually ?_
  have hnz : ∀ᶠ z : Fin d → ℤ in cofinite, z ≠ 0 := by
    exact (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [hnz] with z hz
  have hl : 0 < ‖lattice z‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    apply hz
    funext i
    have hi := congrArg (fun x : Point d => x i) h
    simpa [lattice, vec] using hi
  change ‖(cellWeight z ^ (d + 2))⁻¹‖ ≤ ‖(e z : Point d)‖ ^ (-(d + 2 : ℕ) : ℝ)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (weight_pos z).le _)), he,
    Real.rpow_neg hl.le,
    Real.rpow_natCast]
  exact inv_anti₀ (pow_pos hl _) (pow_le_pow_left₀ hl.le (by simp [cellWeight]) _)

private theorem coefficient_subsequence {ι : Type*} [Countable ι]
    (c : ℕ → ι → ℂ) (R : ℝ) (hc : ∀ j i, ‖c j i‖ ≤ R) :
    ∃ (s : ℕ → ℕ) (a : ι → ℂ), StrictMono s ∧
      ∀ i, Tendsto (fun j => c (s j) i) atTop (𝓝 (a i)) := by
  let disk := Metric.closedBall (0 : ℂ) R
  let : CompactSpace disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (j : ℕ) (i : ι) : disk := ⟨c j i, by simpa [disk, Metric.mem_closedBall] using hc j i⟩
  obtain ⟨a, -, s, hmono, ha⟩ := isSeqCompact_univ (x := f) (fun _ => Set.mem_univ _)
  refine ⟨s, fun i => a i, hmono, fun i => ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ha) i)

private theorem weighted_convergence {d r : ℕ} {c : ℕ → (Fin d → ℤ) → ℂ}
    {a : (Fin d → ℤ) → ℂ} (ha : ∀ z, Tendsto (fun j => c j z) atTop (𝓝 (a z)))
    {M : ℝ}
    (hc : ∀ j z, cellWeight z ^ (r + (d + 2)) * ‖c j z‖ ≤ M) :
    Summable (fun z => cellWeight z ^ r * ‖a z‖) ∧
      (∀ j, Summable (fun z => cellWeight z ^ r * ‖c j z - a z‖)) ∧
      Tendsto (fun j => ∑' z, cellWeight z ^ r * ‖c j z - a z‖) atTop (𝓝 0) := by
  let bound (z : Fin d → ℤ) := M * (cellWeight z ^ (d + 2))⁻¹
  have hb : Summable bound := (summable_weight_inv d).mul_left M
  have hp (z : Fin d → ℤ) : 0 ≤ cellWeight z ^ r := pow_nonneg (weight_pos z).le _
  have hcb j z : cellWeight z ^ r * ‖c j z‖ ≤ bound z := by
    have h := hc j z
    rw [pow_add, mul_right_comm] at h
    simpa [bound, div_eq_mul_inv] using (le_div_iff₀ (pow_pos (weight_pos z) _)).mpr h
  have hab z : cellWeight z ^ r * ‖a z‖ ≤ bound z :=
    le_of_tendsto (tendsto_const_nhds.mul (ha z).norm) (Eventually.of_forall fun j => hcb j z)
  have hdiff j z : ‖cellWeight z ^ r * ‖c j z - a z‖‖ ≤ 2 * bound z := by
    rw [Real.norm_of_nonneg (mul_nonneg (hp z) (norm_nonneg _)), two_mul]
    calc
      _ ≤ cellWeight z ^ r * (‖c j z‖ + ‖a z‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hp z)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hcb j z) (hab z)
  refine ⟨hb.of_norm_bounded (fun z => ?_), fun j => (hb.mul_left 2).of_norm_bounded (hdiff j), ?_⟩
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hp z) (norm_nonneg _))] using hab z
  · simpa using
      (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) (hb.mul_left 2)
        (fun z => by simpa using
          (tendsto_const_nhds (x := cellWeight z ^ r)).mul ((ha z).sub (tendsto_const_nhds (x := a z))).norm)
        (Eventually.of_forall hdiff))

private theorem symbol_product_bound {d : ℕ} (z : Fin d → ℤ) (w : List (Fin d)) :
    ‖(w.map fun i => cellSymbol z (basis i)).prod‖ ≤
      (2 * Real.pi) ^ w.length * cellWeight z ^ w.length := by
  have hs (i : Fin d) : ‖cellSymbol z (basis i)‖ ≤ (2 * Real.pi) * cellWeight z := by
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    rw [cellSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hpi]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hpi
    simp [basis, PiLp.norm_single, cellWeight]
  rw [← mul_pow]
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hs i) ih (norm_nonneg _) (by positivity [weight_pos z])

private theorem uniform_of_fourier_series {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℂ}
    {a : (Fin d → ℤ) → ℂ} {f : ℕ → Point d → ℂ} {v : Point d → ℂ} (w : List (Fin d))
    (hchar : ∀ (z : Fin d → ℤ) (x : Point d), ‖cellCharacter z x‖ = 1)
    (hf : ∀ j x, HasSum (fun z => c j z * (w.map (fun i => cellSymbol z (basis i))).prod *
      cellCharacter z x) (f j x))
    (hv : ∀ x, HasSum (fun z => a z * (w.map (fun i => cellSymbol z (basis i))).prod *
      cellCharacter z x) (v x))
    (hs : ∀ j, Summable (fun z => cellWeight z ^ w.length * ‖c j z - a z‖))
    (ht : Tendsto (fun j => ∑' z, cellWeight z ^ w.length * ‖c j z - a z‖) atTop (𝓝 0)) :
    TendstoUniformly f v atTop := by
  let K := (2 * Real.pi) ^ w.length
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlim : Tendsto (fun j => K * ∑' z, cellWeight z ^ w.length * ‖c j z - a z‖) atTop (𝓝 0) :=
    by simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul ht
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj x
  rw [dist_eq_norm, norm_sub_rev]
  have hsum : HasSum (fun z => (c j z - a z) * (w.map (fun i => cellSymbol z (basis i))).prod *
      cellCharacter z x) (f j x - v x) := by
    simpa only [sub_mul] using (hf j x).sub (hv x)
  have hdom (z : Fin d → ℤ) :
      ‖(c j z - a z) * (w.map (fun i => cellSymbol z (basis i))).prod * cellCharacter z x‖ ≤
        K * (cellWeight z ^ w.length * ‖c j z - a z‖) := by
    rw [norm_mul, norm_mul, hchar, mul_one]
    simpa only [K, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (symbol_product_bound z w) (norm_nonneg (c j z - a z))
  have hmajor := (hs j).mul_left K
  have hnorm := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  calc
    ‖f j x - v x‖ ≤ ∑' z, ‖(c j z - a z) *
        (w.map (fun i => cellSymbol z (basis i))).prod * cellCharacter z x‖ :=
      hsum.tsum_eq ▸ norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' z, K * (cellWeight z ^ w.length * ‖c j z - a z‖) :=
      hnorm.tsum_le_tsum hdom hmajor
    _ < ε := by rwa [tsum_mul_left]

private theorem cellDerivs_clm (hdata : TorusSmoothData.Stmt.{0}) {d : ℕ}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Point d → E} (hu : TorusSmooth u) (w : List (Fin d)) :
    cellDerivs w (fun x => L (u x)) = fun x => L (cellDerivs w u x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih, derivCoord]
    funext x
    have hd := ((hdata d u hu).1 w).1.1.differentiable (by simp) x
    rw [show (fun y => L (cellDerivs w u y)) = L ∘ cellDerivs w u by rfl,
      derivCoord, fderiv_comp x L.differentiableAt hd, L.fderiv]
    rfl

private theorem coeff_zero {d : ℕ} (f : Point d → ℂ) : cellCoeff f 0 = average f := by
  simp [cellCoeff, cellCharacter, UnitAddTorus.mFourier_zero]

private theorem norm_le_sum_coords {m : ℕ} (v : Value m) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have he : (∑ i, v i • b i) = v := b.sum_repr v
  calc
    ‖v‖ = ‖∑ i, v i • b i‖ := by rw [he]
    _ ≤ ∑ i, ‖v i • b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ := by simp [b, EuclideanSpace.basisFun_apply, norm_smul, PiLp.norm_single]

/-- One subsequence controls every ordered coordinate derivative. -/
public theorem TorusSmoothCompact.of_inputs
    (hdecay : TorusFourierDecay.Stmt) (hinv : TorusFourierInversion.Stmt)
    (hsynth : TorusFourierSynthesis.Stmt) : TorusSmoothCompact.Stmt := by
  classical
  intro d m u hu hjets
  have hdata := TorusSmoothData.proof.{0}
  let lift (i : Fin m) : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  let f (j : ℕ) (i : Fin m) (x : Point d) : ℂ := lift i (u j x)
  let c (j : ℕ) (i : Fin m) (z : Fin d → ℤ) := cellCoeff (f j i) z
  have hf j i : TorusSmooth (f j i) :=
    ⟨(lift i).contDiff.comp (hu j).1.1, fun x z => congrArg (lift i) ((hu j).1.2 x z)⟩
  have hfjet j i k B (hB : CellJetBound k B (u j)) : CellJetBound k B (f j i) := by
    intro w hw x
    rw [show f j i = (fun y => lift i (u j y)) by rfl, cellDerivs_clm hdata _ (hu j).1]
    exact (Complex.norm_real _).le.trans ((PiLp.norm_apply_le _ i).trans (hB w hw x))
  have hzero j i : c j i 0 = 0 := by
    change cellCoeff (f j i) 0 = 0
    rw [coeff_zero]
    change (∫ x, lift i (u j x) ∂torus d) = 0
    rw [(lift i).integral_comp_comm (hu j).2.1]
    change lift i (average (u j)) = 0
    rw [(hu j).2.2, map_zero]
  have hcontrol (k : ℕ) : ∃ M : ℝ,
      (∀ j i, Summable (fun z => cellWeight z ^ k * ‖c j i z‖)) ∧
        ∀ j i z, cellWeight z ^ k * ‖c j i z‖ ≤ M := by
    obtain ⟨C, -, hC⟩ := hdecay d k
    obtain ⟨B, hB⟩ := hjets (k + d + 2)
    have h j i := hC (f j i) B (hf j i) (hfjet j i _ _ (hB j))
    refine ⟨C * B, fun j i => (h j i).1, fun j i z => ?_⟩
    exact ((h j i).1.le_tsum z (fun z' _ => mul_nonneg (pow_nonneg (weight_pos z').le _) (norm_nonneg _))).trans
      (h j i).2
  obtain ⟨R, -, hR⟩ := hcontrol 0
  obtain ⟨s, a, hs, ha⟩ := coefficient_subsequence
    (fun j (p : Fin m × (Fin d → ℤ)) => c j p.1 p.2) R
    (fun j p => by simpa only [pow_zero, one_mul] using hR j p.1 p.2)
  have hconv i z : Tendsto (fun j => c (s j) i z) atTop (𝓝 (a (i, z))) := ha (i, z)
  have ha0 i : a (i, 0) = 0 :=
    tendsto_nhds_unique (hconv i 0) (by simpa only [hzero] using tendsto_const_nhds)
  have hweighted (i : Fin m) (r : ℕ) :
      Summable (fun z => cellWeight z ^ r * ‖a (i, z)‖) ∧
        (∀ j, Summable (fun z => cellWeight z ^ r * ‖c (s j) i z - a (i, z)‖)) ∧
        Tendsto (fun j => ∑' z, cellWeight z ^ r * ‖c (s j) i z - a (i, z)‖) atTop (𝓝 0) := by
    obtain ⟨_, -, hM⟩ := hcontrol (r + (d + 2))
    exact weighted_convergence (hconv i) (fun j z => hM (s j) i z)
  let V (i : Fin m) (x : Point d) := ∑' z, a (i, z) * cellCharacter z x
  have hV i := hsynth d (fun z => a (i, z)) (fun r => (hweighted i r).1)
  let v (x : Point d) : Value m := vec (fun i => (V i x).re)
  have hv : TorusSmooth v := by
    refine ⟨(contDiff_piLp 2).mpr (fun i => ?_), fun x z => ?_⟩
    · exact Complex.reCLM.contDiff.comp (hV i).1.1
    · apply PiLp.ext
      intro i
      exact congrArg Complex.re ((hV i).1.2 x z)
  have hvint : Integrable v (torus d) := ((hdata d v hv).1 []).2
  have hvzero : average v = 0 := by
    apply PiLp.ext
    intro i
    change EuclideanSpace.proj i (average v) = 0
    change EuclideanSpace.proj i (∫ x, v x ∂torus d) = 0
    rw [← (EuclideanSpace.proj i).integral_comp_comm hvint]
    change (∫ x, Complex.reCLM (V i x) ∂torus d) = 0
    have hVi : Integrable (V i) (torus d) := ((hdata d (V i) (hV i).1).1 []).2
    rw [Complex.reCLM.integral_comp_comm hVi]
    change Complex.reCLM (average (V i)) = 0
    rw [← coeff_zero, (hV i).2.1, ha0, map_zero]
  refine ⟨s, v, hs, ⟨hv, hvint, hvzero⟩, fun w => ?_⟩
  have hseries j i (w' : List (Fin d)) x :
      HasSum (fun z => c j i z * (w'.map (fun k => cellSymbol z (basis k))).prod *
        cellCharacter z x) (cellDerivs w' (f j i) x) := by
    have hsum k : Summable (fun z => cellWeight z ^ k * ‖c j i z‖) :=
      (hcontrol k).choose_spec.1 j i
    have heq : (fun y => ∑' z, c j i z * cellCharacter z y) = f j i := by
      funext y
      exact (hinv d (f j i) (hf j i) y).tsum_eq
    simpa only [heq] using (hsynth d (c j i) hsum).2.2 w' x
  have huni (i : Fin m) : TendstoUniformly
      (fun j => cellDerivs w (f (s j) i)) (cellDerivs w (V i)) atTop :=
    uniform_of_fourier_series w (fun z => (TorusCharacterCalc.proof d z).2.1) (fun j => hseries (s j) i w)
      ((hV i).2.2 w) (hweighted i w.length).2.1 (hweighted i w.length).2.2
  have hvproj (i : Fin m) (x : Point d) : cellDerivs w v x i = (cellDerivs w (V i) x).re := by
    change EuclideanSpace.proj i (cellDerivs w v x) = Complex.reCLM (cellDerivs w (V i) x)
    rw [← congrFun (cellDerivs_clm hdata _ hv w) x,
      ← congrFun (cellDerivs_clm hdata _ (hV i).1 w) x]
    rfl
  have hupro j i x : cellDerivs w (u j) x i = (cellDerivs w (f j i) x).re := by
    change _ = Complex.reCLM (cellDerivs w (f j i) x)
    rw [show f j i = (fun y => lift i (u j y)) by rfl, cellDerivs_clm hdata _ (hu j).1]
    rfl
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hevent : ∀ᶠ j in atTop, ∀ i x,
      dist (cellDerivs w (V i) x) (cellDerivs w (f (s j) i) x) < δ :=
    (eventually_all).mpr fun i => Metric.tendstoUniformly_iff.mp (huni i) δ hδ
  filter_upwards [hevent] with j hj x
  rw [dist_eq_norm]
  calc
    _ ≤ ∑ i, ‖(cellDerivs w v x - cellDerivs w (u (s j)) x) i‖ := norm_le_sum_coords _
    _ ≤ ∑ _i : Fin m, δ := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hj i x
      rw [dist_eq_norm] at hi
      change ‖cellDerivs w v x i - cellDerivs w (u (s j)) x i‖ ≤ δ
      rw [hvproj, hupro, ← Complex.sub_re, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans hi.le
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

end BoundaryLayers
