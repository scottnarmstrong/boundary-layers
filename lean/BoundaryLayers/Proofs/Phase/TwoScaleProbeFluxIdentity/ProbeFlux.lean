/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! NOTE §4, SZ17 L491–509, L580–585, SZ16 L3510–3524. -/

open Set
open scoped BigOperators ContDiff
noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def slowMap (n : Point d) : (Point d × ℝ) →L[ℝ] Point d :=
  ContinuousLinearMap.fst ℝ _ _ - (ContinuousLinearMap.snd ℝ _ _).smulRight n

private theorem slowMap_direction (n : Point d) (i : Fin d) :
    slowMap n (project n (basis i), -n i) = basis i := by
  change project n (basis i) - (-n i) • n = basis i
  simp [project, basis, EuclideanSpace.inner_single_right, sub_eq_add_neg]

private theorem probeSymbol (n : Point d) (k : PhaseMode d) (i : Fin d) :
    cellSymbol k (project n (basis i)) =
      Complex.I * (project n (phaseFreq k) i : ℂ) := by
  have h : inner ℝ (lattice k) (project n (basis i)) =
      inner ℝ (basis i) (project n (lattice k)) := by
    simp only [project, inner_sub_right,
      real_inner_smul_right]
    rw [real_inner_comm (lattice k) (basis i), real_inner_comm (lattice k) n,
      real_inner_comm (basis i) n]
    ring
  rw [cellSymbol, h]
  simp [phaseFreq, project, basis, EuclideanSpace.inner_single_left,
    real_inner_smul_right, mul_sub]
  ring

private theorem fieldDeriv (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (z : Point d × ℝ)
    (hu : DifferentiableAt ℝ u z.2) (i : Fin d) (α : Fin m) :
    liftDeriv n i (phaseProbeField k u) z α = phaseProbeGradient n k u z (i, α) := by
  have hc := ((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).hasFDerivAt.comp
    z hasFDerivAt_fst
  have hv := hu.hasFDerivAt.comp z hasFDerivAt_snd
  have hd := hc.smul hv
  rw [liftDeriv, show fderiv ℝ (phaseProbeField k u) z = _ from hd.fderiv]
  change cellCharacter k z.1 * (fderiv ℝ u z.2 (-n i)) α +
      fderiv ℝ (cellCharacter k) z.1 (project n (basis i)) * u z.2 α =
    cellCharacter k z.1 * (Complex.I * ((project n (phaseFreq k) i : ℂ) * u z.2 α) -
      (n i : ℂ) * deriv u z.2 α)
  rw [(TorusCharacterCalc.proof d k).2.2, probeSymbol]
  rw [← fderiv_apply_one_eq_deriv]
  have he : (-n i : ℝ) = (-n i : ℝ) • (1 : ℝ) := by simp
  conv_lhs => rw [he, map_smul]
  simp [PiLp.smul_apply, Complex.real_smul]
  ring

private theorem vectorCoordDeriv {ι : Type} [Fintype ι]
    {v : Point d × ℝ → PhaseVec ι} {z : Point d × ℝ}
    (hv : DifferentiableAt ℝ v z) (a : Point d × ℝ) (j : ι) :
    fderiv ℝ (fun y => v y j) z a = fderiv ℝ v z a j := by
  let L := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
  change fderiv ℝ (L ∘ v) z a = L (fderiv ℝ v z a)
  rw [(L.hasFDerivAt.comp z hv.hasFDerivAt).fderiv]
  rfl

private theorem actDifferentiable (n : Point d) (χ : Corrector d m)
    (e : Point d × ℝ → PhaseGrad d m) (z : Point d × ℝ)
    (hχ : ∀ j β, DifferentiableAt ℝ (χ j β) (slowMap n z))
    (he : DifferentiableAt ℝ e z) :
    DifferentiableAt ℝ (fun x => phaseChiAct χ (x.1 - x.2 • n) (e x)) z := by
  apply (differentiableAt_piLp 2).2
  intro a
  change DifferentiableAt ℝ (fun x => ∑ j, ∑ β, (χ j β (slowMap n x) a : ℂ) * e x (j, β)) z
  exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun β _ =>
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp z
        ((hχ j β).hasFDerivAt.comp z (slowMap n).hasFDerivAt))).mul
      (((EuclideanSpace.proj (𝕜 := ℂ) (j, β)).restrictScalars ℝ).hasFDerivAt.comp z
        he.hasFDerivAt)).differentiableAt

private theorem actDeriv (n : Point d) (i : Fin d) (χ : Corrector d m)
    (e : Point d × ℝ → PhaseGrad d m) (z : Point d × ℝ)
    (hχ : ∀ j β, DifferentiableAt ℝ (χ j β) (slowMap n z))
    (he : DifferentiableAt ℝ e z) (α : Fin m) :
    liftDeriv n i (fun x => phaseChiAct χ (x.1 - x.2 • n) (e x)) z α =
      (∑ j, ∑ β, (derivCoord i (χ j β) (slowMap n z) α : ℂ) * e z (j, β)) +
        phaseChiAct χ (slowMap n z) (liftDeriv n i e z) α := by
  let f (j : Fin d) (β : Fin m) := fun x : Point d × ℝ =>
    (χ j β (slowMap n x) α : ℂ) * e x (j, β)
  have hcoef (j β) : HasFDerivAt (fun x : Point d × ℝ => (χ j β (slowMap n x) α : ℂ))
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) α)).comp
        ((fderiv ℝ (χ j β) (slowMap n z)).comp (slowMap n))) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z
      ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp z
        ((hχ j β).hasFDerivAt.comp z (slowMap n).hasFDerivAt)))
  have hec (j : Fin d) (β : Fin m) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (j, β)).restrictScalars ℝ).hasFDerivAt.comp z he.hasFDerivAt
  have hf (j β) : DifferentiableAt ℝ (f j β) z :=
    ((hcoef j β).mul (hec j β)).differentiableAt
  have hact := actDifferentiable n χ e z hχ he
  rw [liftDeriv, ← vectorCoordDeriv hact]
  change fderiv ℝ (fun x => ∑ j, ∑ β, f j β x) z _ = _
  rw [fderiv_fun_sum (fun j _ => DifferentiableAt.fun_sum fun β _ => hf j β)]
  simp only [sum_apply]
  simp_rw [fderiv_fun_sum (fun β _ => hf _ β), sum_apply]
  have ht (j β) : fderiv ℝ (f j β) z (project n (basis i), -n i) =
      (derivCoord i (χ j β) (slowMap n z) α : ℂ) * e z (j, β) +
        (χ j β (slowMap n z) α : ℂ) * liftDeriv n i e z (j, β) := by
    have hmul : HasFDerivAt (f j β) _ z := (hcoef j β).mul (hec j β)
    rw [hmul.fderiv]
    change (χ j β (slowMap n z) α : ℂ) * liftDeriv n i e z (j, β) +
      e z (j, β) * (fderiv ℝ (χ j β) (slowMap n z)
        (slowMap n (project n (basis i), -n i)) α : ℂ) = _
    rw [slowMap_direction]
    unfold derivCoord
    ring
  simp_rw [ht, Finset.sum_add_distrib]
  rfl

private theorem columnDefect (A : Coeff d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (hχ : IsCorrector A χ)
    (hΦ : HasFluxPotential A (effective A χ) χ Φ)
    (y : Point d) (i j : Fin d) (α β : Fin m) :
    (A y i j α β : ℂ) + ∑ r, ∑ γ, (A y i r α γ : ℂ) *
        (derivCoord r (χ j β) y γ : ℂ) =
      (effective A χ i j α β : ℂ) + ∑ l, (derivCoord l (Φ l i j β) y α : ℂ) := by
  classical
  have h := congrArg (fun v : Value m => v α) (hΦ.2 i j β y)
  have ha : fderiv ℝ (affine j β) y =
      (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basis β) := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basis β)).fderiv
  have hs : DifferentiableAt ℝ (affine j β) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basis β)).differentiableAt
  have hc := (hχ j β).1.differentiable (by simp) y
  simp only [fluxDefect, flux, vec, PiLp.sub_apply, derivCoord, fderiv_fun_add hs hc,
    ha, add_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply,
    smul_eq_mul] at h
  have hsum (v : Fin d → Value m) : (∑ l, v l) α = ∑ l, v l α :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) α) v Finset.univ
  rw [hsum] at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  have hp (r : Fin d) : (EuclideanSpace.proj (𝕜 := ℝ) j) (basis r) = basis r j := rfl
  simp_rw [hp] at h
  simp only [basis, PiLp.single_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact_mod_cast (show A y i j α β + ∑ r, ∑ γ, A y i r α γ *
      derivCoord r (χ j β) y γ =
      effective A χ i j α β + ∑ l, derivCoord l (Φ l i j β) y α by
    unfold derivCoord basis
    linarith)

private theorem fluxAlgebra (A : Coeff d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (hχ : IsCorrector A χ)
    (hΦ : HasFluxPotential A (effective A χ) χ Φ)
    (n : Point d) (e : Point d × ℝ → PhaseGrad d m)
    (W : Point d × ℝ → PhaseVec (Fin m)) (z : Point d × ℝ)
    (hW : ∀ (r : Fin d) (γ : Fin m),
      liftDeriv n r W z γ = e z (r, γ) +
      (∑ j, ∑ β, (derivCoord r (χ j β) (slowMap n z) γ : ℂ) * e z (j, β)) +
      phaseChiAct χ (slowMap n z) (liftDeriv n r e z) γ)
    (hP : ∀ (l i : Fin d) (α : Fin m),
      liftDeriv n l (fun x => phasePhiAct Φ l i (x.1 - x.2 • n) (e x)) z α =
        (∑ j, ∑ β, (derivCoord l (Φ l i j β) (slowMap n z) α : ℂ) * e z (j, β)) +
          phasePhiAct Φ l i (slowMap n z) (liftDeriv n l e z) α) :
    phaseTensor (A (z.1 - z.2 • n))
      (WithLp.toLp 2 (fun a : Fin d × Fin m => liftDeriv n a.1 W z a.2)) =
      phaseTensor (effective A χ) (e z) +
        WithLp.toLp 2 (fun a : Fin d × Fin m =>
          ∑ l, liftDeriv n l (fun x => phasePhiAct Φ l a.1
            (x.1 - x.2 • n) (e x)) z a.2) +
        phaseProbeR A χ Φ n e z := by
  ext a
  rcases a with ⟨i, α⟩
  let y := slowMap n z
  change (∑ r, ∑ γ, (A y i r α γ : ℂ) * liftDeriv n r W z γ) =
    (∑ j, ∑ β, (effective A χ i j α β : ℂ) * e z (j, β)) +
      (∑ l, liftDeriv n l (fun x => phasePhiAct Φ l i (x.1 - x.2 • n) (e x)) z α) +
      ((∑ r, ∑ γ, (A y i r α γ : ℂ) * phaseChiAct χ y (liftDeriv n r e z) γ) -
        ∑ l, phasePhiAct Φ l i y (liftDeriv n l e z) α)
  simp_rw [hW, hP, mul_add, Finset.sum_add_distrib]
  have hswap : (∑ r, ∑ γ, (A y i r α γ : ℂ) *
      ∑ j, ∑ β, (derivCoord r (χ j β) y γ : ℂ) * e z (j, β)) =
      ∑ j, ∑ β, (∑ r, ∑ γ, (A y i r α γ : ℂ) *
        (derivCoord r (χ j β) y γ : ℂ)) * e z (j, β) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    let F (r : Fin d) (γ : Fin m) (j : Fin d) (β : Fin m) :=
      (A y i r α γ : ℂ) * ((derivCoord r (χ j β) y γ : ℂ) * e z (j, β))
    change (∑ r, ∑ γ, ∑ j, ∑ β, F r γ j β) = ∑ j, ∑ β, ∑ r, ∑ γ, F r γ j β
    calc
      _ = ∑ r, ∑ j, ∑ γ, ∑ β, F r γ j β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ r, ∑ γ, ∑ β, F r γ j β := Finset.sum_comm
      _ = ∑ j, ∑ r, ∑ β, ∑ γ, F r γ j β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hswapP : (∑ l, ∑ j, ∑ β, (derivCoord l (Φ l i j β) y α : ℂ) * e z (j, β)) =
      ∑ j, ∑ β, (∑ l, (derivCoord l (Φ l i j β) y α : ℂ)) * e z (j, β) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap, hswapP]
  have hcol := columnDefect A χ Φ hχ hΦ y i
  have hsum : (∑ j, ∑ β, (A y i j α β : ℂ) * e z (j, β)) +
      (∑ j, ∑ β, (∑ r, ∑ γ, (A y i r α γ : ℂ) *
        (derivCoord r (χ j β) y γ : ℂ)) * e z (j, β)) =
      (∑ j, ∑ β, (effective A χ i j α β : ℂ) * e z (j, β)) +
      (∑ j, ∑ β, (∑ l, (derivCoord l (Φ l i j β) y α : ℂ)) * e z (j, β)) := by
    simp_rw [← Finset.sum_add_distrib, ← add_mul, hcol]
  linear_combination hsum

private theorem gradientDifferentiable (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (z : Point d × ℝ)
    (hud : DifferentiableAt ℝ u z.2) (hdu : DifferentiableAt ℝ (deriv u) z.2) :
    DifferentiableAt ℝ (phaseProbeGradient n k u) z := by
  have hc := ((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).comp
    z differentiableAt_fst
  apply (differentiableAt_piLp 2).2
  rintro ⟨i, α⟩
  change DifferentiableAt ℝ (fun x : Point d × ℝ => cellCharacter k x.1 *
    (Complex.I * ((project n (phaseFreq k) i : ℂ) * u x.2 α) -
      (n i : ℂ) * deriv u x.2 α)) z
  have hv := ((EuclideanSpace.proj (𝕜 := ℂ) α).restrictScalars ℝ).differentiableAt.comp
    z (hud.comp z differentiableAt_snd)
  have hd := ((EuclideanSpace.proj (𝕜 := ℂ) α).restrictScalars ℝ).differentiableAt.comp
    z (hdu.comp z differentiableAt_snd)
  exact hc.mul ((hv.const_mul _ |>.const_mul _).sub (hd.const_mul _))

public theorem PhaseProbeFlux.proof : PhaseProbeFlux.Stmt := by
  classical
  intro d m A χ Φ _ hχ hΦ n k u hn hu e W z hz
  obtain ⟨U, hU, hsub, hs⟩ := hu
  have hu' := hs.contDiffAt (hU.mem_nhds (hsub hz))
  have hud := hu'.differentiableAt (by simp)
  have hdu : DifferentiableAt ℝ (deriv u) z.2 := by
    have hh : ContDiffAt ℝ ∞ (fderiv ℝ u) z.2 := hu'.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ (PhaseVec (Fin m)) 1).differentiableAt.comp
      z.2 (hh.differentiableAt (by simp)))
  have hc := ((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).comp
    z differentiableAt_fst
  have he := gradientDifferentiable n k u z hud hdu
  have hχs (j β) := (hχ j β).1.differentiable (by simp) (slowMap n z)
  have hΦs (l i j β) := (hΦ.1 l i j β).1.differentiable (by simp) (slowMap n z)
  have hw := hc.smul (hud.comp z differentiableAt_snd)
  have hW (r : Fin d) (γ : Fin m) :
    liftDeriv n r W z γ = e z (r, γ) +
      (∑ j, ∑ β, (derivCoord r (χ j β) (slowMap n z) γ : ℂ) * e z (j, β)) +
      phaseChiAct χ (slowMap n z) (liftDeriv n r e z) γ := by
    change liftDeriv n r (fun x => phaseProbeField k u x +
      phaseChiAct χ (x.1 - x.2 • n) (e x)) z γ = _
    unfold liftDeriv

    rw [fderiv_fun_add (show DifferentiableAt ℝ (phaseProbeField k u) z from hw)
      (actDifferentiable n χ e z hχs he), add_apply, PiLp.add_apply]
    rw [show (fderiv ℝ (phaseProbeField k u) z (project n (basis r), -n r)) γ = e z (r, γ) from
      fieldDeriv n k u z hud r γ]
    rw [show (fderiv ℝ (fun x => phaseChiAct χ (x.1 - x.2 • n) (e x)) z
      (project n (basis r), -n r)) γ = _ from actDeriv n r χ e z hχs he γ]
    exact (add_assoc _ _ _).symm
  have hP (l i : Fin d) (α : Fin m) :
      liftDeriv n l (fun x => phasePhiAct Φ l i (x.1 - x.2 • n) (e x)) z α =
        (∑ j, ∑ β, (derivCoord l (Φ l i j β) (slowMap n z) α : ℂ) * e z (j, β)) +
          phasePhiAct Φ l i (slowMap n z) (liftDeriv n l e z) α :=
    actDeriv n l (Φ l i) e z (hΦs l i) he α
  exact fluxAlgebra A χ Φ hχ hΦ n e W z hW hP

end BoundaryLayers
