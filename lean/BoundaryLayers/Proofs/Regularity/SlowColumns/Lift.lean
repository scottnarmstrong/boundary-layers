/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Complement
public import BoundaryLayers.Proofs.Regularity.SlowColumns.ScaledLayer

/-! The quadratic equation for the normalized invariant lift in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

local notation "adj" => ContinuousLinearMap.adjoint

variable {σ V F U W G : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)
  (o : LayerOps U W G) (τ : V →L[ℂ] G)

def slopeForcing : V × V →L[ℂ] W :=
  (inverse o.block).comp ((adj o.normal).comp (o.coeff.comp (τ.comp (fst ℂ V V))))

def fluxForcing : V × V →L[ℂ] G :=
  o.coeff.comp (τ.comp (fst ℂ V V) - o.normal.comp (slopeForcing o τ))

def generatorForcing : V × V →L[ℂ] U × U :=
  ((adj o.embed).comp (slopeForcing o τ)).prod (-((adj o.tangent).comp (fluxForcing o τ)))

def normalizedCorrection (Y : V × V →L[ℂ] Complement V F j) : V × V →L[ℂ] U × U :=
  (0 : V × V →L[ℂ] U).prod ((slow j).comp (snd ℂ V V)) +
    (writeComplement slow fast j).comp Y

def normalizedSlope (L : V × V →L[ℂ] U × U) : V × V →L[ℂ] W :=
  o.slope.comp L + slopeForcing o τ

def normalizedFlux (L : V × V →L[ℂ] U × U) : V × V →L[ℂ] G :=
  o.flux.comp L + fluxForcing o τ

def reducedGenerator (s : V →L[ℂ] U) (L : V × V →L[ℂ] U × U) : V × V →L[ℂ] V × V :=
  ((adj s).comp ((adj o.embed).comp (normalizedSlope o τ L))).prod
    (-((adj τ).comp (normalizedFlux o τ L)))

def liftEquation (μ : ℂ) (ρ : ℂ) (Y : V × V →L[ℂ] Complement V F j) :
    V × V →L[ℂ] Complement V F j :=
  let L := normalizedCorrection slow fast j Y
  (readComplement slow fast j).comp
    ((o.generator - μ • ContinuousLinearMap.id ℂ (U × U)).comp L + generatorForcing o τ) -
    ρ • Y.comp (reducedGenerator o τ (slow j) L)

omit [CompleteSpace V] [CompleteSpace U] in
theorem normalizedFlux_apply (L : V × V →L[ℂ] U × U) (z : V × V) :
    normalizedFlux o τ L z = scaledFlux o τ z.1 (L z) := by
  change o.coeff (o.tangent (L z).1 - o.normal (o.slope (L z))) +
    o.coeff (τ z.1 - o.normal (slopeForcing o τ z)) =
      o.coeff (τ z.1 + o.tangent (L z).1 - o.normal (scaledSlope o τ z.1 (L z)))
  rw [← map_add, scaledSlope]
  apply congrArg o.coeff
  rw [map_add]
  change _ + (τ z.1 - o.normal (slopeForcing o τ z)) =
    τ z.1 + o.tangent (L z).1 - (o.normal (o.slope (L z)) + o.normal (slopeForcing o τ z))
  abel

theorem normalizedCorrection_chosen (h : PoleSplit slow fast)
    (Y : V × V →L[ℂ] Complement V F j) (z : V × V) :
    adj (slow j) (normalizedCorrection slow fast j Y z).1 = 0 ∧
      adj (slow j) (normalizedCorrection slow fast j Y z).2 = z.2 := by
  change adj (slow j) (0 + (slowWrite slow j (Y z).1 + fast (Y z).2.1.1)) = 0 ∧
    adj (slow j) (slow j z.2 + (slowWrite slow j (Y z).2.2 + fast (Y z).2.1.2)) = z.2
  simp [chosenRead_slowWrite h, adjoint_slow_fast h, adjoint_isometry _ (h.slow_norm j)]

theorem normalizedCorrection_read (h : PoleSplit slow fast)
    (Y : V × V →L[ℂ] Complement V F j) (z : V × V) :
    readComplement slow fast j (normalizedCorrection slow fast j Y z) = Y z := by
  change readComplement slow fast j ((0, slow j z.2) + writeComplement slow fast j (Y z)) = Y z
  rw [map_add, read_write slow fast j h]
  suffices readComplement slow fast j (0, slow j z.2) = 0 by rw [this, zero_add]
  change (slowRead slow j 0, (adj fast 0, adj fast (slow j z.2)), slowRead slow j (slow j z.2)) = _
  have hs : slowRead slow j (slow j z.2) = 0 := by
    funext k
    exact adjoint_slow_other h k.property _
  rw [hs, adjoint_fast_slow h]
  simp only [map_zero]
  rfl

theorem liftEquation_intertwines {K : ℝ} (h : o.IsLayer K) (split : PoleSplit slow fast)
    (a ρ : ℝ) (Y : V × V →L[ℂ] Complement V F j)
    (hp : ∀ v, o.phase (slow j v) = (Complex.I * (a : ℂ)) • slow j v)
    (ht : ∀ v, o.tangent (slow j v) = (ρ : ℂ) • τ v)
    (he : liftEquation slow fast j o τ (Complex.I * (a : ℂ)) (ρ : ℂ) Y = 0)
    (z : V × V) :
    let L := normalizedCorrection slow fast j Y
    let D := reducedGenerator o τ (slow j) L
    let Z (v : V × V) := scaledState (slow j) (ρ : ℂ) v.1 (L v)
    o.generator (Z z) = Z ((Complex.I * (a : ℂ)) • z + (ρ : ℂ) • D z) := by
  let L := normalizedCorrection slow fast j Y
  let D := reducedGenerator o τ (slow j) L
  let μ : ℂ := Complex.I * (a : ℂ)
  let R := readComplement slow fast j
  let A : U × U :=
    (o.phase (L z).1 + adj o.embed (normalizedSlope o τ L z),
      o.phase (L z).2 - adj o.tangent (normalizedFlux o τ L z))
  let B : U × U := μ • L z + (slow j (D z).1, 0) + (ρ : ℂ) • L (D z)
  have hA : A = o.generator (L z) + generatorForcing o τ z := by
    apply Prod.ext
    · simp only [A, normalizedSlope, add_apply, comp_apply, map_add, LayerOps.generator,
        generatorForcing, prod_apply, Prod.fst_add]
      change o.phase (L z).1 + (adj o.embed (o.slope (L z)) + adj o.embed (slopeForcing o τ z)) =
        o.phase (L z).1 + adj o.embed (o.slope (L z)) + adj o.embed (slopeForcing o τ z)
      abel
    · simp only [A, normalizedFlux, add_apply, comp_apply, map_add, LayerOps.generator,
        generatorForcing, prod_apply, Prod.snd_add, neg_apply, sub_apply]
      change o.phase (L z).2 - (adj o.tangent (o.flux (L z)) + adj o.tangent (fluxForcing o τ z)) =
        o.phase (L z).2 - adj o.tangent (o.flux (L z)) + -(adj o.tangent (fluxForcing o τ z))
      abel
  have hreadS (v : V) : R (slow j v, 0) = 0 := by
    change (slowRead slow j (slow j v), (adj fast (slow j v), adj fast 0), slowRead slow j 0) = _
    have hs : slowRead slow j (slow j v) = 0 := by
      funext k
      exact adjoint_slow_other split k.property _
    rw [hs, adjoint_fast_slow split]
    simp only [map_zero]
    rfl
  have hread : R A = R B := by
    have he' := congrArg (fun T : V × V →L[ℂ] Complement V F j => T z) he
    change R (o.generator (L z) - μ • L z + generatorForcing o τ z) -
      (ρ : ℂ) • Y (D z) = 0 at he'
    have hRL (v : V × V) : R (L v) = Y v := normalizedCorrection_read slow fast j split Y v
    rw [hA]
    simp only [B, map_add, map_sub, map_smul, hreadS, add_zero, hRL] at he' ⊢
    abel_nf at he' ⊢
    exact eq_of_sub_eq_zero (by abel_nf at he' ⊢; exact he')
  have hfst : adj (slow j) A.1 = adj (slow j) B.1 := by
    have hL0 := (normalizedCorrection_chosen slow fast j split Y z).1
    have hLD0 := (normalizedCorrection_chosen slow fast j split Y (D z)).1
    change adj (slow j) (o.phase (L z).1 + adj o.embed (normalizedSlope o τ L z)) =
      adj (slow j) (μ • (L z).1 + slow j (D z).1 + (ρ : ℂ) • (L (D z)).1)
    rw [map_add, adjoint_phase_slow o h _ a hp, map_add, map_add, map_smul, map_smul, hL0, hLD0,
      adjoint_isometry _ (split.slow_norm j)]
    simp
    rfl
  have hsnd : adj (slow j) A.2 = adj (slow j) B.2 := by
    have hL0 := (normalizedCorrection_chosen slow fast j split Y z).2
    have hLD0 := (normalizedCorrection_chosen slow fast j split Y (D z)).2
    change adj (slow j) (o.phase (L z).2 - adj o.tangent (normalizedFlux o τ L z)) =
      adj (slow j) (μ • (L z).2 + 0 + (ρ : ℂ) • (L (D z)).2)
    rw [map_sub, adjoint_phase_slow o h _ a hp, add_zero, map_add, map_smul, map_smul, hL0, hLD0,
      show adj (slow j) (adj o.tangent (normalizedFlux o τ L z)) =
        ((adj (slow j)).comp (adj o.tangent)) (normalizedFlux o τ L z) from rfl,
      adjoint_tangent_slow o (slow j) ρ τ ht]
    change _ - (ρ : ℂ) • adj τ (normalizedFlux o τ L z) =
      _ + (ρ : ℂ) • (-adj τ (normalizedFlux o τ L z))
    rw [smul_neg, sub_eq_add_neg]
  have hAB : A = B := by
    have hw := congrArg (writeComplement slow fast j) hread
    change writeComplement slow fast j (readComplement slow fast j A) =
      writeComplement slow fast j (readComplement slow fast j B) at hw
    rw [write_read slow fast j split, write_read slow fast j split, hfst, hsnd] at hw
    exact Prod.ext (sub_left_injective (congrArg Prod.fst hw))
      (sub_left_injective (congrArg Prod.snd hw))
  apply scaledState_intertwines o τ (slow j) (ρ : ℂ) L D μ z (ht z.1) (hp z.1)
  · exact congrArg Prod.fst hAB
  · have hc := congrArg Prod.snd hAB
    change o.phase (L z).2 - adj o.tangent (normalizedFlux o τ L z) =
      μ • (L z).2 + 0 + (ρ : ℂ) • (L (D z)).2 at hc
    simpa only [normalizedFlux_apply, add_zero] using hc

local notation "LJ" => (V × V →L[ℂ] Complement V F j)

local instance : SeminormedAddCommGroup LJ := ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ LJ := ContinuousLinearMap.toNormedSpace
local instance : SeminormedAddCommGroup (LJ →L[ℂ] LJ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ (LJ →L[ℂ] LJ) := ContinuousLinearMap.toNormedSpace

def reducedRows (s : V →L[ℂ] U) : U × U →L[ℂ] V × V :=
  ((adj s).comp ((adj o.embed).comp o.slope)).prod (-((adj τ).comp o.flux))

def liftConstant (μ : ℂ) : LJ :=
  liftEquation slow fast j o τ μ 0 0

def liftLinear (μ ρ : ℂ) : LJ →L[ℂ] LJ :=
  compL ℂ (V × V) (Complement V F j) (Complement V F j)
    ((readComplement slow fast j).comp
      ((o.generator - μ • ContinuousLinearMap.id ℂ (U × U)).comp (writeComplement slow fast j))) -
    ρ • (compL ℂ (V × V) (V × V) (Complement V F j)).flip
      (reducedGenerator o τ (slow j) (normalizedCorrection slow fast j 0))

def liftQuadratic (ρ : ℂ) :
    LJ →L[ℂ] LJ →L[ℂ] LJ :=
  -ρ • ((compL ℂ (V × V) (V × V) (Complement V F j)).flip.comp
    (compL ℂ (V × V) (Complement V F j) (V × V)
      ((reducedRows o τ (slow j)).comp (writeComplement slow fast j)))).flip

theorem reducedGenerator_add (s : V →L[ℂ] U) (L L' : V × V →L[ℂ] U × U) :
    reducedGenerator o τ s (L + L') =
      reducedGenerator o τ s L + (reducedRows o τ s).comp L' := by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · simp only [reducedGenerator, normalizedSlope, reducedRows, add_apply, prod_apply, comp_apply, map_add, Prod.fst_add]
    abel
  · simp only [reducedGenerator, normalizedFlux, reducedRows, add_apply, prod_apply, comp_apply, map_add, Prod.snd_add,
      neg_apply]
    abel

theorem liftEquation_expand (μ ρ : ℂ) (Y : LJ) :
    liftEquation slow fast j o τ μ ρ Y =
      liftConstant slow fast j o τ μ + liftLinear slow fast j o τ μ ρ Y +
        liftQuadratic slow fast j o τ ρ Y Y := by
  have hL : normalizedCorrection slow fast j Y =
      normalizedCorrection slow fast j 0 + (writeComplement slow fast j).comp Y := by
    simp [normalizedCorrection]
  let R := readComplement slow fast j
  let T := o.generator - μ • ContinuousLinearMap.id ℂ (U × U)
  let W := writeComplement slow fast j
  let L₀ := normalizedCorrection slow fast j 0
  let D₀ := reducedGenerator o τ (slow j) L₀
  let D₁ := reducedRows o τ (slow j)
  apply ContinuousLinearMap.ext
  intro z
  change R (T (normalizedCorrection slow fast j Y z) + generatorForcing o τ z) -
    ρ • Y (reducedGenerator o τ (slow j) (normalizedCorrection slow fast j Y) z) =
      (R (T (L₀ z) + generatorForcing o τ z) - (0 : ℂ) • (0 : Complement V F j)) +
        (R (T (W (Y z))) - ρ • Y (D₀ z)) + (-ρ) • Y (D₁ (W (Y z)))
  rw [hL, reducedGenerator_add]
  simp only [comp_apply, add_apply, map_add, zero_smul, sub_zero]
  module

theorem liftLinear_pole (h : PoleSplit slow fast) (μ : ℂ) (Y : LJ) :
    liftLinear slow fast j o τ μ 0 Y =
      (complementaryGenerator slow fast j o - μ • ContinuousLinearMap.id ℂ (Complement V F j)).comp Y := by
  apply ContinuousLinearMap.ext
  intro z
  have hw := read_write slow fast j h (Y z)
  simp only [liftLinear, zero_smul, sub_zero, compL_apply, comp_apply, complementaryGenerator,
    sub_apply, smul_apply, id_apply, map_sub, map_smul, hw]

def lift (s : V →L[ℂ] U) (ρ : ℂ) (L : V × V →L[ℂ] U × U) :
    V × V →L[ℂ] U × U :=
  ((s.comp (fst ℂ V V)).prod (0 : V × V →L[ℂ] U)) + ρ • L

def potentialCorrection (L : V × V →L[ℂ] U × U) (X : V →L[ℂ] V) :
    V →L[ℂ] U := (fst ℂ U U).comp (L.comp ((ContinuousLinearMap.id ℂ V).prod X))

def fastFluxCorrection (L : V × V →L[ℂ] U × U) (X : V →L[ℂ] V) :
    V →L[ℂ] F := (adj fast).comp ((snd ℂ U U).comp
      (L.comp ((ContinuousLinearMap.id ℂ V).prod X)))

def slowFluxCorrection (τs : σ → V →L[ℂ] G) (a : σ → ℝ)
    (L : V × V →L[ℂ] U × U) (D : V × V →L[ℂ] V × V) (X : V →L[ℂ] V) :
    V →L[ℂ] U :=
  let H := (snd ℂ U U).comp L
  let Q := normalizedFlux o (τs j) L
  let J := (ContinuousLinearMap.id ℂ V).prod X
  (slowWrite slow j).comp (pi fun k : { k // k ≠ j } =>
    (Complex.I * (a k.1 : ℂ) - Complex.I * (a j : ℂ))⁻¹ •
      ((((adj (slow k.1)).comp (H.comp D)) + (adj (τs k.1)).comp Q).comp J))

theorem lift_flux_split {K : ℝ} (h : o.IsLayer K) (split : PoleSplit slow fast)
    (a : σ → ℝ) (ρ : ℝ) (τs : σ → V →L[ℂ] G) (Y : LJ) (X : V →L[ℂ] V)
    (hp : ∀ k v, o.phase (slow k v) = (Complex.I * (a k : ℂ)) • slow k v)
    (ht : ∀ k v, o.tangent (slow k v) = (ρ : ℂ) • τs k v)
    (hsep : ∀ k ≠ j, a k ≠ a j)
    (he : liftEquation slow fast j o (τs j) (Complex.I * (a j : ℂ)) (ρ : ℂ) Y = 0)
    (v : V) :
    let L := normalizedCorrection slow fast j Y
    let D := reducedGenerator o (τs j) (slow j) L
    (lift (slow j) (ρ : ℂ) L (v, X v)).2 =
      (ρ : ℂ) • (slow j (X v) + fast (fastFluxCorrection fast L X v) +
        (ρ : ℂ) • slowFluxCorrection slow j o τs a L D X v) := by
  let L := normalizedCorrection slow fast j Y
  let D := reducedGenerator o (τs j) (slow j) L
  let Z := lift (slow j) (ρ : ℂ) L
  let z := (v, X v)
  let Q := normalizedFlux o (τs j) L
  let H := (snd ℂ U U).comp L
  have hZ (w : V × V) : (Z w).2 = (ρ : ℂ) • H w := by
    change (0 : U) + (ρ : ℂ) • (L w).2 = _
    rw [zero_add]
    rfl
  have hZ' (w : V × V) : Z w = scaledState (slow j) (ρ : ℂ) w.1 (L w) :=
    Prod.ext rfl (hZ w)
  have hF : o.flux (Z z) = (ρ : ℂ) • Q z := by
    rw [hZ', flux_scaledState o (τs j) (slow j) (ρ : ℂ) z.1 (L z) (ht j z.1),
      normalizedFlux_apply o (τs j) L z]
  have hI : o.generator (Z z) = Z ((Complex.I * (a j : ℂ)) • z + (ρ : ℂ) • D z) := by
    simp only [hZ']
    exact liftEquation_intertwines slow fast j o (τs j) h split (a j) ρ Y (hp j) (ht j) he z
  let rem (k : { k // k ≠ j }) : V :=
    (Complex.I * (a k.1 : ℂ) - Complex.I * (a j : ℂ))⁻¹ •
      (adj (slow k.1) (H (D z)) + adj (τs k.1) (Q z))
  have hs : slowRead slow j (Z z).2 = (ρ : ℂ) ^ 2 • rem := by
    funext k
    exact other_slow_flux o h (slow k.1) ρ (a k.1) (a j) (τs k.1) (hp k.1) (ht k.1)
      Z H Q D z hZ hF hI (hsep k.1 k.property)
  have hj : adj (slow j) (Z z).2 = (ρ : ℂ) • X v := by
    rw [hZ, map_smul]
    exact congrArg ((ρ : ℂ) • ·) (normalizedCorrection_chosen slow fast j split Y z).2
  have hf : adj fast (Z z).2 = (ρ : ℂ) • fastFluxCorrection fast L X v := by
    rw [hZ, map_smul]
    rfl
  have htotal := slowWrite_slowRead_add split j (Z z).2
  rw [hs, hj, hf, map_smul, map_smul, map_smul] at htotal
  change (Z z).2 = (ρ : ℂ) • (slow j (X v) + fast (fastFluxCorrection fast L X v) +
    (ρ : ℂ) • slowWrite slow j rem)
  have hh := (eq_sub_iff_add_eq.mp htotal).symm
  rw [hh]
  module

theorem lift_graph_intertwines {K : ℝ} (h : o.IsLayer K) (split : PoleSplit slow fast)
    (a ρ : ℝ) (Y : LJ) (X : V →L[ℂ] V)
    (hp : ∀ v, o.phase (slow j v) = (Complex.I * (a : ℂ)) • slow j v)
    (ht : ∀ v, o.tangent (slow j v) = (ρ : ℂ) • τ v)
    (he : liftEquation slow fast j o τ (Complex.I * (a : ℂ)) (ρ : ℂ) Y = 0)
    (hX : GraphInvariant (reducedGenerator o τ (slow j) (normalizedCorrection slow fast j Y)) X)
    (v : V) :
    let L := normalizedCorrection slow fast j Y
    let D := reducedGenerator o τ (slow j) L
    let Z := lift (slow j) (ρ : ℂ) L
    let g := (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ V + (ρ : ℂ) • graphGenerator D X
    o.generator (Z (v, X v)) = Z (g v, X (g v)) := by
  let L := normalizedCorrection slow fast j Y
  let D := reducedGenerator o τ (slow j) L
  let μ : ℂ := Complex.I * (a : ℂ)
  let Z := lift (slow j) (ρ : ℂ) L
  let g := μ • ContinuousLinearMap.id ℂ V + (ρ : ℂ) • graphGenerator D X
  have hZ (w : V × V) : Z w = scaledState (slow j) (ρ : ℂ) w.1 (L w) := by
    change (slow j w.1 + (ρ : ℂ) • (L w).1, 0 + (ρ : ℂ) • (L w).2) = _
    rw [zero_add]
    rfl
  have hI : o.generator (Z (v, X v)) = Z (μ • (v, X v) + (ρ : ℂ) • D (v, X v)) := by
    simp only [hZ]
    exact liftEquation_intertwines slow fast j o τ h split a ρ Y hp ht he (v, X v)
  change o.generator (Z (v, X v)) = Z (g v, X (g v))
  rw [hI]
  apply congrArg Z
  apply Prod.ext
  · rfl
  · change μ • X v + (ρ : ℂ) • (D (v, X v)).2 =
      X (μ • v + (ρ : ℂ) • (D (v, X v)).1)
    rw [hX, map_add, map_smul, map_smul]

end BoundaryLayers.SlowColumns
