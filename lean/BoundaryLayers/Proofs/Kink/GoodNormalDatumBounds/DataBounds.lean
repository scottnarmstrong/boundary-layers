/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.DataBounds
public import BoundaryLayers.Statements.Kink.LayerBounds
public import BoundaryLayers.Statements.Kink.Reduction

/-! Good-normal bounds for the two data.
The canonical data identities are AKMP L1598–1607 and SZ16 L2383–2407. -/

public section

namespace BoundaryLayers

theorem KinkDirichletDataBounds.of_inputs
    (hRed : KinkDirichletReduction.Stmt) (hLayer : KinkDirichletLayer.Stmt)
    (hRho : KinkRho.Stmt) (hBlock : KinkNormalBlock.Stmt) :
    KinkDirichletDataBounds.Stmt := by
  intro d i f h χ H hp hc
  dsimp only
  intro Ω g u hg hu x hx hd hn
  let n := Ω.normal x
  change 3 / 4 ≤ n i at hn
  change Kink.rho i n / 1000 ≤ u x 0 ∧ u x 0 ≤ Kink.rho i n / 25
  obtain ⟨_, V, hV, _, hData⟩ := hu.2 x hx
  have hSlice : (fun θ => g (x, θ)) = Kink.profile i Kink.sine := by
    funext θ
    exact hg (x, θ)
  rw [hSlice] at hData
  obtain ⟨hLift, _, hFormula⟩ := hRed i f h χ H hp hc n V hV
  have hValue := congrArg (fun v : Value 1 => v 0) hData
  rw [hFormula] at hValue
  obtain ⟨hSq, _, hPos⟩ := hRho i n hd.1
  have hρ := hPos hd
  obtain ⟨_, hLower, hUpper⟩ := hLayer i f h hp n hd.1 hρ (V i 0) hLift
  obtain ⟨_, _, hbLower, hbUpper⟩ := hBlock i f h χ H hp hc n hd.1
  let p := Kink.rho i n
  let b := h * (n i) ^ 2 + p ^ 2
  let B := average (fun θ => Kink.sine (θ i) *
    Kink.face (fun y : Point d => Kink.scalar (y i)) n (V i 0) θ)
  change u x 0 = n i / b * B at hValue
  change p / 400 ≤ B at hLower
  change B ≤ p / 50 at hUpper
  change 49 / 50 ≤ b at hbLower
  change b ≤ 51 / 50 at hbUpper
  change 0 < p at hρ
  have hb : 0 < b := by linarith
  have hni : n i ≤ 1 := by nlinarith [sq_nonneg p, hSq]
  have hni0 : 0 ≤ n i := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hFactorLower : 50 / 68 ≤ n i / b := by
    apply (le_div_iff₀ hb).2
    linarith
  have hFactorUpper : n i / b ≤ 50 / 49 := by
    apply (div_le_iff₀ hb).2
    linarith
  rw [hValue]
  constructor
  · calc
      p / 1000 ≤ (50 / 68) * (p / 400) := by linarith
      _ ≤ n i / b * B :=
        mul_le_mul hFactorLower hLower (by positivity) (by positivity)
  · calc
      n i / b * B ≤ (50 / 49) * (p / 50) :=
        mul_le_mul hFactorUpper hUpper hB0 (by positivity)
      _ ≤ p / 25 := by linarith

theorem KinkNeumannDataBounds.of_inputs
    (hRed : KinkNeumannReduction.Stmt) (hLayer : KinkNeumannLayer.Stmt)
    (hRho : KinkRho.Stmt) (hBlock : KinkNormalBlock.Stmt) :
    KinkNeumannDataBounds.Stmt := by
  intro d i j hij f h χ H hp hc
  dsimp only
  intro Ω g u hg hu x hx hd hn
  let n := Ω.normal x
  let p := Kink.rho i n
  change 3 / 4 ≤ n i at hn
  change 0 ≤ -u x (i, j, 0) ∧ -u x (i, j, 0) ≤ p / 25 ∧
    (p / 2 ≤ |n j| → p / 1000 ≤ -u x (i, j, 0))
  obtain ⟨_, V, hV, _, hData⟩ := hu.2.2 x hx hd
  obtain ⟨hLift, _, hFormula⟩ :=
    hRed i j hij f h χ H hp hc n V hV (fun θ => g (x, θ)) (fun θ a => hg (x, θ) a)
  have hValue := hData i j 0
  rw [hFormula] at hValue
  obtain ⟨hSq, hCoord, hPos⟩ := hRho i n hd.1
  have hρ : 0 < p := hPos hd
  obtain ⟨_, hLower, hUpper⟩ := hLayer i j n hd.1 hρ (V j 0) hLift
  obtain ⟨_, _, hbLower, hbUpper⟩ := hBlock i f h χ H hp hc n hd.1
  let b := h * (n i) ^ 2 + p ^ 2
  let B := 2 * Real.pi * n j *
    average (fun θ => Kink.cosine (θ i) * V j 0 (θ, 0) 0)
  change u x (i, j, 0) = h * n i / b * B at hValue
  change -(n j) ^ 2 / (98 * p) ≤ B at hLower
  change B ≤ -(n j) ^ 2 / (102 * p) at hUpper
  change 49 / 50 ≤ b at hbLower
  change b ≤ 51 / 50 at hbUpper
  have hhLower := hp.2.2.2.1
  have hhUpper := hp.2.2.2.2.1
  have hb : 0 < b := by linarith
  have hni : n i ≤ 1 := by nlinarith [sq_nonneg p, hSq]
  have hni0 : 0 ≤ n i := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hProdLower : (49 / 50) * (3 / 4) ≤ h * n i :=
    mul_le_mul hhLower hn (by norm_num) hh0
  have hProdUpper : h * n i ≤ (51 / 50) * 1 :=
    mul_le_mul hhUpper hni hni0 (by norm_num)
  have hFactorLower : 49 / 68 ≤ h * n i / b := by
    apply (le_div_iff₀ hb).2
    linarith
  have hFactorUpper : h * n i / b ≤ 51 / 49 := by
    apply (div_le_iff₀ hb).2
    linarith
  have hFactor0 : 0 ≤ h * n i / b := by positivity
  have hNegLower : (n j) ^ 2 / (102 * p) ≤ -B := by
    rw [neg_div] at hUpper
    linarith
  have hNegUpper : -B ≤ (n j) ^ 2 / (98 * p) := by
    rw [neg_div] at hLower
    linarith
  have hB0 : 0 ≤ -B := le_trans (by positivity) hNegLower
  have hSquareUpper : (n j) ^ 2 / (98 * p) ≤ p / 98 := by
    apply (div_le_iff₀ (by positivity : 0 < 98 * p)).2
    nlinarith [hCoord j hij]
  rw [hValue, ← mul_neg]
  refine ⟨mul_nonneg hFactor0 hB0, ?_, ?_⟩
  · calc
      h * n i / b * -B ≤ (51 / 49) * (p / 98) :=
        mul_le_mul hFactorUpper (hNegUpper.trans hSquareUpper) hB0 (by positivity)
      _ ≤ p / 25 := by linarith
  · intro hCone
    have hSquare : (p / 2) ^ 2 ≤ |n j| ^ 2 := by gcongr
    rw [sq_abs] at hSquare
    have hSquareLower : p / 408 ≤ (n j) ^ 2 / (102 * p) := by
      apply (le_div_iff₀ (by positivity : 0 < 102 * p)).2
      nlinarith
    calc
      p / 1000 ≤ (49 / 68) * (p / 408) := by linarith
      _ ≤ h * n i / b * -B :=
        mul_le_mul hFactorLower (hSquareLower.trans hNegLower) (by positivity) hFactor0

end BoundaryLayers
