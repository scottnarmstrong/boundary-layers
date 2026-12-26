/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchErrors
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchReturn
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.Main

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

private theorem patch_scale_le_weight {ε a : ℝ} (hε : 0 < ε) (hea : ε ≤ a) (ha : a ≤ 1) :
    a ≤ ratePatchWeight ε a := by
  unfold ratePatchWeight
  refine le_min ha ((le_div_iff₀ hε).2 ?_)
  calc
    a * ε ≤ a * a := mul_le_mul_of_nonneg_left hea (hε.le.trans hea)
    _ = a ^ 2 := (pow_two a).symm

private theorem frozen_amplitude_error {d : ℕ} {p x y : Point d}
    {K : Point d → Point d → ℝ} {ε a B R D : ℝ}
    (hε : 0 < ε) (hea : ε ≤ a) (ha : a ≤ 1) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hslow : ∀ θ, |K x θ| ≤ B ∧ |K x θ - K p θ| ≤ B * dist x p)
    (hbase : ∀ θ, |K p θ| ≤ B)
    (hfast : ∀ θ θ', |K p θ - K p θ'| ≤ B * dist θ θ')
    (hx : dist x p ≤ R * a + D * a ^ 2)
    (hphase : dist (ε⁻¹ • x) (ε⁻¹ • y) ≤ D * (a ^ 2 / ε)) :
    |K x (ε⁻¹ • x) - K p (ε⁻¹ • y)| ≤
      (2 + R + 2 * D) * B * ratePatchWeight ε a := by
  by_cases hc : 1 ≤ a ^ 2 / ε
  · rw [ratePatchWeight, min_eq_left hc, mul_one]
    calc
      _ ≤ |K x (ε⁻¹ • x)| + |K p (ε⁻¹ • y)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hslow _).1 (hbase _)
      _ ≤ _ := by
        have hcoef : 2 ≤ 2 + R + 2 * D := by linarith
        simpa only [add_mul, one_mul, two_mul] using mul_le_mul_of_nonneg_right hcoef hB
  · have hweight : ratePatchWeight ε a = a ^ 2 / ε :=
      min_eq_right (le_of_not_ge hc)
    have haw := patch_scale_le_weight hε hea ha
    have ha2 : a ^ 2 ≤ a := by
      calc
        a ^ 2 = a * a := pow_two a
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha (hε.le.trans hea)
        _ = a := mul_one a
    have hslow' : dist x p ≤ (R + D) * ratePatchWeight ε a := by
      calc
        _ ≤ R * a + D * a ^ 2 := hx
        _ ≤ R * ratePatchWeight ε a + D * ratePatchWeight ε a :=
          add_le_add (mul_le_mul_of_nonneg_left haw hR)
            (mul_le_mul_of_nonneg_left (ha2.trans haw) hD)
        _ = _ := (add_mul ..).symm
    rw [← hweight] at hphase
    calc
      _ ≤ |K x (ε⁻¹ • x) - K p (ε⁻¹ • x)| + |K p (ε⁻¹ • x) - K p (ε⁻¹ • y)| :=
        abs_sub_le _ _ _
      _ ≤ B * dist x p + B * dist (ε⁻¹ • x) (ε⁻¹ • y) :=
        add_le_add (hslow _).2 (hfast _ _)
      _ ≤ B * ((R + D) * ratePatchWeight ε a) + B * (D * ratePatchWeight ε a) :=
        add_le_add (mul_le_mul_of_nonneg_left hslow' hB)
          (mul_le_mul_of_nonneg_left hphase hB)
      _ ≤ _ := by
        have hnonneg : 0 ≤ B * ratePatchWeight ε a :=
          mul_nonneg hB ((hε.le.trans hea).trans haw)
        nlinarith

/-- Freeze the slow variable and move the fast phase to the tangent plane.
AKMP L1487–1516 and SZ16 L3261–3315. -/
public theorem RatePatchFreeze.proof : RatePatchFreeze.Stmt := by
  intro d Ω R L hd hR hL
  let S : ℝ := volume.real (Metric.ball (0 : Point (d - 1)) 1) * R ^ (d - 1)
  let D : ℝ := L * R ^ 2 / 2
  let J : ℝ := L ^ 2 * R ^ 2 / 2
  let F : ℝ := 2 + R + 2 * D
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + S * (F + J), by positivity, ?_⟩
  intro p ρ ε a B M E h w K hp hε hea hrρ ha1 hB hM hg hhess hw hws hwM hA hK hslow hfast
  let G := dioGraphPoint p (Ω.normal p) E h
  let q := ratePatchWeight ε a
  have hεpos := hε.1
  have ha := hεpos.trans_le hea
  have hr := mul_pos hRpos ha
  have haq : a ≤ q := patch_scale_le_weight hεpos hea ha1
  have hq : 0 ≤ q := ha.le.trans haq
  have ha2q : a ^ 2 ≤ q := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ha.le ha1).trans haq
  obtain ⟨_, hfront, hgeom⟩ :=
    DioGraphGeometry.proof Ω p ρ L E h hp (hr.trans_le hrρ) hL hg hhess
  have hmass := RatePatchGeometry.pulled_weight_bound Ω hRpos ha hrρ hg hfront hws hwM
  have hclose (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 (R * a)) :
      |K (G z) (ε⁻¹ • G z)| ≤ B ∧
      |K (G z) (ε⁻¹ • G z) - K p (ε⁻¹ • (p + E z))| ≤ F * B * q := by
    have hzρ := Metric.ball_subset_ball hrρ hz
    have hGz : G z ∈ boundary Ω := hfront (mem_image_of_mem G hzρ)
    refine ⟨(hslow _ hGz _).1, ?_⟩
    have hzlt : ‖z‖ < R * a := by simpa using hz
    have hzle := hzlt.le
    have hquad : L * ‖z‖ ^ 2 / 2 ≤ D * a ^ 2 := by
      calc
        _ ≤ L * (R * a) ^ 2 / 2 := by gcongr
        _ = _ := by dsimp [D]; ring
    have hheight : dist (G z) (p + E z) ≤ D * a ^ 2 := by
      rw [dist_eq_norm]
      have hunit := (hgeom z hzρ 1 one_pos).1
      simp only [inv_one, one_smul, mul_one] at hunit
      exact hunit.trans hquad
    have hpz : dist (p + E z) p ≤ R * a := by
      simpa [dist_eq_norm] using hzle
    have hdist : dist (G z) p ≤ R * a + D * a ^ 2 := by
      exact (dist_triangle (G z) (p + E z) p).trans (by linarith)
    have hphase : dist (ε⁻¹ • G z) (ε⁻¹ • (p + E z)) ≤ D * (a ^ 2 / ε) := by
      rw [dist_eq_norm]
      calc
        _ ≤ L * ‖z‖ ^ 2 / (2 * ε) := (hgeom z hzρ ε hεpos).1
        _ = (L * ‖z‖ ^ 2 / 2) / ε := by ring
        _ ≤ (D * a ^ 2) / ε := div_le_div_of_nonneg_right hquad hεpos.le
        _ = _ := by ring
    exact frozen_amplitude_error hεpos hea ha1 hB hRpos.le hD (hslow _ hGz)
      (fun θ => (hslow _ hp θ).1) hfast hdist hphase
  have hplane : Continuous (fun z => K p (ε⁻¹ • (p + E z))) := by
    have hflat : Continuous (fun z : Point (d - 1) => ε⁻¹ • (p + E z)) := by fun_prop
    exact hK.comp hflat
  obtain ⟨hiS, hiP, herr⟩ := DioGraphIntegralError.proof hd Ω p ρ (R * a) L B (F * B * q)
    E h w (fun x => K x (ε⁻¹ • x)) (fun z => K p (ε⁻¹ • (p + E z))) hp hr hrρ hL hB
    (by positivity) hg hhess hw hws hA hplane hclose
  refine ⟨hiS, hiP, ?_⟩
  have hcoef : F * B * q + B * L ^ 2 * (R * a) ^ 2 / 2 ≤ (F + J) * B * q := by
    calc
      _ = F * B * q + J * B * a ^ 2 := by dsimp [J]; ring
      _ ≤ F * B * q + J * B * q := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ha2q (mul_nonneg hJ hB))
      _ = _ := by ring
  calc
    _ ≤ (F * B * q + B * L ^ 2 * (R * a) ^ 2 / 2) * (∫ z, |w (G z)|) := herr
    _ ≤ ((F + J) * B * q) * (S * a ^ (d - 1) * M) :=
      mul_le_mul hcoef hmass (integral_nonneg fun _ => abs_nonneg _) (by positivity)
    _ = (S * (F + J)) * a ^ (d - 1) * M * B * q := by ring
    _ ≤ (1 + S * (F + J)) * a ^ (d - 1) * M * B * q := by gcongr; linarith

end BoundaryLayers
