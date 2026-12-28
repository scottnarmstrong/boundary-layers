/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! Complexification of the analytic inputs. -/

open Filter Set
open scoped Topology

namespace BoundaryLayers.TailAnalytic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Extend a real analytic germ with values in a complex Banach space to a complex disk. -/
public theorem complexify {f : ℝ → F} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    ∃ g : ℂ → F, AnalyticAt ℂ g (a : ℂ) ∧ ∀ᶠ x : ℝ in 𝓝 a, g (x : ℂ) = f x := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℂ ℂ F :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have hqnorm (n : ℕ) : ‖q n‖ = ‖p n‖ := by
    dsimp only [q]
    rw [ContinuousMultilinearMap.norm_mkPiRing,
      FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hr : r ≤ q.radius :=
    hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n => (hqnorm n).le)
  have hq₀ : 0 < q.radius := hp.r_pos.trans_le hr
  let g (z : ℂ) := q.sum (z - a)
  have ha₀ : AnalyticAt ℂ q.sum 0 := (q.hasFPowerSeriesOnBall hq₀).analyticAt
  have ha₁ : AnalyticAt ℂ (fun z : ℂ => z - (a : ℂ)) (a : ℂ) := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℂ g (a : ℂ) := by
    have hs : AnalyticAt ℂ q.sum ((a : ℂ) - a) := by simpa only [sub_self] using ha₀
    exact AnalyticAt.comp (f := fun z : ℂ => z - (a : ℂ)) (x := (a : ℂ)) hs ha₁
  refine ⟨g, ha, ?_⟩
  filter_upwards [Metric.eball_mem_nhds a hp.r_pos] with x hx
  have hxr : x - a ∈ Metric.eball (0 : ℝ) r := by
    have he : edist (x - a) (0 : ℝ) = edist x a := by
      rw [edist_dist, edist_dist, dist_eq_norm (x - a) 0, sub_zero, dist_eq_norm x a]
    rwa [Metric.mem_eball, he]
  have heq : q.sum ((x : ℂ) - a) = p.sum (x - a) := by
    apply tsum_congr
    intro n
    rw [p.apply_eq_prod_smul_coeff]
    simp only [q, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.coe_smul]
  change q.sum ((x : ℂ) - a) = f x
  rw [heq]
  simpa only [show a + (x - a) = x by ring] using (hp.sum hxr).symm
