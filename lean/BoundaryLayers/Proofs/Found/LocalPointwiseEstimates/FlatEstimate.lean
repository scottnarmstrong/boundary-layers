/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Sobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The radius-two to half-radius estimate in PROOF §1.3. For the higher-jet
and embedding steps compare SZ16 L985–1011 and SZ17 L1358–1365. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LocalPointwise

public theorem flatRegion_open (q : ℕ) (flat : Bool) : IsOpen (flatRegion q flat) := by
  cases flat
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last q))
  · exact isOpen_univ

/-- Two smooth representatives of a field have the same jets up to the
boundary of an open set. -/
public theorem iteratedFDeriv_eqOn_closure {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u v : Point d → F} {S U : Set (Point d)} {k : ℕ}
    (hS : IsOpen S) (hU : IsOpen U) (hu : ContDiffOn ℝ (k : ℕ∞ω) u U)
    (hv : ContDiffOn ℝ (k : ℕ∞ω) v U) (h : EqOn u v S) {x : Point d}
    (hx : x ∈ closure S ∩ U) :
    iteratedFDeriv ℝ k u x = iteratedFDeriv ℝ k v x := by
  have he : EqOn (iteratedFDeriv ℝ k u) (iteratedFDeriv ℝ k v) (S ∩ U) := by
    intro y hy
    exact ((h.eventuallyEq_of_mem (hS.mem_nhds hy.1)).iteratedFDeriv ℝ k).eq_of_nhds
  have hc (g : Point d → F) (hg : ContDiffOn ℝ (k : ℕ∞ω) g U) :
      ContinuousOn (iteratedFDeriv ℝ k g) U :=
    (hg.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen k hU hy).symm)
  exact he.of_subset_closure ((hc u hu).mono inter_subset_right)
    ((hc v hv).mono inter_subset_right) (inter_subset_inter subset_closure Subset.rfl) hU.closure_inter
    hx

/-- From the weak estimates and the embedding, bound the jets of the given
classical representative on the closed side of the half-radius cap. -/
public theorem normalizedEstimate {q m : ℕ} (hjet : FlatHigherJet.Stmt)
    (hext : FlatJetExtend.Stmt) (hemb : SupportedJetEmbed.Stmt)
    (flat : Bool) (j : ℕ) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G W : FluxField (q + 1) m)
      (Jf : List (Fin (q + 1)) → Field (q + 1) m)
      (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
      let H := flatRegion q flat
      let K := H ∩ Metric.ball 0 2
      let k := j + (q + 1)
      0 ≤ N → Elliptic ell A → SmoothCoeffNear (closure H ∩ Metric.ball 0 2) A →
      ScaledCoeffBound (k + 1) 1 K M A →
      HasWeakJet k K f Jf → (∀ i, HasWeakJet k K (fluxRow G i) (JG i)) →
      (∀ w : List (Fin (q + 1)), w.length ≤ k →
        normLp 2 (volume.restrict K) (Jf w) +
          ∑ i, normLp 2 (volume.restrict K) (JG i w) ≤ N) →
      PatchWeakEquation bc H 0 2 A f G u W → SmoothPatch H 0 2 u →
      ScaledDerivBound j 1 (closure H ∩ Metric.ball 0 (1 / 2))
        (C * (normLp 2 (volume.restrict K) u + N)) u := by
  let k := j + (q + 1)
  obtain ⟨Cj, hCj, hj⟩ := hjet (q := q) (m := m) flat k ell M hell hM
  obtain ⟨Cx, hCx, hx⟩ := hext (q := q) flat k
  obtain ⟨Ce, hCe, he⟩ := hemb (d := q + 1) j 2 (by norm_num)
  refine ⟨Ce * Cx * Cj, by positivity, ?_⟩
  dsimp only
  intro bc A f u G W Jf JG N hN hA hAs hAb hf hG hN' hw hu
  obtain ⟨J, hJ, hJb⟩ := hj bc A f u G W Jf JG N hN hA hAs hAb hf hG hN' hw
  let T := normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 2)) u + N
  have hT : 0 ≤ T := add_nonneg lpNorm_nonneg hN
  obtain ⟨V, JV, hJV, hVu, hVb⟩ := hx u J (Cj * T) (by positivity) hJ hJb
  obtain ⟨v, hv, hvV, hvb⟩ := he V JV (Cx * (Cj * T)) (by positivity) hJV hVb
  let S := flatRegion q flat ∩ Metric.ball 0 (1 / 2)
  have hS : IsOpen S := (flatRegion_open q flat).inter Metric.isOpen_ball
  obtain ⟨U, hU, hHU, huU⟩ := hu
  have hSU : S ⊆ U := fun y hy =>
    hHU ⟨subset_closure hy.1, Metric.ball_subset_ball (by norm_num) hy.2⟩
  have hav : v =ᵐ[volume.restrict S] u :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (s := S) hvV) hVu
  have hEq := Measure.eqOn_open_of_ae_eq hav hS hv.continuous.continuousOn
    (huU.continuousOn.mono hSU)
  intro i hij z hz
  have hzU := hHU ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
  have hzS := Metric.isOpen_ball.closure_inter hz
  rw [iteratedFDeriv_eqOn_closure hS hU (huU.of_le (by simp))
    ((hv.of_le (by exact_mod_cast hij)).contDiffOn) hEq.symm ⟨hzS, hzU⟩]
  simpa only [mul_assoc, T] using hvb i hij z (mem_univ z)

end BoundaryLayers.LocalPointwise
