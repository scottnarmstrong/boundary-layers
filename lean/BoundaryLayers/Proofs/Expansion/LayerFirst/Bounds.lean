/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerFirst.Limit
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Normed.Operator.Prod

/-! Scaled bounds for the remainder, its gradient, its flux and the tail of a family of solutions. Expansion paper,
Lemma 6.2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d m : ℕ}

public theorem contDiffOn_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E}
    {A : E → Tensor d m} {G : Fin d → E → Value m}
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun z => A z i j α β) O) (hG : ∀ j, ContDiffOn ℝ ∞ (G j) O) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun z => act (A z) (fun j => G j z) i) O := by
  refine contDiffOn_euclidean.2 fun α => ?_
  simp only [act, vec]
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hA i j α β).mul (contDiffOn_euclidean.1 (hG j) β)

/-- A bound of the coefficient on the cell holds everywhere. -/
private theorem coefficient_jetBound {A : Coeff d m} (hA : SmoothCoefficients A) {r : ℕ} {M : ℝ}
    (hc : CoefficientBound r M A) (i j : Fin d) (α β : Fin m) :
    JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => M) fun y => A y i j α β := by
  rw [JetBound.id_iff]
  intro n hn y _
  obtain ⟨y0, hy0, c, rfl⟩ := TorusCellRepresentative.proof d y
  have e : (fun x => A (x + lattice c) i j α β) = fun x => A x i j α β := by
    funext x
    rw [hA.1 x c]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => A x i j α β) n (lattice c) y0
  rw [e] at h
  rw [← h]
  exact hc n hn y0 hy0 i j α β

/-- The coefficient as a function of all variables of a layer. -/
private theorem layer_coefficient {A : Coeff d m} (hA : SmoothCoefficients A) {r : ℕ} {M lam : ℝ}
    (hc : CoefficientBound r M A) (S : Set (Point d × Point d × ℝ)) (i j : Fin d) (α β : Fin m) :
    JetBound (slowScale d (Point d × ℝ) lam) r S (fun _ => M) fun z => A z.2.1 i j α β := by
  set Λ : Point d × Point d × ℝ →L[ℝ] Point d :=
    (ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)) with hΛ
  have h1 : ‖Λ‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (ContinuousLinearMap.norm_fst_le ..)
      (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h2 := (coefficient_jetBound hA hc i j α β).comp_dir_of_norm_le_one Λ h1
  have su : SmoothNear (univ : Set (Point d)) fun y => A y i j α β :=
    ⟨univ, isOpen_univ, Subset.rfl, (hA.2 i j α β).contDiffOn⟩
  have h3 := h2.comp_linear su Λ (slowScale d (Point d × ℝ) lam) (by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [hΛ, slowScale])
  exact h3.mono_set fun _ _ => mem_univ _

private theorem exists_words {f : List (Point d)} (hf : ∀ g ∈ f, g ∈ range (basis (d := d))) :
    ∃ w : List (Fin d), f = w.map basis := by
  induction f with
  | nil => exact ⟨[], rfl⟩
  | cons g f ih =>
    obtain ⟨w, hw⟩ := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    obtain ⟨i, hi⟩ := hf g List.mem_cons_self
    exact ⟨i :: w, by rw [List.map_cons, hi, hw]⟩

/-- The scaled bounds. The constant depends only on the dimensions and on the number of derivatives. -/
public theorem layer_bounds (d m r : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (ell : ℝ) (A : Coeff d m), 2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (ν : Point d), ‖ν‖ = 1 → ∀ (U : Set (Point d)), IsOpen U → ∀ (T : ℝ), 0 < T →
    ∀ (k M : ℕ) (C MA : ℝ), Decays A ν T k r M C → 0 ≤ MA → CoefficientBound r MA A →
    (∀ r', ∃ k' C', Decays A ν T k' r' 1 C') →
    ∀ (h : Point d × Point d → Value m) (W : LayerField d m), Family A ν U h W → ∀ (lam Θ : ℝ),
      JetBound (slowScale d (Point d) lam) (k + r) (U ×ˢ univ) (fun _ => Θ) h →
      JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
          (fun z => c * (C * Θ * layerWeight T M z.2.2)) (Zf ν W) ∧
      (∀ i, JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
          (fun z => c * (C * Θ * layerWeight T M z.2.2 / (1 + z.2.2))) (Df ν i W)) ∧
      (∀ i, JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
          (fun z => 2 ^ r * d * m ^ 2 * MA * (c * (C * Θ * layerWeight T M z.2.2 / (1 + z.2.2))))
          (fun z => act (A z.2.1) (fun j => Df ν j W z) i)) ∧
      JetBound (slowScale d (Point d) lam) r (U ×ˢ univ) (fun _ => c * (C * Θ)) (βf ν W) := by
  let b₁ : Module.Basis (Fin d) ℝ (Point d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let b₂ : Module.Basis (Fin d ⊕ Unit) ℝ (Point d × ℝ) := b₁.prod (Module.Basis.singleton Unit ℝ)
  have hb₁ : ∀ l, b₁ l = basis l := fun l => by simp [b₁, basis]
  have hb₂ : ∀ g ∈ range b₂, ‖g‖ ≤ 1 := by
    rintro g ⟨l, rfl⟩
    rcases l with l | l
    · have e : b₂ (Sum.inl l) = (basis l, 0) := by
        simp [b₂, hb₁]
      rw [e]
      simp [Prod.norm_def, basis]
    · have e : b₂ (Sum.inr l) = (0, 1) := by
        simp [b₂]
      rw [e]
      simp [Prod.norm_def]
  obtain ⟨c₁, hc₁, K₁⟩ := jetBound_of_class (d := d) (F := Value m) b₂ r
  obtain ⟨c₂, hc₂, K₂⟩ := jetBound_of_class (d := d) (F := Value m) b₁ r
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro ell A hd he hA ν hν U hU T hT k M C MA hdec hMA hcA hall h W F lam Θ hb
  have hUo : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have hβ : ∀ (h : Point d × Point d → Value m) (W : LayerField d m), Family A ν U h W →
      ContDiffOn ℝ ∞ (βf ν W) (U ×ˢ univ) := fun h W F =>
    contDiffOn_infty.2 fun n => contDiffOn_dfast_beta hd he hA hν hU hT hall n [] h W F
  -- the derivative in the slow point of a family and of its data
  have step : ∀ (n : ℕ) (h : Point d × Point d → Value m) (W : LayerField d m) (l : Fin d),
      Family A ν U h W → JetBound (slowScale d (Point d) lam) (k + (n + 1)) (U ×ˢ univ) (fun _ => Θ) h →
      Family A ν U (fun z => fderiv ℝ h z (lam • basis l, 0)) (fun z => fderiv ℝ W z (lam • basis l, 0)) ∧
      JetBound (slowScale d (Point d) lam) (k + n) (U ×ˢ univ) (fun _ => Θ)
        (fun z => fderiv ℝ h z (lam • basis l, 0)) := by
    intro n h W l F hb
    refine ⟨F.deriv hd he hA hν hU _, ?_⟩
    have su : SmoothNear (U ×ˢ (univ : Set (Point d))) h := ⟨_, hUo, Subset.rfl, F.hs⟩
    have h1 := JetBound.fderiv_apply (r := k + n) (L := slowScale d (Point d) lam) hb su (basis l, 0)
    have e : slowScale d (Point d) lam (basis l, 0) = (lam • basis l, 0) := by
      simp [slowScale]
    rw [e] at h1
    refine h1.mono fun _ _ => le_of_eq ?_
    simp [Prod.norm_def, basis]
  have hcell : ∀ (n : ℕ) (h : Point d × Point d → Value m) (W : LayerField d m), Family A ν U h W →
      JetBound (slowScale d (Point d) lam) (k + n) (U ×ˢ univ) (fun _ => Θ) h → ∀ p ∈ U,
      SliceDecay ν T r M C Θ W p := fun n h W F hb p hp =>
    F.sliceDecay hdec hp (cellJetBound_of hU F.hs (hb.of_le (Nat.le_add_right _ _)) hp)
  -- the gradient
  have hD : ∀ i, JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
      (fun z => c₁ * (C * Θ * layerWeight T M z.2.2 / (1 + z.2.2))) (Df ν i W) := by
    intro i
    refine K₁ lam (depthSet U) (fun z => C * Θ * layerWeight T M z.2.2 / (1 + z.2.2))
      (fun n G => ∃ h W, Family A ν U h W ∧
        JetBound (slowScale d (Point d) lam) (k + n) (U ×ˢ univ) (fun _ => Θ) h ∧
        ∃ O, IsOpen O ∧ depthSet U ⊆ O ∧ EqOn G (Df ν i W) O) ?_ ?_ ?_ ?_ _ ?_
    · rintro n G ⟨h, W, F, hb, hO⟩
      exact ⟨h, W, F, hb.of_le (by omega), hO⟩
    · rintro n G l ⟨h, W, F, hb, O, hO, hsub, heq⟩
      obtain ⟨F', hb'⟩ := step n h W l F hb
      obtain ⟨OW, hOW, hsubW, hsW⟩ := F.Ws
      refine ⟨_, _, F', hb', O ∩ OW, hO.inter hOW, subset_inter hsub hsubW, fun z hz => ?_⟩
      have e : G =ᶠ[𝓝 z] Df ν i W := by
        filter_upwards [hO.mem_nhds hz.1] with y hy using heq hy
      change fderiv ℝ G z (lam • basis l, 0) = _
      rw [e.fderiv_eq]
      exact (dfast_fderiv_comm hOW hsW (lam • basis l, 0) _ hz.2).symm
    · rintro n G ⟨h, W, F, -, O, hO, hsub, heq⟩
      obtain ⟨OW, hOW, hsubW, hsW⟩ := F.Ws
      exact ⟨O ∩ OW, hO.inter hOW, subset_inter hsub hsubW,
        ((dfast_contDiffOn hOW hsW _).mono inter_subset_right).congr fun z hz => heq hz.1⟩
    · rintro n G ⟨h, W, F, hb, O, hO, hsub, heq⟩ f hf hlen ⟨p, w⟩ hz
      have S := hcell n h W F hb p hz.1
      have eG : (fun w => G (p, w)) =ᶠ[𝓝 w] fun w => Df ν i W (p, w) := by
        have : Prod.mk p ⁻¹' O ∈ 𝓝 w := (hO.preimage (by fun_prop)).mem_nhds (hsub hz)
        filter_upwards [this] with y hy using heq hy
      change ‖ds f (fun w => G (p, w)) w‖ ≤ _
      rw [(ds_congr eG f).eq_of_nhds]
      obtain ⟨O', hO', hsub', hs'⟩ := smoothNear_slice F.Ws hz.1
      have hs'' : ContDiffOn ℝ ∞ (fun w => Df ν i W (p, w)) O' :=
        (hs'.fderiv_of_isOpen hO' (by simp)).clm_apply contDiffOn_const
      refine (norm_ds_le hO' hs'' (fun g hg => hb₂ g (hf g hg)) (hsub' hz.2)).trans ?_
      exact JetBound.id_iff.1 (S.grad i) f.length hlen w hz.2
    · obtain ⟨OW, hOW, hsubW, -⟩ := F.Ws
      exact ⟨h, W, F, hb, OW, hOW, hsubW, fun _ _ => rfl⟩
  refine ⟨?_, fun i => (hD i).mono fun z hz => ?_, fun i => ?_, ?_⟩
  · -- the remainder
    have hZs : ∀ (h : Point d × Point d → Value m) (W : LayerField d m), Family A ν U h W →
        ∃ O, IsOpen O ∧ depthSet U ⊆ O ∧ ContDiffOn ℝ ∞ W O ∧ ContDiffOn ℝ ∞ (Zf ν W) O ∧
          O ⊆ {z | z.1 ∈ U} := by
      intro h W F
      obtain ⟨OW, hOW, hsubW, hsW⟩ := F.Ws
      refine ⟨OW ∩ {z | z.1 ∈ U}, hOW.inter (hU.preimage continuous_fst),
        subset_inter hsubW (fun z hz => hz.1), hsW.mono inter_subset_left, ?_, inter_subset_right⟩
      refine (hsW.mono inter_subset_left).sub ?_
      refine (hβ h W F).comp (g := βf ν W)
        (f := fun z : Point d × Point d × ℝ => (z.1, z.2.1 + z.2.2 • ν)) (by fun_prop) ?_
      exact fun z hz => ⟨hz.2, mem_univ _⟩
    have key : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U)
        (fun z => c₁ * (C * Θ * layerWeight T M z.2.2)) (Zf ν W) := by
      refine K₁ lam (depthSet U) (fun z => C * Θ * layerWeight T M z.2.2)
        (fun n G => ∃ h W, Family A ν U h W ∧
          JetBound (slowScale d (Point d) lam) (k + n) (U ×ˢ univ) (fun _ => Θ) h ∧
          ∃ O, IsOpen O ∧ depthSet U ⊆ O ∧ EqOn G (Zf ν W) O) ?_ ?_ ?_ ?_ _ ?_
      · rintro n G ⟨h, W, F, hb, hO⟩
        exact ⟨h, W, F, hb.of_le (by omega), hO⟩
      · rintro n G l ⟨h, W, F, hb, O, hO, hsub, heq⟩
        obtain ⟨F', hb'⟩ := step n h W l F hb
        obtain ⟨OZ, hOZ, hsubZ, hsW, -, hOU⟩ := hZs h W F
        refine ⟨_, _, F', hb', O ∩ OZ, hO.inter hOZ, subset_inter hsub hsubZ, fun z hz => ?_⟩
        have e : G =ᶠ[𝓝 z] Zf ν W := by
          filter_upwards [hO.mem_nhds hz.1] with y hy using heq hy
        change fderiv ℝ G z (lam • basis l, 0) = _
        rw [e.fderiv_eq]
        have hzU : z.1 ∈ U := hOU hz.2
        set q : Point d × Point d := (z.1, z.2.1 + z.2.2 • ν) with hq
        have hqU : q ∈ U ×ˢ (univ : Set (Point d)) := ⟨hzU, mem_univ _⟩
        let Λ : Point d × Point d × ℝ →L[ℝ] Point d × Point d :=
          (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
            ((ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).comp
              (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))
        have Fl := F.deriv hd he hA hν hU (basis l)
        have hβd : HasFDerivAt (βf ν W) (fderiv ℝ (βf ν W) q) (Λ z) :=
          (((hβ h W F).contDiffAt (hUo.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt
        have hWd : DifferentiableAt ℝ W z := (hsW.contDiffAt (hOZ.mem_nhds hz.2)).differentiableAt (by simp)
        have eZ : Zf ν W = fun z => W z - (βf ν W ∘ Λ) z := rfl
        have hZd := hWd.hasFDerivAt.fun_sub (hβd.comp z Λ.hasFDerivAt)
        rw [eZ, hZd.fderiv]
        have hΛ : Λ (lam • basis l, 0) = (lam • basis l, 0) := by simp [Λ]
        rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, hΛ]
        -- the derivative of the limit is the limit of the derivative
        have h1 := (F.hasFDerivAt_beta hd he hA hν hU hT hall [] hqU).fderiv
        change fderiv ℝ (βf ν W) q = _ at h1
        have h2 : fderiv ℝ (βf ν W) q (lam • basis l, 0) =
            lam • βf ν (fun z => fderiv ℝ W z (basis l, 0)) q := by
          rw [h1]
          have h3 : ∀ i, L₁ i ((lam • basis l, 0) : Point d × Point d) = if i = l then lam else 0 := by
            intro i
            simp [L₁, basis, EuclideanSpace.inner_single_left, PiLp.single_apply]
          have h4 : ∀ i, L₂ i ((lam • basis l, 0) : Point d × Point d) = 0 := fun i => by simp [L₂]
          simp only [_root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, h3, h4, zero_smul, Finset.sum_const_zero, add_zero, ite_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        have h5 : βf ν (fun z => fderiv ℝ W z (lam • basis l, 0)) q =
            lam • βf ν (fun z => fderiv ℝ W z (basis l, 0)) q := by
          have h6 := (Fl.tendstoUniformlyOn hU hT hall []).tendsto_at hqU
          have h7 := (h6.const_smul lam).limUnder_eq
          have e : (fun t : ℝ => fderiv ℝ W (q.1, q.2 - t • ν, t) (lam • basis l, 0)) =
              fun t => lam • fderiv ℝ W (q.1, q.2 - t • ν, t) (basis l, 0) := by
            funext t
            rw [← map_smul]
            simp
          unfold βf
          rw [e]
          exact h7
        rw [h2, Zf, h5]
      · rintro n G ⟨h, W, F, -, O, hO, hsub, heq⟩
        obtain ⟨OZ, hOZ, hsubZ, -, hsZ, -⟩ := hZs h W F
        exact ⟨O ∩ OZ, hO.inter hOZ, subset_inter hsub hsubZ,
          (hsZ.mono inter_subset_right).congr fun z hz => heq hz.1⟩
      · rintro n G ⟨h, W, F, hb, O, hO, hsub, heq⟩ f hf hlen ⟨p, w⟩ hz
        have S := hcell n h W F hb p hz.1
        have eG : (fun w => G (p, w)) =ᶠ[𝓝 w] fun w => Zf ν W (p, w) := by
          have : Prod.mk p ⁻¹' O ∈ 𝓝 w := (hO.preimage (by fun_prop)).mem_nhds (hsub hz)
          filter_upwards [this] with y hy using heq hy
        change ‖ds f (fun w => G (p, w)) w‖ ≤ _
        rw [(ds_congr eG f).eq_of_nhds]
        obtain ⟨OZ, hOZ, hsubZ, -, hsZ, -⟩ := hZs h W F
        have hO' : IsOpen (Prod.mk p ⁻¹' OZ) := hOZ.preimage (by fun_prop)
        have hs' : ContDiffOn ℝ ∞ (fun w => Zf ν W (p, w)) (Prod.mk p ⁻¹' OZ) :=
          hsZ.comp (contDiff_prodMk_right p).contDiffOn fun _ h => h
        refine (norm_ds_le hO' hs' (fun g hg => hb₂ g (hf g hg)) (hsubZ hz)).trans ?_
        exact JetBound.id_iff.1 S.rem f.length hlen w hz.2
      · obtain ⟨OZ, hOZ, hsubZ, -⟩ := hZs h W F
        exact ⟨h, W, F, hb, OZ, hOZ, hsubZ, fun _ _ => rfl⟩
    refine key.mono fun z hz => ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg_of_mul_nonneg_right (key.nonneg hz) hc₁)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg_of_mul_nonneg_right ((hD i).nonneg hz) hc₁)
  · -- the flux
    obtain ⟨OW, hOW, hsubW, hsW⟩ := F.Ws
    have sA : ∀ i j α β, SmoothNear (depthSet U) fun z : Point d × Point d × ℝ => A z.2.1 i j α β :=
      fun i j α β => ⟨univ, isOpen_univ, subset_univ _,
        ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)).contDiffOn⟩
    have sD : ∀ j, SmoothNear (depthSet U) (Df ν j W) := fun j => ⟨OW, hOW, hsubW, dfast_contDiffOn hOW hsW _⟩
    have h1 := JetBound.act (fun i j α β => layer_coefficient hA hcA (depthSet U) i j α β) hD sA sD i
    refine h1.mono fun z hz => ?_
    have h2 := (hD i).nonneg hz
    have h3 : 0 ≤ C * Θ * layerWeight T M z.2.2 / (1 + z.2.2) := nonneg_of_mul_nonneg_right h2 hc₁
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) h3) ?_
    positivity
  · -- the tail
    have key : JetBound (slowScale d (Point d) lam) r (U ×ˢ univ) (fun _ => c₂ * (C * Θ)) (βf ν W) := by
      refine K₂ lam (U ×ˢ univ) (fun _ => C * Θ)
        (fun n G => ∃ h W, Family A ν U h W ∧
          JetBound (slowScale d (Point d) lam) (k + n) (U ×ˢ univ) (fun _ => Θ) h ∧
          EqOn G (βf ν W) (U ×ˢ univ)) ?_ ?_ ?_ ?_ _ ⟨h, W, F, hb, fun _ _ => rfl⟩
      · rintro n G ⟨h, W, F, hb, hO⟩
        exact ⟨h, W, F, hb.of_le (by omega), hO⟩
      · rintro n G l ⟨h, W, F, hb, heq⟩
        obtain ⟨F', hb'⟩ := step n h W l F hb
        refine ⟨_, _, F', hb', fun q hq => ?_⟩
        have e : G =ᶠ[𝓝 q] βf ν W := by
          filter_upwards [hUo.mem_nhds hq] with y hy using heq hy
        change fderiv ℝ G q (lam • basis l, 0) = _
        rw [e.fderiv_eq]
        have Fl := F.deriv hd he hA hν hU (basis l)
        have h1 := (F.hasFDerivAt_beta hd he hA hν hU hT hall [] hq).fderiv
        change fderiv ℝ (βf ν W) q = _ at h1
        have h2 : fderiv ℝ (βf ν W) q (lam • basis l, 0) =
            lam • βf ν (fun z => fderiv ℝ W z (basis l, 0)) q := by
          rw [h1]
          have h3 : ∀ i, L₁ i ((lam • basis l, 0) : Point d × Point d) = if i = l then lam else 0 := by
            intro i
            simp [L₁, basis, EuclideanSpace.inner_single_left, PiLp.single_apply]
          have h4 : ∀ i, L₂ i ((lam • basis l, 0) : Point d × Point d) = 0 := fun i => by simp [L₂]
          simp only [_root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, h3, h4, zero_smul, Finset.sum_const_zero, add_zero, ite_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        have h5 : βf ν (fun z => fderiv ℝ W z (lam • basis l, 0)) q =
            lam • βf ν (fun z => fderiv ℝ W z (basis l, 0)) q := by
          have h6 := (Fl.tendstoUniformlyOn hU hT hall []).tendsto_at hq
          have h7 := (h6.const_smul lam).limUnder_eq
          have e : (fun t : ℝ => fderiv ℝ W (q.1, q.2 - t • ν, t) (lam • basis l, 0)) =
              fun t => lam • fderiv ℝ W (q.1, q.2 - t • ν, t) (basis l, 0) := by
            funext t
            rw [← map_smul]
            simp
          unfold βf
          rw [e]
          exact h7
        rw [h2, h5]
      · rintro n G ⟨h, W, F, -, heq⟩
        exact ⟨_, hUo, Subset.rfl, (hβ h W F).congr heq⟩
      · rintro n G ⟨h, W, F, hb, heq⟩ f hf hlen ⟨p, θ⟩ hz
        have S := hcell n h W F hb p hz.1
        have eG : (fun θ => G (p, θ)) = fun θ => βf ν W (p, θ) :=
          funext fun θ => heq ⟨hz.1, mem_univ _⟩
        change ‖ds f (fun θ => G (p, θ)) θ‖ ≤ _
        obtain ⟨w, rfl⟩ := exists_words (f := f) fun g hg => by
          obtain ⟨l, hl⟩ := hf g hg
          exact ⟨l, (hb₁ l).symm.trans hl⟩
        rw [eG, ← cellDerivs_eq_ds]
        exact S.cell w (by simpa using hlen) θ
    refine key.mono fun z hz => ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (nonneg_of_mul_nonneg_right (key.nonneg hz) hc₂)

end BoundaryLayers.LayerFirst
