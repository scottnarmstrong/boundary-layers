/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Pole
import all BoundaryLayers.Proofs.Regularity.FastColumns.Continue
import all BoundaryLayers.Proofs.Regularity.FastColumns.Inverse
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import all BoundaryLayers.Proofs.Regularity.Layer.Energy
import all BoundaryLayers.Proofs.Regularity.GraphFamily.Main
import BoundaryLayers.Proofs.Regularity.FastColumns.PoleData
import BoundaryLayers.Proofs.Regularity.FastColumns.Perturbation
import BoundaryLayers.Proofs.Regularity.FastColumns.MatrixBlocks
import BoundaryLayers.Proofs.Regularity.FastColumns.LocalEstimate
import BoundaryLayers.Proofs.Regularity.FastColumns.FinalCoordinates
import BoundaryLayers.Proofs.Regularity.FastColumns.Gluing

/-! Quantitative continuation of the normalized fast graph near the pole set. -/

noncomputable section

open Set NormedSpace ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.FastColumns

private theorem pow_ge_two {K : ℝ} (hK : 2 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ K ^ m :=
  hK.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ K by linarith) hm)

private theorem pb_restrict_enlarge {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S S' : Set E} {K : ℝ}
    {a b : ℕ → ℕ} {f : E → V} (hK : 1 ≤ K) (hf : PowerBound S K a f)
    (hs : S' ⊆ S) (he : ∀ j, a j ≤ b j) : PowerBound S' K b f :=
  ⟨hf.1.mono hs, fun j x hx => (hf.2 j x (hs hx)).trans (pow_le_pow_right₀ hK (he j))⟩

private def LocalSpec {E F U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (fast : F →L[ℂ] U) (M : E → (U × U) →L[ℂ] (U × U))
    (K : ℝ) (b decay : ℕ) (out : ℕ → ℕ) {Z : Set E}
    (z : Z) (L : E → F →L[ℂ] U × U) : Prop :=
    let r := (K ^ b)⁻¹
    let p := (ContinuousLinearMap.adjoint fast).comp (fst ℂ U U)
    PowerBound (Metric.ball (z : E) r) K out L ∧
    (∀ x ∈ Metric.ball (z : E) r, ∀ f, p (L x f) = f) ∧
    (∀ x ∈ Metric.ball (z : E) r, (M x).comp (L x) =
      (L x).comp ((sandwich p (L x)) (M x))) ∧
    (∀ x ∈ Metric.ball (z : E) r, ∀ f,
      (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (ContinuousLinearMap.adjoint fast (L x f).2)).re) ∧
    (∀ x ∈ Metric.ball (z : E) r, ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • (sandwich p (L x)) (M x))‖ ≤ K ^ decay * Real.exp (-(t * (K ^ decay)⁻¹))) ∧
    (∀ f, fast (ContinuousLinearMap.adjoint fast (L z f).2) = (L z f).2) ∧
    (∀ x ∈ Metric.ball (z : E) r, ∀ (L' : F →L[ℂ] U × U) (g' : F →L[ℂ] F),
      (∀ f, p (L' f) = f) → (M x).comp L' = L'.comp g' →
      (∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • g')‖ ≤ K ^ decay * Real.exp (-(t * (K ^ decay)⁻¹))) →
        L x = L')

private theorem glue_fast_graphs {E F U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    {fast : F →L[ℂ] U} {M : E → (U × U) →L[ℂ] (U × U)}
    {K : ℝ} {b decay : ℕ} {out : ℕ → ℕ} {Z : Set E}
    (hK : 2 ≤ K) (hf : ∀ f, ‖fast f‖ = ‖f‖) (dec_le_b : decay ≤ b)
    (localExists : ∀ z : Z, ∃ L, LocalSpec fast M K b decay out z L) :
    let U₀ := Metric.thickening (K ^ b)⁻¹ Z
    ∃ (P H : E → F →L[ℂ] U) (X g : E → F →L[ℂ] F),
      PowerBound U₀ K (fun j => out j + 1) P ∧ PowerBound U₀ K (fun j => out j + 1) H ∧
      PowerBound U₀ K (fun j => out j + 1) X ∧
      (∀ x ∈ Z, H x = 0) ∧ (∀ x ∈ Z, ∀ x' ∈ Z, M x = M x' → P x = P x' ∧ X x = X x') ∧
      ∀ x ∈ U₀,
        (∀ f, (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X x f)).re) ∧
        (∀ f, ContinuousLinearMap.adjoint fast (P x f) = 0 ∧
          ContinuousLinearMap.adjoint fast (H x f) = 0) ∧
        (∀ f, M x (fast f + P x f, fast (X x f) + H x f) =
          (fast (g x f) + P x (g x f), fast (X x (g x f)) + H x (g x f))) ∧
        ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • g x)‖ ≤ K ^ b * Real.exp (-(t * (K ^ b)⁻¹)) := by
  classical
  let r := (K ^ b)⁻¹
  let p := (ContinuousLinearMap.adjoint fast).comp (fst ℂ U U)
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  choose L hL using localExists
  change ∀ z, _ at hL
  simp only [LocalSpec] at hL
  have hagree (z w : Z) (x : E) (hx : x ∈ Metric.ball (z : E) r ∩ Metric.ball (w : E) r) :
      L z x = L w x :=
    (hL z).2.2.2.2.2.2 x hx.1 (L w x) ((sandwich p (L w x)) (M x))
      ((hL w).2.1 x hx.2) ((hL w).2.2.1 x hx.2) ((hL w).2.2.2.2.1 x hx.2)
  obtain ⟨Lglob, hLglob, hgleq⟩ := glue_powerBound L (fun z => (hL z).1) hagree
  let U₀ := Metric.thickening r Z
  have hcvr (x : E) (hx : x ∈ U₀) : ∃ z : Z, x ∈ Metric.ball (z : E) r := by
    change x ∈ Metric.thickening r Z at hx
    rw [Metric.thickening_eq_biUnion_ball] at hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨z,hz⟩, hzx⟩
  have hpglob (x : E) (hx : x ∈ U₀) (f : F) : p (Lglob x f) = f := by
    obtain ⟨z, hz⟩ := hcvr x hx
    rw [hgleq z hz]
    exact (hL z).2.1 x hz f
  have hopen : IsOpen U₀ := Metric.isOpen_thickening
  obtain ⟨P, H, X, hP, hH, hX, horth, hform, hdep⟩ :=
    extract_coordinates hopen hK hf Lglob hLglob hpglob
  let g := fun x => (sandwich p (Lglob x)) (M x)
  have hzball (z : Z) : (z : E) ∈ Metric.ball (z : E) r := Metric.mem_ball_self hr
  have hzU (z : Z) : (z : E) ∈ U₀ := by
    change (z : E) ∈ Metric.thickening r Z
    rw [Metric.thickening_eq_biUnion_ball]
    exact mem_iUnion₂.mpr ⟨z, z.property, hzball z⟩
  refine ⟨P, H, X, g, hP, hH, hX, ?_, ?_, ?_⟩
  · intro z hz
    let w : Z := ⟨z,hz⟩
    apply ContinuousLinearMap.ext
    intro f
    have hh := (hL w).2.2.2.2.2.1 f
    change fast (ContinuousLinearMap.adjoint fast (L w z f).2) = (L w z f).2 at hh
    rw [← hgleq w (hzball w), hform z (hzU w) f] at hh
    rw [map_add, fast_adjoint_apply hf, (horth z (hzU w) f).2, add_zero] at hh
    have hcanc : fast (X z f) + 0 = fast (X z f) + H z f := by simpa only [add_zero] using hh
    exact (add_left_cancel hcanc).symm
  · intro z hz w hw ho
    let z' : Z := ⟨z,hz⟩
    let w' : Z := ⟨w,hw⟩
    have hEq : Lglob z = Lglob w := by
      rw [hgleq z' (hzball z'), hgleq w' (hzball w')]
      have hmzw : M z = M w := ho
      exact (hL z').2.2.2.2.2.2 z (hzball z') (L w' w) (sandwich p (L w' w) (M w))
        ((hL w').2.1 w (hzball w')) (by rw [hmzw]; exact (hL w').2.2.1 w (hzball w'))
        ((hL w').2.2.2.2.1 w (hzball w'))
    exact ⟨(hdep z w hEq).1, (hdep z w hEq).2.2⟩
  · intro x hx
    obtain ⟨z, hz⟩ := hcvr x hx
    have hlx := hgleq z hz
    have hgx : g x = sandwich p (L z x) (M x) := by
      change sandwich p (Lglob x) (M x) = _
      rw [hlx]
    refine ⟨?_, horth x hx, ?_, ?_⟩
    · intro f
      have h := (hL z).2.2.2.1 x hz f
      rw [← hlx, hform x hx f, map_add, fast_adjoint_apply hf, (horth x hx f).2, add_zero] at h
      exact h
    · intro f
      have h := congrArg (fun A : F →L[ℂ] U × U => A f) ((hL z).2.2.1 x hz)
      change M x (L z x f) = L z x (sandwich p (L z x) (M x) f) at h
      simpa only [← hlx, ← hgx, hform x hx] using h
    · intro t ht
      rw [hgx]
      refine ((hL z).2.2.2.2.1 x hz t ht).trans ?_
      apply mul_le_mul (pow_le_pow_right₀ hK₁ dec_le_b) ?_ (Real.exp_pos _).le (by positivity)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hK₀ _) (pow_le_pow_right₀ hK₁ dec_le_b)) ht))

private theorem unique_near_lift {F Y H : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : H →L[ℂ] F) (q : H →L[ℂ] Y) (i : F →L[ℂ] H) (j : Y →L[ℂ] H)
    (hdec : ∀ v, i (p v) + j (q v) = v)
    (M : H →L[ℂ] H) (T₀ : Y →L[ℂ] Y)
    (L L' : F →L[ℂ] H) (g g' : F →L[ℂ] F) (V : F →L[ℂ] Y)
    {K : ℝ} (hK : 1 < K) {n d : ℕ} (hd : n < d)
    (A : (F →L[ℂ] Y) →L[ℂ] (F →L[ℂ] Y)) (hA : ‖A‖ ≤ K ^ n)
    (hAI : ∀ v, A (sylvester T₀ g' v) = v)
    (hp : ∀ f, p (L f) = f) (hp' : ∀ f, p (L' f) = f)
    (hL : M.comp L = L.comp g) (hL' : M.comp L' = L'.comp g')
    (hV : q.comp L = V)
    (hclose : ‖T₀ - (sandwich q j M - V.comp (sandwich p j M))‖ ≤ (K ^ d)⁻¹) :
    L = L' := by
  have hK₀ : 0 < K := zero_lt_one.trans hK
  have hInv (v : F →L[ℂ] Y) : ‖v‖ ≤ K ^ n * ‖T₀.comp v - v.comp g'‖ := by
    rw [← sylvester_apply]
    exact (show ‖v‖ = ‖A (sylvester T₀ g' v)‖ by rw [hAI]).le.trans
      (A.le_of_opNorm_le hA _)
  refine normalized_lifts_unique p q i j hdec M L L' g g' hp hp' hL hL' T₀ (pow_nonneg hK₀.le _) hInv ?_
  rw [hV]
  refine (mul_le_mul_of_nonneg_left hclose (pow_nonneg hK₀.le _)).trans_lt ?_
  rw [← div_eq_mul_inv]
  exact (div_lt_iff₀ (pow_pos hK₀ _)).mpr (by simpa using pow_lt_pow_right₀ hK hd)

public theorem fast_continuation : RegFastContinuation.Stmt := by
  intro e
  obtain ⟨n, hn, hDiss⟩ := RegLayerDissipative.proof
  obtain ⟨c, hPole⟩ := FastColumns.pole_data
  obtain ⟨mexp, hM⟩ := RegLayerFamily.proof e
  let m := max c (max n 10) + 1
  let decay := 2 * m + 4
  let inverse := 8 * (8 * m + 2 * decay)
  let small := inverse + 4 * m + 4
  let k := fun j => mexp j + 6 * m
  let coeff := fun j => RegLayer.eA (fun i => k i + 0) (fun i => k i + 0) j + k j + e 0 + inverse
  obtain ⟨β, jexp, hCont⟩ := FastColumns.continue_zero_graph coeff
  let localBound := fun j => max (jexp j) (k j)
  let b := β + e 0 + localBound 1 + small + 6 * m + decay
  let out := fun j => RegLayer.eA (fun i => jexp i + 3 * m) (fun _ => 3 * m) j
  refine ⟨b, fun j => out j + 1, by dsimp [b]; omega, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    K S Z slow fast o a hK hs _ hS hl hnormal htangent hphase hembed hcoeff hbZ hZ
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  let r : ℝ := (K ^ b)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let M := fun x => (o x).generator
  have hMp : PowerBound S K mexp M :=
    (hM E U W G o S K hK hS hl hnormal htangent hphase hembed hcoeff).2.2.2
  let Y := slowKernel fast × F × slowKernel fast
  let : Norm ((F →L[ℂ] Y) →L[ℂ] (F →L[ℂ] Y)) := by
    let V' := F →L[ℂ] Y
    let va : SeminormedAddCommGroup V' := inferInstance
    let vs : NormedSpace ℂ V' := inferInstance
    exact @hasOpNorm ℂ ℂ V' V' va va inferInstance inferInstance vs vs (RingHom.id ℂ)
  let p := (ContinuousLinearMap.adjoint fast).comp (fst ℂ U U)
  have hf : ∀ f, ‖fast f‖ = ‖f‖ := hs.fast_norm
  have hp : ‖p‖ ≤ 1 := by
    have hfast : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hf, one_mul]
    have ha : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by simpa using hfast
    apply opNorm_le_bound _ zero_le_one
    intro u
    change ‖ContinuousLinearMap.adjoint fast u.1‖ ≤ _
    exact ((ContinuousLinearMap.adjoint fast).le_of_opNorm_le ha _).trans
      (mul_le_mul_of_nonneg_left (_root_.norm_fst_le u) zero_le_one)
  have hzS (z : Z) : (z : E) ∈ S := hbZ z z.property (Metric.mem_ball_self (by positivity))
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hc : c ≤ m := by dsimp [m]; omega
  have hnm : n ≤ m := by dsimp [m]; omega
  have hm10 : 10 ≤ m := by dsimp [m]; omega
  have dec_le_b : decay ≤ b := by dsimp [b]; omega
  have km (i j : ℕ) (h : i ≤ j) : K ^ i ≤ K ^ j := pow_le_pow_right₀ hK₁ h
  have ki (i j : ℕ) (h : i ≤ j) : (K ^ j)⁻¹ ≤ (K ^ i)⁻¹ := inv_anti₀ (pow_pos hK₀ _) (km i j h)
  have prodpow (i j : ℕ) : K ^ i * K ^ j = K ^ (i + j) := (pow_add _ _ _).symm
  have hKpow (i : ℕ) : 1 ≤ K ^ i := one_le_pow₀ hK₁
  let R := K ^ m
  have hR : 2 ≤ R := pow_ge_two hK hm
  have hR₀ : 0 ≤ R := by positivity
  have hR₁ : 1 ≤ R := by linarith
  have localExists (z : Z) : ∃ L, LocalSpec fast M K b decay out z L := by
    have hz := hZ z z.property
    have ho := hl z (hzS z)
    have htan : ∀ u, ContinuousLinearMap.adjoint fast u = 0 → (o z).tangent u = 0 :=
      fun _ => tangent_slow_kernel hs hz.1
    have hpf := fast_phase_mem hs hz.2.2.1
    have hps : ∀ u, ContinuousLinearMap.adjoint fast u = 0 →
        ContinuousLinearMap.adjoint fast ((o z).phase u) = 0 :=
      fun _ => slow_phase_mem ho hpf
    obtain ⟨X₀, Y₀, Z₀, P₀, hX₀, hY₀, hZ₀, hx₀, hy, hj, hP₀, hpos, hlift, hexp⟩ :=
      hPole F U W G fast (o z) K hK ho hf hz.2.2.2 htan hps
    let J := -Z₀
    let D₀ := Y₀ - X₀
    have hJD (f : F) : J (D₀ f) = f := by
      change -(Z₀ (Y₀ f - X₀ f)) = f
      rw [← neg_sub, map_neg, neg_neg, (hZ₀ f).1]
    have hDJ (f : F) : D₀ (J f) = f := by
      change Y₀ (-Z₀ f) - X₀ (-Z₀ f) = f
      rw [map_neg, map_neg, neg_sub_neg, (hZ₀ f).2]
    let i := forwardLift fast X₀ P₀
    let j := complement fast D₀
    let q := quotient fast hf X₀ J P₀
    obtain ⟨hi, hj', hq⟩ := frame_norms hf X₀ Y₀ J P₀ hR
      (hx₀.trans (km c m hc)) (hy.trans (km c m hc))
      (by simpa [J] using hj.trans (km c m hc)) (hP₀.trans (km c m hc))
    have hi' : ‖i‖ ≤ K ^ (3 * m) :=
      hi.trans (by dsimp [R]; rw [← pow_mul]; exact km _ _ (by omega))
    have hj'' : ‖j‖ ≤ K ^ (3 * m) := by simpa [R, ← pow_mul, Nat.mul_comm] using hj'
    have hq' : ‖q‖ ≤ K ^ (3 * m) := by simpa [R, ← pow_mul, Nat.mul_comm] using hq
    let B := fun x => sandwich p i (M x)
    let C := fun x => sandwich p j (M x)
    let D := fun x => sandwich q i (M x)
    let T := fun x => sandwich q j (M x)
    have transfer {A B₁ : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
        [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] (u : U × U →L[ℂ] B₁)
        (v : A →L[ℂ] U × U) (hu : ‖u‖ ≤ K ^ (3 * m)) (hv : ‖v‖ ≤ K ^ (3 * m)) :
        PowerBound S K k (fun x => sandwich u v (M x)) := by
      apply RegGraphFamily.map_powerBound hS hMp ((sandwich u v).restrictScalars ℝ) (n := 6 * m)
      · intro A'
        refine ((sandwich u v).le_opNorm A').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_sandwich_le u v).trans ?_
        rw [show 6 * m = 3 * m + 3 * m by omega, pow_add]
        exact mul_le_mul hu hv (norm_nonneg _) (by positivity)
      · exact hK₀.le
    have hp' : ‖p‖ ≤ K ^ (3 * m) := hp.trans (hKpow _)
    have hB := transfer p i hp' hi'
    have hC := transfer p j hp' hj''
    have hD := transfer q i hq' hi'
    have hT := transfer q j hq' hj''
    have hdec := centered_decomposition hf X₀ D₀ J hDJ P₀
    let B₀ := graphGenerator (compress fast (o z)).generator X₀
    have hcenter (f : F) : M z (i f) = i (B₀ f) := hlift f
    have hBz : B z = B₀ := by
      apply ContinuousLinearMap.ext
      intro f
      change p (M z (i f)) = _
      rw [hcenter]
      exact fast_projection_lift hf X₀ P₀ _
    have hDz : D z = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      change q (M z (i f)) = 0
      rw [hcenter]
      exact quotient_lift hf X₀ J P₀ _
    have hMz : ‖M z‖ ≤ K ^ m := (RegLayer.norm_generator_le ho hK).trans (km 10 m hm10)
    have hTz : ‖T z‖ ≤ K ^ (8 * m) := by
      refine ((sandwich q j).le_opNorm (M z)).trans ?_
      calc
        _ ≤ (K ^ (3 * m) * K ^ (3 * m)) * K ^ m := by
          refine mul_le_mul ((norm_sandwich_le q j).trans ?_) hMz (norm_nonneg _) (by positivity)
          exact mul_le_mul hq' hj'' (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [prodpow, prodpow]; exact km _ _ (by omega)
    let Lbound := K ^ (8 * m + 2 * decay)
    have hRL : K ^ (8 * m) ≤ Lbound := km _ _ (by omega)
    have bb (g' : F →L[ℂ] F) {γ : ℕ} (hγ : γ ≤ decay)
        (hg' : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • g')‖ ≤
          K ^ γ * Real.exp (-(t * (K ^ γ)⁻¹))) :
        ∃ A : (F →L[ℂ] Y) →L[ℂ] (F →L[ℂ] Y), ‖A‖ ≤ K ^ inverse ∧
          (∀ v, sylvester (T z) g' (A v) = v) ∧ ∀ v, A (sylvester (T z) g' v) = v := by
      have hYt (t : ℝ) (ht : 0 ≤ t) := (hexp t ht).2.trans (km c (8 * m) (by omega))
      have hmul : K ^ (8 * m) * K ^ γ / (K ^ γ)⁻¹ ≤ Lbound := by
        rw [div_inv_eq_mul, prodpow, prodpow]
        exact km _ _ (by omega)
      have hgt (t : ℝ) (ht : 0 ≤ t) :
          ‖exp ((t : ℂ) • g')‖ ≤ K ^ γ * Real.exp (-(K ^ γ)⁻¹ * t) := by
        simpa only [neg_mul, mul_comm t ((K ^ γ)⁻¹), mul_neg] using hg' t ht
      obtain ⟨A, hA, hrA, hlA⟩ := quotient_sylvester_inverse ho hf htan hps hpf hJD P₀ hX₀ hY₀
        (pow_ge_two hK (by omega)) hTz hYt g' (pow_nonneg hK₀.le _) (by positivity) hgt hRL hmul
      exact ⟨A, by simpa only [Lbound, ← pow_mul, inverse, Nat.mul_comm 8] using hA, hrA, hlA⟩
    obtain ⟨A, hA, hra, hla⟩ := bb (B z) (show c ≤ decay by dsimp [decay]; omega)
      (by rw [hBz]; exact fun t ht => (hexp t ht).1)
    have hzball : Metric.ball (z : E) (K ^ coeff 0)⁻¹ ⊆ S :=
      (ball_shrink hK₁ (z : E) (show e 0 ≤ coeff 0 by dsimp [coeff]; omega)).trans (hbZ z z.property)
    obtain ⟨hlin, hquad⟩ := coeff_powerBound_restrict hS hK hB hC hT hzball
      (a := coeff) (fun _ => by dsimp [coeff]; omega) (fun _ => by dsimp [coeff]; omega)
    obtain ⟨Vgraph, hWz, hWp, hWeq⟩ := hCont E F Y K z B C D T A hK
      (pb_restrict_enlarge hK₁ hD hzball (fun _ => by dsimp [coeff]; omega))
      hlin hquad
      hDz (hA.trans (km _ _ (by dsimp [coeff]; omega))) hra hla
    have hbr : Metric.ball (z : E) r ⊆ Metric.ball (z : E) (K ^ β)⁻¹ :=
      ball_shrink hK₁ (z : E) (by dsimp [b]; omega)
    have hrS : Metric.ball (z : E) r ⊆ S :=
      (ball_shrink hK₁ (z : E) (show e 0 ≤ b by dsimp [b]; omega)).trans (hbZ z z.property)
    let L := fun x => i + j.comp (Vgraph x)
    let g := fun x => B x + (C x).comp (Vgraph x)
    have hLz : L z = i := by simp [L, hWz]
    have hL (x : E) (hx : x ∈ Metric.ball (z : E) r) :
        (M x).comp (L x) = (L x).comp (g x) :=
      block_invariant p q i j hdec (M x) (Vgraph x) (hWeq x (hbr hx))
    have hlp (x : E) (f : F) : p (L x f) = f := by
      change p (i f + j (Vgraph x f)) = f
      rw [map_add]
      have hu : p (i f) = f := fast_projection_lift hf X₀ P₀ _
      have hv : p (j (Vgraph x f)) = 0 := fast_projection_complement D₀ _
      rw [hu, hv, add_zero]
    have hlq (x : E) : q.comp (L x) = Vgraph x := by
      apply ContinuousLinearMap.ext
      intro f
      change q (i f + j (Vgraph x f)) = _
      rw [map_add, quotient_lift hf, quotient_complement hf _ _ _ hJD, zero_add]
    have hlag (x : E) (hx : x ∈ Metric.ball (z : E) r) : sandwich p (L x) (M x) = g x := by
      apply ContinuousLinearMap.ext
      intro f
      change p (M x (i f + j (Vgraph x f))) = p (M x (i f)) + p (M x (j (Vgraph x f)))
      simp only [map_add]
    have hLpb : PowerBound (Metric.ball (z : E) r) K out L := by
      have h₁ (A' : F →L[ℂ] Y) :
          ‖j.comp A'‖ ≤ K ^ (3 * m) * ‖A'‖ := (opNorm_comp_le j A').trans
        (mul_le_mul_of_nonneg_right hj'' (norm_nonneg _))
      have hpW := RegGraphFamily.map_powerBound Metric.isOpen_ball hWp
        (((compL ℂ F Y (U × U)) j).restrictScalars ℝ) h₁ hK₀.le
      have hiPB : PowerBound (Metric.ball (z : E) (K ^ β)⁻¹) K (fun _ => 3 * m) (fun _ => i) := by
        refine ⟨contDiffOn_const, fun d x _ => ?_⟩
        cases d with
        | zero => simpa only [norm_iteratedFDeriv_zero] using hi'
        | succ d => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _, Pi.zero_apply, norm_zero]; positivity
      change PowerBound _ _ _ (fun x => j.comp (Vgraph x)) at hpW
      have hadd := RegLayer.pb_add hpW hiPB Metric.isOpen_ball hK
      have hsum : (fun x => j.comp (Vgraph x) + i) = L := by
        funext x
        exact add_comm _ _
      rw [hsum] at hadd
      exact pb_restrict_enlarge hK₁ hadd hbr (fun _ => le_rfl)
    have hnear (x : E) (hx : x ∈ Metric.ball (z : E) r) :
        ‖g x - B z‖ ≤ (K ^ small)⁻¹ ∧
        ‖T z - (T x - (Vgraph x).comp (C x))‖ ≤ (K ^ small)⁻¹ ∧
        ‖Vgraph x‖ ≤ (K ^ small)⁻¹ := by
      let b' := β + e 0
      have sub₁ : Metric.ball (z : E) (K ^ b')⁻¹ ⊆ Metric.ball (z : E) (K ^ β)⁻¹ :=
        ball_shrink hK₁ _ (by dsimp [b']; omega)
      have sub₂ : Metric.ball (z : E) (K ^ b')⁻¹ ⊆ S :=
        (ball_shrink hK₁ _ (show e 0 ≤ b' by dsimp [b']; omega)).trans (hbZ z z.property)
      have hCx : ‖C x‖ ≤ K ^ (6 * m + 10) := by
        refine ((sandwich p j).le_opNorm (M x)).trans ?_
        have hmₓ := RegLayer.norm_generator_le (hl x (hrS hx)) hK
        rw [pow_add]
        refine mul_le_mul ((norm_sandwich_le p j).trans ?_) hmₓ (norm_nonneg _) (by positivity)
        rw [show 6 * m = 3 * m + 3 * m by omega, pow_add]
        exact mul_le_mul hp' hj'' (norm_nonneg _) (by positivity)
      exact diagonal_near hK
        (pb_restrict_enlarge hK₁ hB sub₂ (fun _ => le_max_right _ _))
        (pb_restrict_enlarge hK₁ hT sub₂ (fun _ => le_max_right _ _))
        (pb_restrict_enlarge hK₁ hWp sub₁ (fun _ => le_max_left _ _))
        hWz hCx (ball_shrink hK₁ _ (show b' + localBound 1 + (small + (6*m + 10) + 1) ≤ b by
          dsimp [b', b]
          have : 11 ≤ decay := by dsimp [decay]; omega
          omega) hx)
    have hgexp (x : E) (hx : x ∈ Metric.ball (z : E) r) (t : ℝ) (ht : 0 ≤ t) :
        ‖exp ((t : ℂ) • g x)‖ ≤ K ^ decay * Real.exp (-(t * (K ^ decay)⁻¹)) := by
      let N := (compress fast (o z)).generator
      have hNd := hDiss F W G (compress fast (o z)) K hK (compress_isLayer ho hf) hz.2.2.2
      have hN : GraphDissipative R⁻¹ R N :=
        ⟨hNd.1.trans (km n m hnm), fun v => hNd.2 v |>.trans (neg_le_neg
          (mul_le_mul_of_nonneg_right (ki n m hnm) (by positivity)))⟩
      have hPX : ∀ f, 0 ≤ (inner ℂ f (X₀ f)).re := fun f => (by positivity :
        0 ≤ (K ^ c)⁻¹ * ‖f‖ ^ 2).trans (hpos f)
      have hclose : ‖g x - graphGenerator N X₀‖ ≤ (K ^ small)⁻¹ := by
        change ‖g x - B₀‖ ≤ _
        rw [← hBz]; exact (hnear x hx).1
      exact decay_near_graph hK hm (by dsimp [small]; omega) hN hX₀ hPX
        (hx₀.trans (km c m hc)) hclose t ht
    have hpositive (x : E) (hx : x ∈ Metric.ball (z : E) r) (f : F) :
        (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤
          (inner ℂ f (ContinuousLinearMap.adjoint fast (L x f).2)).re := by
      let v := ContinuousLinearMap.adjoint fast (j (Vgraph x f)).2
      have hve : ContinuousLinearMap.adjoint fast (L x f).2 = X₀ f + v := by
        change ContinuousLinearMap.adjoint fast (fast (X₀ f) + (j (Vgraph x f)).2) = _
        rw [map_add, fast_adjoint_apply hf]
      have vnorm : ‖v‖ ≤ (K ^ (c+1))⁻¹ * ‖f‖ := by
        have hδ : K ^ (3*m) * (K ^ small)⁻¹ ≤ (K ^ (c+1))⁻¹ := by
          refine (mul_le_mul_of_nonneg_left (ki _ _ (show 3*m+(c+1) ≤ small by dsimp [small]; omega))
            (by positivity)).trans_eq ?_
          rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK₀.ne'), one_mul]
        have hv : ‖v‖ ≤ ‖j (Vgraph x f)‖ := by
          have hpa : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by
            have hfast : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun g => by rw [hf, one_mul]
            simpa using hfast
          exact ((ContinuousLinearMap.adjoint fast).le_of_opNorm_le hpa _).trans
            (by rw [one_mul]; exact _root_.norm_snd_le _)
        refine hv.trans ((j.le_of_opNorm_le hj'' _).trans ?_)
        calc
          _ ≤ K ^ (3*m) * ((K ^ small)⁻¹ * ‖f‖) :=
            mul_le_mul_of_nonneg_left ((Vgraph x).le_of_opNorm_le (hnear x hx).2.2 _) (by positivity)
          _ ≤ _ := by rw [← mul_assoc]; gcongr
      rw [hve]
      exact positive_near_flux hK (by dsimp [b, small]; omega) X₀ f v (hpos f) vnorm
    refine ⟨L, hLpb, fun x _ => hlp x, fun x hx => by rw [hlag x hx]; exact hL x hx,
      hpositive, fun x hx t ht => by rw [hlag x hx]; exact hgexp x hx t ht, ?_, ?_⟩
    · intro f
      rw [hLz]
      change fast (ContinuousLinearMap.adjoint fast (fast (X₀ f))) = fast (X₀ f)
      rw [fast_adjoint_apply hf]
    · intro x hx L' g' hp' hg' hg'd
      obtain ⟨A', hnA, _, hlA⟩ := bb g' le_rfl hg'd
      exact unique_near_lift p q i j hdec (M x) (T z) (L x) L' (g x) g' (Vgraph x)
        (by linarith) (show inverse < small by dsimp [small]; omega) A' hnA hlA
        (hlp x) hp' (hL x hx) hg' (hlq x) (hnear x hx).2.1

  obtain ⟨P, H, X, g, hP, hH, hX, h0, hdep, hg⟩ := glue_fast_graphs hK hf dec_le_b localExists
  exact ⟨P, H, X, g, hP, hH, hX, h0,
    fun x hx y hy he => hdep x hx y hy (congrArg LayerOps.generator he), hg⟩

end BoundaryLayers.FastColumns

namespace BoundaryLayers

public theorem RegFastContinuation.proof : RegFastContinuation.Stmt :=
  FastColumns.fast_continuation

end BoundaryLayers
