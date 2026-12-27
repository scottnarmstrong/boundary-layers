/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerFirst.Family
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The decay of one family of solutions and the smoothness of the limit in the slow point. Expansion paper,
Lemma 6.2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d m : ℕ}

/-- The conclusion of the decay estimate at fixed constants, `Expansion.HalfDecay.Stmt`. -/
@[expose] public def Decays (A : Coeff d m) (ν : Point d) (T : ℝ) (k r M : ℕ) (C : ℝ) : Prop :=
  ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ),
    TorusSmooth h → CellJetBound k B h → HalfSolution A ν h 0 W →
    ∃ b : Field d m, TorusSmooth b ∧ IsFree ν b ∧ CellJetBound r (C * B) b ∧
      (∀ θ, Tendsto (fun t : ℝ => W (θ - t • ν, t)) atTop (𝓝 (b θ))) ∧
      JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * B * layerWeight T M z.2)
        (fun z => W z - b (z.1 + z.2 • ν)) ∧
      ∀ i, JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d)
        (fun z => C * B * layerWeight T M z.2 / (1 + z.2)) (phaseD ν i W)

/-- The decay of a family at one slow point. -/
public structure SliceDecay (ν : Point d) (T : ℝ) (r M : ℕ) (C K : ℝ) (W : LayerField d m) (p : Point d) :
    Prop where
  smooth : TorusSmooth fun θ => βf ν W (p, θ)
  free : IsFree ν fun θ => βf ν W (p, θ)
  cell : CellJetBound r (C * K) fun θ => βf ν W (p, θ)
  tends : ∀ θ, Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (βf ν W (p, θ)))
  rem : JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * K * layerWeight T M z.2)
    (fun w => Zf ν W (p, w))
  grad : ∀ i, JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d)
    (fun z => C * K * layerWeight T M z.2 / (1 + z.2)) (fun w => Df ν i W (p, w))

public theorem Family.sliceDecay {A : Coeff d m} {ν : Point d} {U : Set (Point d)}
    {h : Point d × Point d → Value m} {W : LayerField d m} (F : Family A ν U h W) {T : ℝ} {k r M : ℕ} {C K : ℝ}
    (hD : Decays A ν T k r M C) {p : Point d} (hp : p ∈ U)
    (hK : CellJetBound k K fun y => h (p, y)) : SliceDecay ν T r M C K W p := by
  have ht : TorusSmooth fun y => h (p, y) := by
    refine ⟨contDiffOn_univ.1 ?_, F.hp p hp⟩
    exact F.hs.comp (contDiff_prodMk_right p).contDiffOn fun y _ => ⟨hp, mem_univ _⟩
  obtain ⟨b, hb, hfree, hcell, htend, hrem, hgrad⟩ := hD _ _ K ht hK (F.sol p hp)
  have e : (fun θ => βf ν W (p, θ)) = b := funext fun θ => (htend θ).limUnder_eq
  have e' : ∀ θ, βf ν W (p, θ) = b θ := fun θ => congrFun e θ
  have eZ : (fun w => Zf ν W (p, w)) = fun w : Point d × ℝ => W (p, w) - b (w.1 + w.2 • ν) := by
    funext w
    simp only [Zf, e']
  exact ⟨e ▸ hb, e ▸ hfree, e ▸ hcell, fun θ => (e' θ).symm ▸ htend θ, eZ ▸ hrem, hgrad⟩

/-- Derivatives of a function of `θ = y + t ν` in the directions of `y`. -/
public theorem ds_comp_phase (ν : Point d) {b : Point d → Value m} (hb : ContDiff ℝ ∞ b) (f : List (Point d)) :
    ds (f.map fun u => ((u, 0) : Point d × ℝ)) (fun w => b (w.1 + w.2 • ν)) = fun w => ds f b (w.1 + w.2 • ν) := by
  induction f with
  | nil => rfl
  | cons u f ih =>
    funext w
    simp only [List.map_cons, ds, ih]
    have hd : DifferentiableAt ℝ (ds f b) (w.1 + w.2 • ν) :=
      ((ds_contDiffOn isOpen_univ hb.contDiffOn f).contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt
        (by simp)
    let Λ : Point d × ℝ →L[ℝ] Point d :=
      ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν
    have h1 := hd.hasFDerivAt.comp w Λ.hasFDerivAt
    have e : (fun w : Point d × ℝ => ds f b (w.1 + w.2 • ν)) = ds f b ∘ Λ := rfl
    rw [e, h1.fderiv]
    simp [Λ]

public theorem ds_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O) {u v : E → F} (hu : ContDiffOn ℝ ∞ u O)
    (hv : ContDiffOn ℝ ∞ v O) (f : List E) : EqOn (ds f fun x => u x - v x) (fun x => ds f u x - ds f v x) O := by
  induction f with
  | nil => exact fun _ _ => rfl
  | cons g f ih =>
    intro x hx
    have h : ds f (fun x => u x - v x) =ᶠ[𝓝 x] fun x => ds f u x - ds f v x := by
      filter_upwards [hO.mem_nhds hx] with y hy using ih hy
    have d1 : DifferentiableAt ℝ (ds f u) x :=
      ((ds_contDiffOn hO hu f).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (ds f v) x :=
      ((ds_contDiffOn hO hv f).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    simp only [ds, h.fderiv_eq, fderiv_fun_sub d1 d2]
    rfl

/-- The derivatives in the phase of a solution converge to those of the limit, at the rate of the decay. -/
public theorem SliceDecay.norm_sub_le {ν : Point d} {T : ℝ} {M : ℕ} {C K : ℝ} {W : LayerField d m} {p : Point d}
    {f : List (Point d)} (S : SliceDecay ν T f.length M C K W p)
    (sW : SmoothNear (cylinder d) fun w => W (p, w)) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    ‖dfast (f.map fun u => ((u, 0) : Point d × ℝ)) W (p, θ - t • ν, t) - ds f (fun θ => βf ν W (p, θ)) θ‖ ≤
      C * K * layerWeight T M t * ∏ k : Fin (f.map fun u => ((u, 0) : Point d × ℝ)).length,
        ‖(f.map fun u => ((u, 0) : Point d × ℝ)).get k‖ := by
  set f' := f.map fun u => ((u, 0) : Point d × ℝ) with hf'
  set b := fun θ => βf ν W (p, θ) with hb
  obtain ⟨O, hO, hsub, hs⟩ := sW
  have hbs : ContDiff ℝ ∞ b := S.smooth.1
  have hbφ : ContDiffOn ℝ ∞ (fun w : Point d × ℝ => b (w.1 + w.2 • ν)) O :=
    (hbs.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))).contDiffOn
  have hz : (θ - t • ν, t) ∈ cylinder d := ht
  have e1 := ds_sub hO hs hbφ f' (hsub hz)
  have e2 : ds f' (fun w => W (p, w) - b (w.1 + w.2 • ν)) (θ - t • ν, t) =
      dfast f' W (p, θ - t • ν, t) - ds f b θ := by
    rw [e1, hf', ds_comp_phase ν hbs]
    simp only [sub_add_cancel]
    rfl
  have hZ : ContDiffOn ℝ ∞ (fun w => Zf ν W (p, w)) O := hs.sub hbφ
  have eZ : (fun w => Zf ν W (p, w)) = fun w : Point d × ℝ => W (p, w) - b (w.1 + w.2 • ν) := rfl
  rw [← e2, ← eZ, ds_eq_iteratedFDeriv hO hZ f' (hsub hz)]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have h := JetBound.id_iff.1 S.rem f'.length (by simp [hf']) _ hz
  exact h

public theorem tendstoUniformlyOn_of_weight {X V : Type*} [NormedAddCommGroup V] {s : Set X} {g : ℝ → X → V}
    {G : X → V} {T c : ℝ} (hT : 0 < T) (h : ∀ t ≥ 0, ∀ x ∈ s, ‖g t x - G x‖ ≤ c * layerWeight T 1 t) :
    TendstoUniformlyOn g G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun t : ℝ => c * layerWeight T 1 t) atTop (𝓝 (c * 0)) := by
    refine Tendsto.const_mul c ?_
    unfold layerWeight
    simp only [pow_one]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hT))
  rw [mul_zero] at h0
  filter_upwards [h0.eventually_lt_const hε, eventually_ge_atTop 0] with t h1 h2 x hx
  rw [dist_comm, dist_eq_norm]
  exact (h t h2 x hx).trans_lt h1

/-- The derivatives in the phase of the limits of a family converge uniformly. -/
public theorem Family.tendstoUniformlyOn {A : Coeff d m} {ν : Point d} {U : Set (Point d)}
    {h : Point d × Point d → Value m} {W : LayerField d m} (F : Family A ν U h W) (hU : IsOpen U) {T : ℝ}
    (hT : 0 < T) (hD : ∀ r, ∃ k C, Decays A ν T k r 1 C) (f : List (Point d)) :
    TendstoUniformlyOn (fun (t : ℝ) (q : Point d × Point d) =>
        dfast (f.map fun u => ((u, 0) : Point d × ℝ)) W (q.1, q.2 - t • ν, t))
      (dfast f (βf ν W)) atTop (U ×ˢ univ) := by
  obtain ⟨k, C, hk⟩ := hD f.length
  obtain ⟨Θ, -, hΘ⟩ := F.exists_bound k
  refine tendstoUniformlyOn_of_weight (c := C * Θ * ∏ j : Fin (f.map fun u => ((u, 0) : Point d × ℝ)).length,
    ‖(f.map fun u => ((u, 0) : Point d × ℝ)).get j‖) hT fun t ht q hq => ?_
  have hp : q.1 ∈ U := hq.1
  have S := F.sliceDecay hk hp (cellJetBound_of hU F.hs hΘ hp)
  refine (S.norm_sub_le (smoothNear_slice F.Ws hp) q.2 ht).trans_eq ?_
  ring

/-- The derivative in the coordinate `i` of the slow point, resp. of the phase. -/
@[expose] public def L₁ (i : Fin d) : Point d × Point d →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp (ContinuousLinearMap.fst ℝ (Point d) (Point d))

@[expose] public def L₂ (i : Fin d) : Point d × Point d →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d))

/-- The derivative of the limits of a family. -/
public theorem Family.hasFDerivAt_beta {A : Coeff d m} {ν : Point d} {U : Set (Point d)} {ell : ℝ} (hd : 2 ≤ d)
    (he : Elliptic ell A) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1) (hU : IsOpen U) {T : ℝ} (hT : 0 < T)
    (hD : ∀ r, ∃ k C, Decays A ν T k r 1 C) (f : List (Point d)) {h : Point d × Point d → Value m}
    {W : LayerField d m} (F : Family A ν U h W) {q : Point d × Point d} (hq : q ∈ U ×ˢ (univ : Set (Point d))) :
    HasFDerivAt (dfast f (βf ν W))
      ((∑ i, (L₁ i).smulRight (dfast f (βf ν fun z => fderiv ℝ W z (basis i, 0)) q)) +
        ∑ i, (L₂ i).smulRight (dfast (basis i :: f) (βf ν W) q)) q := by
  have hUo : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  set e := EuclideanSpace.basisFun (Fin d) ℝ with he'
  set f' := f.map fun u => ((u, 0) : Point d × ℝ) with hf'
  have Fi : ∀ i : Fin d, Family A ν U (fun z => fderiv ℝ h z (basis i, 0))
      (fun z => fderiv ℝ W z (basis i, 0)) := fun i => F.deriv hd he hA hν hU (basis i)
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (g := dfast f (βf ν W)) (x := q)
    (g' := fun q => (∑ i, (L₁ i).smulRight (dfast f (βf ν fun z => fderiv ℝ W z (basis i, 0)) q)) +
      ∑ i, (L₂ i).smulRight (dfast (basis i :: f) (βf ν W) q))
    (f := fun (t : ℝ) (q : Point d × Point d) => dfast f' W (q.1, q.2 - t • ν, t))
    (f' := fun (t : ℝ) (q : Point d × Point d) =>
      (∑ i, (L₁ i).smulRight (dfast f' (fun z => fderiv ℝ W z (basis i, 0)) (q.1, q.2 - t • ν, t))) +
        ∑ i, (L₂ i).smulRight (dfast ((basis i :: f).map fun u => ((u, 0) : Point d × ℝ)) W
          (q.1, q.2 - t • ν, t)))
    ?_ ?_ ?_
  · refine (?_ : TendstoUniformlyOn _ _ atTop (U ×ˢ univ)).tendstoUniformlyOnFilter.mono_right
      (le_principal_iff.2 (hUo.mem_nhds hq))
    have h1 : ∀ i, TendstoUniformlyOn (fun (t : ℝ) (q : Point d × Point d) =>
        (L₁ i).smulRight (dfast f' (fun z => fderiv ℝ W z (basis i, 0)) (q.1, q.2 - t • ν, t)))
        (fun q => (L₁ i).smulRight (dfast f (βf ν fun z => fderiv ℝ W z (basis i, 0)) q)) atTop (U ×ˢ univ) :=
      fun i => ((ContinuousLinearMap.smulRightL ℝ (Point d × Point d) (Value m)) (L₁ i)).uniformContinuous
        |>.comp_tendstoUniformlyOn ((Fi i).tendstoUniformlyOn hU hT hD f)
    have h2 : ∀ i, TendstoUniformlyOn (fun (t : ℝ) (q : Point d × Point d) =>
        (L₂ i).smulRight (dfast ((basis i :: f).map fun u => ((u, 0) : Point d × ℝ)) W (q.1, q.2 - t • ν, t)))
        (fun q => (L₂ i).smulRight (dfast (basis i :: f) (βf ν W) q)) atTop (U ×ˢ univ) :=
      fun i => ((ContinuousLinearMap.smulRightL ℝ (Point d × Point d) (Value m)) (L₂ i)).uniformContinuous
        |>.comp_tendstoUniformlyOn (F.tendstoUniformlyOn hU hT hD (basis i :: f))
    have hsum : ∀ (g : Fin d → ℝ → Point d × Point d → (Point d × Point d →L[ℝ] Value m))
        (G : Fin d → Point d × Point d → (Point d × Point d →L[ℝ] Value m)),
        (∀ i, TendstoUniformlyOn (g i) (G i) atTop (U ×ˢ univ)) → ∀ s : Finset (Fin d),
        TendstoUniformlyOn (fun t q => ∑ i ∈ s, g i t q) (fun q => ∑ i ∈ s, G i q) atTop (U ×ˢ univ) := by
      intro g G hg s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a).add ih
    exact (hsum _ _ h1 Finset.univ).add (hsum _ _ h2 Finset.univ)
  · filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_mk (hUo.mem_nhds hq)] with ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨O, hO, hsub, hs⟩ := F.Ws
    have hz : (x.1, x.2 - t • ν, t) ∈ O := hsub ⟨hx.1, ht⟩
    let Λ : Point d × Point d →L[ℝ] Point d × Point d × ℝ :=
      (ContinuousLinearMap.fst ℝ (Point d) (Point d)).prod
        ((ContinuousLinearMap.snd ℝ (Point d) (Point d)).prod 0)
    have eg : (fun q : Point d × Point d => dfast f' W (q.1, q.2 - t • ν, t)) =
        fun q => dfast f' W (Λ q + (0, -(t • ν), t)) := by
      funext q
      simp [Λ, sub_eq_add_neg]
    have ex : Λ x + (0, -(t • ν), t) = (x.1, x.2 - t • ν, t) := by simp [Λ, sub_eq_add_neg]
    have hDs := dfast_contDiffOn hO hs f'
    have hdz : DifferentiableAt ℝ (dfast f' W) (x.1, x.2 - t • ν, t) :=
      (hDs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hcomp := (ex ▸ hdz.hasFDerivAt : HasFDerivAt (dfast f' W)
      (fderiv ℝ (dfast f' W) (x.1, x.2 - t • ν, t)) (Λ x + (0, -(t • ν), t))).comp x
        (Λ.hasFDerivAt.add_const _)
    change HasFDerivAt (fun q : Point d × Point d => dfast f' W (q.1, q.2 - t • ν, t)) _ x
    rw [eg]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    set G := fderiv ℝ (dfast f' W) (x.1, x.2 - t • ν, t) with hG
    have hv1 : v.1 = ∑ i, inner ℝ (e i) v.1 • basis i := by
      conv_lhs => rw [← e.sum_repr' v.1]
      simp [e, basis]
    have hv2 : v.2 = ∑ i, inner ℝ (e i) v.2 • basis i := by
      conv_lhs => rw [← e.sum_repr' v.2]
      simp [e, basis]
    have hsplit : Λ v = (∑ i, inner ℝ (e i) v.1 • ((basis i, 0, 0) : Point d × Point d × ℝ)) +
        ∑ i, inner ℝ (e i) v.2 • ((0, basis i, 0) : Point d × Point d × ℝ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa [Λ, Prod.fst_sum] using hv1
      · simpa [Λ, Prod.fst_sum, Prod.snd_sum] using hv2
      · simp [Λ, Prod.snd_sum]
    have h1 : ∀ i, G (basis i, 0, 0) =
        dfast f' (fun z => fderiv ℝ W z (basis i, 0)) (x.1, x.2 - t • ν, t) := fun i =>
      (dfast_fderiv_comm hO hs (basis i, 0) f' hz).symm
    have h2 : ∀ i, G (0, basis i, 0) =
        dfast ((basis i :: f).map fun u => ((u, 0) : Point d × ℝ)) W (x.1, x.2 - t • ν, t) := fun i =>
      (dfast_cons_eqOn hO hDs ((basis i, 0) : Point d × ℝ) hz).symm
    rw [ContinuousLinearMap.comp_apply, hsplit, map_add, map_sum, map_sum]
    simp only [map_smul, h1, h2, _root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  · filter_upwards [hUo.mem_nhds hq] with x hx
    exact (F.tendstoUniformlyOn hU hT hD f).tendsto_at hx
/-- The limits of a family are smooth, with all derivatives in the phase. -/
public theorem contDiffOn_dfast_beta {A : Coeff d m} {ν : Point d} {U : Set (Point d)} {ell : ℝ} (hd : 2 ≤ d)
    (he : Elliptic ell A) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1) (hU : IsOpen U) {T : ℝ} (hT : 0 < T)
    (hD : ∀ r, ∃ k C, Decays A ν T k r 1 C) (n : ℕ) :
    ∀ (f : List (Point d)) (h : Point d × Point d → Value m) (W : LayerField d m), Family A ν U h W →
      ContDiffOn ℝ n (dfast f (βf ν W)) (U ×ˢ univ) := by
  have hUo : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have hUo : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  induction n with
  | zero =>
    intro f h W F
    exact contDiffOn_zero.2 fun q hq => (F.hasFDerivAt_beta hd he hA hν hU hT hD f hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro f h W F
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hUo]
    refine ⟨fun q hq => (F.hasFDerivAt_beta hd he hA hν hU hT hD f hq).differentiableAt.differentiableWithinAt,
      fun h' => absurd h' (by simp), ?_⟩
    have hsmul : ∀ (L : Point d × Point d →L[ℝ] ℝ) {G : Point d × Point d → Value m},
        ContDiffOn ℝ n G (U ×ˢ univ) → ContDiffOn ℝ n (fun q => L.smulRight (G q)) (U ×ˢ univ) :=
      fun L G hG => ((ContinuousLinearMap.smulRightL ℝ (Point d × Point d) (Value m)) L).contDiff.comp_contDiffOn hG
    have key : ContDiffOn ℝ n (fun q =>
        (∑ i, (L₁ i).smulRight (dfast f (βf ν fun z => fderiv ℝ W z (basis i, 0)) q)) +
          ∑ i, (L₂ i).smulRight (dfast (basis i :: f) (βf ν W) q)) (U ×ˢ univ) := by
      refine (ContDiffOn.sum fun i _ => hsmul _ ?_).add (ContDiffOn.sum fun i _ => hsmul _ (ih _ _ _ F))
      exact ih _ _ _ (F.deriv hd he hA hν hU (basis i))
    exact key.congr fun q hq => (F.hasFDerivAt_beta hd he hA hν hU hT hD f hq).fderiv

end BoundaryLayers.LayerFirst
