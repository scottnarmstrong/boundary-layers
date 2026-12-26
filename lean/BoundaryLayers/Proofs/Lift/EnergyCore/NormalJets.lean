/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import Mathlib.Data.Set.Finite.List
import all BoundaryLayers.Proofs.Lift.EnergyCore.NormalEquations

/-! Mixed distributional jets with the finite-order budget, SZ16 L983–1011. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private abbrev Word (d : ℕ) := List (Option (Fin d))

private def scalarWord (w : Word d) (a : PhaseScalar d) : PhaseScalar d :=
  match w with
  | [] => a
  | i :: w => scalarDeriv (liftAxis i) (scalarWord w a)

private def depthCount (w : Word d) : ℕ := w.count none

private theorem depthCount_append (u v : Word d) : depthCount (u ++ v) = depthCount u + depthCount v := by
  simp [depthCount]

private theorem distWord_append (u v : Word d) (U : CylinderDist d) :
    distWord (u ++ v) U = distWord u (distWord v U) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, distWord, ih]

private theorem scalarWord_append (u v : Word d) (a : PhaseScalar d) :
    scalarWord (u ++ v) a = scalarWord u (scalarWord v a) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, scalarWord, ih]

private def distWordL (w : Word d) : CylinderDist d →ₗ[ℝ] CylinderDist d :=
  match w with
  | [] => LinearMap.id
  | i :: w => (distDerivL (liftAxis i)).comp (distWordL w)

private theorem distWordL_apply (w : Word d) (u : CylinderDist d) :
    distWordL w u = distWord w u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [distWordL, LinearMap.comp_apply, distWord, ih]; rfl

private theorem distWord_add (w : Word d) (u v : CylinderDist d) :
    distWord w (u + v) = distWord w u + distWord w v := by
  simp only [← distWordL_apply, map_add]

private theorem distWord_sub (w : Word d) (u v : CylinderDist d) :
    distWord w (u - v) = distWord w u - distWord w v := by
  simp only [← distWordL_apply, map_sub]

private theorem distWord_sum {ι : Type*} (w : Word d) (s : Finset ι) (u : ι → CylinderDist d) :
    distWord w (∑ i ∈ s, u i) = ∑ i ∈ s, distWord w (u i) := by
  simp only [← distWordL_apply, map_sum]

private theorem distWord_perm {w v : Word d} (h : w.Perm v) (u : CylinderDist d) :
    distWord w u = distWord v u := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [distWord, ih]
  | swap i j w => exact distDeriv_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem scalarWord_product_rep (w : Word d) (a : PhaseScalar d) (u : CylinderDist d)
    {M B : ℝ} (hM : 0 ≤ M) (_hB : 0 ≤ B)
    (ha : ∀ v : Word d, v.length ≤ w.length → ∀ z, ‖(scalarWord v a).val z‖ ≤ M)
    (hu : ∀ v : Word d, v.length ≤ w.length → depthCount v ≤ depthCount w →
      Rep (distWord v u) B) :
    Rep (distWord w (a • u)) ((2 : ℝ) ^ w.length * (M * B)) := by
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    have h := rep_mul (hu [] (by simp) (by simp)) hM a (ha [] (by simp))
    simpa only [List.length_nil, pow_zero, one_mul, distWord] using h
  | append_singleton w i ih =>
    have h₁ : Rep (distWord w (scalarDeriv (liftAxis i) a • u)) (2 ^ w.length * (M * B)) :=
      ih _ _ (fun v hv z => by
        have hs := ha (v ++ [i]) (by simp; omega) z
        rwa [scalarWord_append] at hs)
      (fun v hv hd => hu v (by simp; omega) (by rw [depthCount_append]; omega))
    have h₂ : Rep (distWord w (a • distDeriv (liftAxis i) u)) (2 ^ w.length * (M * B)) :=
      ih _ _ (fun v hv z => ha v (by simp; omega) z) (fun v hv hd => by
        have he := hu (v ++ [i]) (by simp; omega) (by rw [depthCount_append, depthCount_append]; omega)
        rwa [distWord_append] at he)
    rw [distWord_append]
    change Rep (distWord w (distDeriv (liftAxis i) (a • u))) _
    have he : distDeriv (liftAxis i) (a • u) =
        scalarDeriv (liftAxis i) a • u + a • distDeriv (liftAxis i) u := distDeriv_mul _ _ _
    rw [he, distWord_add]
    have h := rep_add h₁ h₂
    convert h using 1
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

private theorem scalarWord_comm_rep (w : Word d) (a : PhaseScalar d) (u : CylinderDist d)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : ∀ v : Word d, v.length ≤ w.length → ∀ z, ‖(scalarWord v a).val z‖ ≤ M)
    (hu : ∀ v : Word d, v.length < w.length → depthCount v ≤ depthCount w →
      Rep (distWord v u) B) :
    Rep (distWord w (a • u) - a • distWord w u) ((2 : ℝ) ^ w.length * (M * B)) := by
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    simp only [distWord, sub_self]
    exact rep_mono ⟨0, lpDist_zero, norm_zero.le⟩ (by positivity)
  | append_singleton w i ih =>
    have h₁ := scalarWord_product_rep w (scalarDeriv (liftAxis i) a) u hM hB
      (fun v hv z => by
        have hs := ha (v ++ [i]) (by simp; omega) z
        rwa [scalarWord_append] at hs)
      (fun v hv hd => hu v (by simp; omega) (by rw [depthCount_append]; omega))
    have h₂ := ih a (distDeriv (liftAxis i) u)
      (fun v hv z => ha v (by simp; omega) z) (fun v hv hd => by
        have he := hu (v ++ [i]) (by simp; omega) (by rw [depthCount_append, depthCount_append]; omega)
        rwa [distWord_append] at he)
    rw [distWord_append, distWord_append]
    change Rep (distWord w (distDeriv (liftAxis i) (a • u)) -
      a • distWord w (distDeriv (liftAxis i) u)) _
    have he : distDeriv (liftAxis i) (a • u) =
        scalarDeriv (liftAxis i) a • u + a • distDeriv (liftAxis i) u := distDeriv_mul _ _ _
    rw [he, distWord_add, add_sub_assoc]
    have h := rep_add h₁ h₂
    convert h using 1
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

private theorem matrixWord_product_rep (w : Word d)
    (C : (Fin d × Fin m) → (Fin d × Fin m) → PhaseScalar d)
    (U : Fin d × Fin m → CylinderDist d)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : ∀ p q (v : Word d), v.length ≤ w.length → ∀ z, ‖(scalarWord v (C p q)).val z‖ ≤ M)
    (hu : ∀ p (v : Word d), v.length ≤ w.length → depthCount v ≤ depthCount w →
      Rep (distWord v (U p)) B) (p : Fin d × Fin m) :
    Rep (distWord w (matrixActDist C U p))
      (((d : ℝ) * m) * (2 ^ w.length * (M * B))) := by
  simp only [matrixActDist, distWord_sum]
  have h := rep_sum Finset.univ (fun q => distWord w (C p q • U q))
    (fun _ => 2 ^ w.length * (M * B)) (fun q _ =>
      scalarWord_product_rep w (C p q) (U q) hM hB (ha p q) (hu q))
  simpa [Fintype.card_prod] using h

private theorem matrixWord_comm_rep (w : Word d)
    (C : (Fin d × Fin m) → (Fin d × Fin m) → PhaseScalar d)
    (U : Fin d × Fin m → CylinderDist d)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : ∀ p q (v : Word d), v.length ≤ w.length → ∀ z, ‖(scalarWord v (C p q)).val z‖ ≤ M)
    (hu : ∀ p (v : Word d), v.length < w.length → depthCount v ≤ depthCount w →
      Rep (distWord v (U p)) B) (p : Fin d × Fin m) :
    Rep (distWord w (matrixActDist C U p) - matrixActDist C (fun q => distWord w (U q)) p)
      (((d : ℝ) * m) * (2 ^ w.length * (M * B))) := by
  simp only [matrixActDist, distWord_sum, ← Finset.sum_sub_distrib]
  have h := rep_sum Finset.univ (fun q => distWord w (C p q • U q) - C p q • distWord w (U q))
    (fun _ => 2 ^ w.length * (M * B)) (fun q _ =>
      scalarWord_comm_rep w (C p q) (U q) hM hB (ha p q) (hu q))
  simpa [Fintype.card_prod] using h

private theorem scalarWord_eval (w : Word d) (a : PhaseScalar d) :
    (scalarWord w a).val = liftDerivs w a.val := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (fun z => fderiv ℝ (scalarWord w a).val z (liftAxis i)) =
      (fun z => fderiv ℝ (liftDerivs w a.val) z (liftAxis i))
    rw [ih]

private theorem global_word_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : ContDiff ℝ ∞ f) (w : Word d) (x : Cyl d) :
    liftDerivs w f x = iteratedFDeriv ℝ w.length f x (fun j => liftAxis w[j]) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f) := hf.iteratedFDeriv_right (by simp)
    have he := (hs.differentiable (by simp) x).iteratedFDeriv_succ_apply_left'
      (m := fun j : Fin (w.length + 1) => liftAxis (i :: w)[j])
    have ht : (Fin.tail fun j : Fin (w.length + 1) => liftAxis (i :: w)[j]) =
        fun j : Fin w.length => liftAxis w[j] := by funext j; rfl
    rw [ht] at he
    have hf' : liftDerivs w f = fun x => iteratedFDeriv ℝ w.length f x (fun j => liftAxis w[j]) := funext ih
    change fderiv ℝ (liftDerivs w f) x (liftAxis i) = _
    rw [hf']
    exact he.symm

private theorem entryScalar_budget {A : Coeff d m} (hs : SmoothCoefficients A)
    {r : ℕ} {M : ℝ} (hb : CoefficientBound r M A) (n : Point d) (hn : ‖n‖ = 1)
    (p q : Fin d × Fin m) (w : Word d) (hw : w.length ≤ r) (z : Cyl d) :
    ‖(scalarWord w (entryScalar A hs n p q)).val z‖ ≤ M := by
  let L : Cyl d →L[ℝ] Point d :=
    ContinuousLinearMap.fst ℝ (Point d) ℝ - (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight n
  let f := fun y => A y p.1 q.1 p.2 q.2
  have hf : ContDiff ℝ ∞ f := hs.2 p.1 q.1 p.2 q.2
  have hL (i : Option (Fin d)) : ‖L (liftAxis i)‖ = 1 := by
    cases i with
    | none =>
      change ‖(0 : Point d) - (1 : ℝ) • n‖ = 1
      simpa using hn
    | some i =>
      change ‖basis i - (0 : ℝ) • n‖ = 1
      simp [basis, PiLp.norm_single]
  rw [scalarWord_eval, global_word_eval (entryScalar A hs n p q).property.1]
  change ‖iteratedFDeriv ℝ w.length (f ∘ L) z (fun j => liftAxis w[j])‖ ≤ M
  rw [L.iteratedFDeriv_comp_right hf z (by simp)]
  change ‖iteratedFDeriv ℝ w.length f (L z) (fun j => L (liftAxis w[j]))‖ ≤ M
  have h := (iteratedFDeriv ℝ w.length f (L z)).le_opNorm (fun j => L (liftAxis w[j]))
  exact (by simpa only [hL, Finset.prod_const_one, mul_one] using h :
    ‖iteratedFDeriv ℝ w.length f (L z) (fun j => L (liftAxis w[j]))‖ ≤
      ‖iteratedFDeriv ℝ w.length f (L z)‖).trans
    (entryJet_bound hs hb hw (L z) p.1 q.1 p.2 q.2)

private theorem smoothNear_derive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : SmoothNear (cylinder d) f) (v : Cyl d) :
    SmoothNear (cylinder d) (fun z => fderiv ℝ f z v) := by
  obtain ⟨U, hU, hc, h⟩ := hf
  exact ⟨U, hU, hc, (h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

private theorem periodic_derive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun x => f (x,t))) (v : Cyl d) :
    ∀ t ≥ 0, Periodic (fun x => fderiv ℝ f (x,t) v) := by
  obtain ⟨U, hU, hc, hs⟩ := hf
  intro t ht x k
  have he : EqOn (fun z : Cyl d => f (z + (lattice k, 0))) f (cylinder d) := by
    intro z hz
    change f (z.1 + lattice k, z.2 + 0) = f z
    rw [add_zero]
    exact hp z.2 hz z.1 k
  have huniq : UniqueDiffOn ℝ (cylinder d) := by
    rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext z; simp [cylinder]]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have h1 : DifferentiableAt ℝ (fun z : Cyl d => f (z + (lattice k, 0))) (x,t) := by
    have h2 := (hs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hc
      (show (x,t) + (lattice k,0) ∈ cylinder d from by simpa [cylinder] using ht)))
    exact h2.comp (x,t) (differentiableAt_id.add_const _)
  have h2 := (hs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds
    (hc (show (x,t) ∈ cylinder d from ht)))
  have hfd := fderivWithin_congr (𝕜 := ℝ) he (he (show (x,t) ∈ cylinder d from ht))
  rw [h1.fderivWithin (huniq _ ht), h2.fderivWithin (huniq _ ht), fderiv_comp_add_right] at hfd
  exact congrArg (fun L : Cyl d →L[ℝ] E => L v) (by simpa only [Prod.mk_add_mk, add_zero] using hfd)

private theorem fluxWord_smooth {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : Word d) (j : Fin d) :
    SmoothNear (cylinder d) (liftDerivs w (G j)) ∧
      ∀ t ≥ 0, Periodic (fun x => liftDerivs w (G j) (x,t)) := by
  induction w with
  | nil => exact ⟨(hG j).1, (hG j).2.1⟩
  | cons i w ih => exact ⟨smoothNear_derive ih.1 _, periodic_derive ih.1 ih.2 _⟩

private theorem fluxWord_coord {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : Word d) (p : Fin d × Fin m) :
    SmoothNear (cylinder d) (fun z => liftDerivs w (G p.1) z p.2) ∧
      ∀ t ≥ 0, Periodic (fun x => liftDerivs w (G p.1) (x,t) p.2) := by
  obtain ⟨⟨U, hU, hc, h⟩, hp⟩ := fluxWord_smooth hG w p.1
  exact ⟨⟨U, hU, hc, (PiLp.proj 2 (fun _ : Fin m => ℝ) p.2 : Value m →L[ℝ] ℝ).contDiff.comp_contDiffOn h⟩,
    fun t ht x k => congrArg (fun y : Value m => y p.2) (hp t ht x k)⟩

private theorem fluxWord_pair {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (w : Word d) (h : MemLp (liftDerivs w (liftStack G)) 2 (cylinderMeasure d))
    (p : Fin d × Fin m) (f : Test d) :
    fluxDist (h.toLp _) p f = ∫ z, liftDerivs w (G p.1) z p.2 * f.val z ∂cylinderMeasure d := by
  rw [fluxDist_apply]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp, ae_depthInterior d] with z hz ht
  rw [hz, word_stack hG w ht]
  rfl

private theorem fluxWord_dist {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (hG0 : MemLp (liftStack G) 2 (cylinderMeasure d)) (w : Word d)
    (h : MemLp (liftDerivs w (liftStack G)) 2 (cylinderMeasure d)) (p : Fin d × Fin m) :
    distWord w (fluxDist (hG0.toLp _) p) = fluxDist (h.toLp _) p := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨hw, _⟩ := fluxWord_bound hG w w.length le_rfl
    have he := ih hw
    change distDeriv (liftAxis i) (distWord w (fluxDist (hG0.toLp _) p)) = _
    rw [he]
    ext f
    change -fluxDist (hw.toLp _) p (testDeriv (liftAxis i) f) = fluxDist (h.toLp _) p f
    rw [fluxWord_pair hG, fluxWord_pair hG]
    obtain ⟨hs, hp⟩ := fluxWord_coord hG w p
    rw [← smoothScalar_ibp hs hp (liftAxis i) f]
    apply integral_congr_ae
    filter_upwards [ae_depthInterior d] with z hz
    have hs' : SmoothNear (cylinder d) (liftDerivs w (G p.1)) :=
      (fluxWord_smooth hG w p.1).1
    obtain ⟨U, hU, hc, hU'⟩ := hs'
    have hd := (hU'.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hc (show 0 ≤ z.2 from (show 0 < z.2 from hz).le)))
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) p.2
    change fderiv ℝ (L ∘ liftDerivs w (G p.1)) z (liftAxis i) * f.val z =
      fderiv ℝ (liftDerivs w (G p.1)) z (liftAxis i) p.2 * f.val z
    rw [(L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl

private theorem forcing_rep {G : Fin d → LiftFunction d m} (hG : LiftFluxData G)
    (hG0 : MemLp (liftStack G) 2 (cylinderMeasure d)) {r : ℕ}
    (w : Word d) (hw : w.length ≤ r) (p : Fin d × Fin m) :
    Rep (distWord w (fluxDist (hG0.toLp _) p)) ((m : ℝ) * liftFluxJet G r) := by
  obtain ⟨h, hb⟩ := fluxWord_bound hG w r hw
  rw [fluxWord_dist hG hG0 w h p]
  exact ⟨coordLp p (h.toLp _), rfl, (coordLp_norm _ _).trans hb⟩

private theorem phase_rep {W : LiftLp d m} {J : List (Fin d) → LiftLp d m}
    (hJ : J [] = W) (hstep : ∀ w i, LiftWeakStep (some i) (J w) (J (i :: w)))
    {r : ℕ} {B : ℝ} (hbound : ∀ w, w.length ≤ r → ‖J w‖ ≤ B)
    (w : Word d) (hw : w.length ≤ r) (hd : depthCount w = 0) (p : Fin d × Fin m) :
    Rep (distWord w (fluxDist W p)) B := by
  have he (l : List (Fin d)) : distWord (l.map some) (fluxDist W p) = fluxDist (J l) p := by
    induction l with
    | nil => rw [hJ]; rfl
    | cons i l ih =>
      change distDeriv (liftAxis (some i)) (distWord (l.map some) (fluxDist W p)) = _
      rw [ih, weakStep_fluxDist _ (hstep l i) p]
  have hmap : ∃ l : List (Fin d), l.map some = w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons i w ih =>
      cases i with
      | none => simp [depthCount] at hd
      | some j =>
        have hd' : depthCount w = 0 := by simpa [depthCount] using hd
        obtain ⟨l, hl⟩ := ih (by simp at hw; omega) hd'
        exact ⟨j :: l, by simp [hl]⟩
  obtain ⟨l, rfl⟩ := hmap
  rw [he]
  exact ⟨coordLp p (J l), rfl, (coordLp_norm _ _).trans (hbound l (by simpa using hw))⟩

private theorem depthCount_le_length (w : Word d) : depthCount w ≤ w.length := by
  exact List.count_le_length

private def jetRank (r : ℕ) (w : Word d) : ℕ := w.length * (r + 1) + depthCount w

private theorem rank_lower_length {r : ℕ} {u w : Word d} (hu : u.length ≤ r)
    (h : u.length < w.length) : jetRank r u < jetRank r w := by
  have hd := depthCount_le_length u
  have h₁ : (u.length + 1) * (r + 1) ≤ w.length * (r + 1) :=
    Nat.mul_le_mul_right _ h
  unfold jetRank
  rw [Nat.add_mul, one_mul] at h₁
  omega

private theorem rank_lower_depth {r : ℕ} {u w : Word d} (h : u.length ≤ w.length)
    (hd : depthCount u < depthCount w) : jetRank r u < jetRank r w := by
  unfold jetRank
  have h₁ := Nat.mul_le_mul_right (r + 1) h
  omega

private def depthFactor (d m r : ℕ) (ℓ M : ℝ) : ℝ :=
  let c := (d : ℝ) * m * (2 ^ r * M)
  let e := (d : ℝ) * (2 * (d : ℝ) * (c + 1)) + (d : ℝ) + (d : ℝ) * c
  1 + 2 * (d : ℝ) * d + (m : ℝ) * (ℓ⁻¹ *
    (e + (d : ℝ) * (((d : ℝ) * m) * (M * (2 * (d : ℝ) * d)))))

private theorem depthFactor_ge_one {d m r : ℕ} {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M) :
    1 ≤ depthFactor d m r ℓ M := by
  unfold depthFactor
  dsimp
  apply le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (d : ℝ) * d))
  exact le_add_of_nonneg_right (by positivity)

private theorem normalDist_sub (n : Point d) (U V : Fin d × Fin m → CylinderDist d) (α : Fin m) :
    normalDist n (U - V) α = normalDist n U α - normalDist n V α := by
  simp only [normalDist, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem normalDist_deriv (n : Point d) (v : Cyl d) (U : Fin d × Fin m → CylinderDist d)
    (α : Fin m) :
    distDeriv v (normalDist n U α) = normalDist n (fun p => distDeriv v (U p)) α := by
  simp only [normalDist, distDeriv_sum, distDeriv_smul]

/-- The next mixed jet uses only jets of lower total order or equal total order
with fewer depth derivatives.  The coefficient bound stays at the target order. -/
private theorem depthStep_rep {A : Coeff d m} {ℓ M : ℝ} (hs : SmoothCoefficients A)
    (he : Elliptic ℓ A) (hM : 0 ≤ M) {r : ℕ} (hb : CoefficientBound r M A)
    (n : Point d) (hn : ‖n‖ = 1)
    (U F : Fin d × Fin m → CylinderDist d) (hcurl : CurlEq n U)
    (hdiv : DivEq n (matrixActDist (entryScalar A hs n) U - F))
    (w : Word d) (hw : (none :: w).length ≤ r) {P : ℝ} (hP : 0 ≤ P)
    (hprev : ∀ p (v : Word d), v.length ≤ r → jetRank r v < jetRank r (none :: w) →
      Rep (distWord v (U p)) P)
    (hF : ∀ p (v : Word d), v.length ≤ r → Rep (distWord v (F p)) P) :
    ∀ p, Rep (distWord (none :: w) (U p)) (depthFactor d m r ℓ M * P) := by
  let C := entryScalar A hs n
  let Q := matrixActDist C U - F
  let U₁ := fun p => distWord w (U p)
  let target : Word d := none :: w
  let c := (d : ℝ) * m * (2 ^ r * M)
  let e := (d : ℝ) * (2 * (d : ℝ) * (c + 1)) + (d : ℝ) + (d : ℝ) * c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he₀ : 0 ≤ e * P := by dsimp [e]; positivity
  have hcoeff (v : Word d) (hv : v.length ≤ r) (p q : Fin d × Fin m) (z : Cyl d) :
      ‖(scalarWord v (C p q)).val z‖ ≤ M := entryScalar_budget hs hb n hn p q v hv z
  have hpow (v : Word d) (hv : v.length ≤ r) :
      ((d : ℝ) * m) * (2 ^ v.length * (M * P)) ≤ c * P := by
    calc
      _ ≤ ((d : ℝ) * m) * (2 ^ r * (M * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv) (mul_nonneg hM hP)) (by positivity)
      _ = c * P := by dsimp [c]; ring
  have hphase_rank (i : Fin d) : (some i :: w).length ≤ r ∧
      jetRank r (some i :: w) < jetRank r target := by
    refine ⟨hw, rank_lower_depth (by simp [target]) ?_⟩
    simp [target, depthCount]
  have hdepth (i : Fin d) (p : Fin d × Fin m) :
      Rep (distDeriv (liftAxis (some i)) (U₁ p)) P :=
    hprev p (some i :: w) (hphase_rank i).1 (hphase_rank i).2
  have hQphase (i : Fin d) (p : Fin d × Fin m) :
      Rep (distDeriv (liftAxis (some i)) (distWord w (Q p))) ((c + 1) * P) := by
    let v := some i :: w
    have hv := (hphase_rank i).1
    have h1 := matrixWord_product_rep v C U hM hP
      (fun p q a ha z => hcoeff a (ha.trans hv) p q z)
      (fun p a ha hd => hprev p a (ha.trans hv) (rank_lower_depth
        (ha.trans (by simp [v])) (hd.trans_lt (by simp [v,depthCount])))) p
    have h2 := rep_sub (rep_mono h1 (hpow v hv)) (hF p v hv)
    change Rep (distWord v (Q p)) _
    change Rep (distWord v (matrixActDist C U p - F p)) _
    rw [distWord_sub]
    convert h2 using 1
    ring
  have hQnormal (α : Fin m) : Rep (normalDist n (fun p => distWord target (Q p)) α)
      ((d : ℝ) * (2 * (d : ℝ) * ((c + 1) * P))) := by
    -- Rewrite the normal contraction of the new jet using the interior equation.
    have hv' : normalDist n (fun p => distWord target (Q p)) α =
        ∑ i, distDeriv (projAxis n i) (distWord w (Q (i,α))) := by
      change normalDist n (fun p => distDeriv (depthAxis d) (distWord w (Q p))) α = _
      rw [← normalDist_deriv]
      exact div_depth n (distWord_div n hdiv w) α
    rw [hv']
    have hr := rep_sum Finset.univ (fun i : Fin d => distDeriv (projAxis n i) (distWord w (Q (i,α))))
      (fun _ => (d : ℝ) * (2 * ((c + 1) * P))) (fun i _ =>
        projAxis_rep n hn i _ (by positivity) (fun j => hQphase j (i,α)))
    simpa [mul_assoc, mul_left_comm] using hr
  have hCQ (α : Fin m) : Rep (normalDist n (fun p => distWord target (matrixActDist C U p)) α)
      ((d : ℝ) * (2 * (d : ℝ) * ((c + 1) * P)) + (d : ℝ) * P) := by
    have hf := normalDist_rep n hn (fun p => distWord target (F p)) hP
      (fun p => hF p target hw) α
    have h := rep_add (hQnormal α) hf
    have heq : (fun p => distWord target (matrixActDist C U p)) =
        (fun p => distWord target (Q p)) + fun p => distWord target (F p) := by
      funext p
      change distWord target (matrixActDist C U p) =
        distWord target (matrixActDist C U p - F p) + distWord target (F p)
      rw [distWord_sub, sub_add_cancel]
    rw [heq, normalDist_add]
    exact h
  let E := fun p => distWord target (matrixActDist C U p) -
    matrixActDist C (fun q => distWord target (U q)) p
  have hE (p : Fin d × Fin m) : Rep (E p) (c * P) :=
    rep_mono (matrixWord_comm_rep target C U hM hP
      (fun p q v hv z => hcoeff v (hv.trans hw) p q z)
      (fun p v hv _ => hprev p v (hv.le.trans hw)
        (rank_lower_length (hv.le.trans hw) hv)) p) (hpow target hw)
  have hflux (α : Fin m) : Rep (normalDist n
      (matrixActDist C (fun p => distDeriv (depthAxis d) (U₁ p))) α) (e * P) := by
    have h := rep_sub (hCQ α) (normalDist_rep n hn E (by positivity) hE α)
    have heq : normalDist n (matrixActDist C (fun p => distDeriv (depthAxis d) (U₁ p))) α =
        normalDist n (fun p => distWord target (matrixActDist C U p)) α - normalDist n E α := by
      rw [← normalDist_sub]
      congr 1
      funext p
      change matrixActDist C (fun p => distWord target (U p)) p =
        distWord target (matrixActDist C U p) - (distWord target (matrixActDist C U p) -
          matrixActDist C (fun q => distWord target (U q)) p)
      abel
    rw [heq]
    convert h using 1
    dsimp [e]
    ring
  intro p
  have hstep := normalDepth_step hs he hM (fun k hk => hb k (hk.trans (Nat.zero_le r))) n hn
    (distWord_curl n hcurl w) hP hdepth he₀ hflux p
  refine rep_mono hstep ?_
  unfold depthFactor
  dsimp [e, c] at *
  have hℓ := he.1
  -- Multiplication by the common flux norm factors out of every term.
  ring_nf
  linarith

private theorem depthCount_zero_or_perm (w : Word d) :
    depthCount w = 0 ∨ ∃ v : Word d, w.Perm (none :: v) := by
  induction w with
  | nil => left; rfl
  | cons i w ih =>
    cases i with
    | none => exact Or.inr ⟨w, List.Perm.refl _⟩
    | some i =>
      rcases ih with h | ⟨v, hv⟩
      · left; simpa [depthCount] using h
      · exact Or.inr ⟨some i :: v, (hv.cons _).trans (List.Perm.swap _ _ _)⟩

private theorem jetRank_perm {r : ℕ} {w v : Word d} (h : w.Perm v) :
    jetRank r w = jetRank r v := by
  simp only [jetRank, h.length_eq, depthCount, h.count_eq none]

/-- Finite-order induction. A word with a depth slot is permuted to put
one depth derivative first, and every call restricts the original budget. -/
private theorem normal_all_rep {A : Coeff d m} {ℓ M B : ℝ}
    (hs : SmoothCoefficients A) (he : Elliptic ℓ A) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (n : Point d) (hn : ‖n‖ = 1) (r : ℕ) (hb : CoefficientBound r M A)
    (U F : Fin d × Fin m → CylinderDist d) (hcurl : CurlEq n U)
    (hdiv : DivEq n (matrixActDist (entryScalar A hs n) U - F)) {S : ℝ} (hS : 0 ≤ S)
    (hphase : ∀ p (v : Word d), v.length ≤ r → depthCount v = 0 → Rep (distWord v (U p)) (B * S))
    (hF : ∀ p (v : Word d), v.length ≤ r → Rep (distWord v (F p)) ((m : ℝ) * S)) :
    ∀ p (w : Word d), w.length ≤ r →
      Rep (distWord w (U p)) (((1 + B + (m : ℝ)) * depthFactor d m r ℓ M ^ jetRank r w) * S) := by
  let K := depthFactor d m r ℓ M
  let C : ℝ := 1 + B + m
  have hK : 1 ≤ K := depthFactor_ge_one he.1 hM
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCB : B ≤ C := by dsimp [C]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hCm : (m : ℝ) ≤ C := by dsimp [C]; linarith
  have hk (k : ℕ) : 1 ≤ K ^ k := one_le_pow₀ hK
  have hmain (k : ℕ) : ∀ p (w : Word d), w.length ≤ r → jetRank r w = k →
      Rep (distWord w (U p)) ((C * K ^ k) * S) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p w hw hk'
      rcases depthCount_zero_or_perm w with hz | ⟨v, hv⟩
      · exact rep_mono (hphase p w hw hz)
          (mul_le_mul_of_nonneg_right (hCB.trans (le_mul_of_one_le_right hC (hk k))) hS)
      · have hvlen : (none :: v).length ≤ r := hv.length_eq ▸ hw
        have hvr : jetRank r (none :: v) = k := (jetRank_perm hv).symm.trans hk'
        have hkpos : 0 < k := by
          rw [← hvr]
          simp [jetRank, depthCount]
        let P := (C * K ^ (k - 1)) * S
        have hP : 0 ≤ P := by dsimp [P]; positivity
        have hlower (q : Fin d × Fin m) (u : Word d) (hu : u.length ≤ r)
            (hl : jetRank r u < jetRank r (none :: v)) : Rep (distWord u (U q)) P := by
          rw [hvr] at hl
          exact rep_mono (ih (jetRank r u) hl q u hu rfl)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hK (by omega)) hC) hS)
        have hf (q : Fin d × Fin m) (u : Word d) (hu : u.length ≤ r) : Rep (distWord u (F q)) P :=
          rep_mono (hF q u hu) (mul_le_mul_of_nonneg_right
            (hCm.trans (le_mul_of_one_le_right hC (hk _))) hS)
        have h := depthStep_rep hs he hM hb n hn U F hcurl hdiv v hvlen hP hlower hf p
        rw [distWord_perm hv]
        convert h using 1
        change C * K ^ k * S = K * ((C * K ^ (k - 1)) * S)
        rw [show k = (k - 1) + 1 by omega, pow_succ]
        have ht : k - 1 + 1 - 1 = k - 1 := by omega
        rw [ht]
        ring
  exact fun p w hw => hmain (jetRank r w) p w hw rfl

private theorem jetRank_bound {r : ℕ} {w : Word d} (hw : w.length ≤ r) :
    jetRank r w ≤ r * (r + 1) + r := by
  unfold jetRank
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hw) ((depthCount_le_length w).trans hw)

private theorem liftFluxJet_nonneg (G : Fin d → LiftFunction d m) (r : ℕ) :
    0 ≤ liftFluxJet G r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg

private theorem finitePhaseBound (J : List (Fin d) → LiftLp d m) (r : ℕ) :
    ∃ B ≥ 0, ∀ w, w.length ≤ r → ‖J w‖ ≤ B := by
  have hf : Set.Finite {w : List (Fin d) | w.length ≤ r} := List.finite_length_le (Fin d) r
  obtain ⟨B, hB⟩ := (hf.image fun w => ‖J w‖).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun w hw => ?_⟩
  exact (hB (mem_image_of_mem _ hw)).trans (le_max_left _ _)

private theorem normal_rep_fixed {A : Coeff d m} {ℓ M B : ℝ}
    (hs : SmoothCoefficients A) (he : Elliptic ℓ A) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (n : Point d) (hn : ‖n‖ = 1) (r : ℕ) (hb : CoefficientBound r M A)
    {bc : BoundaryCondition} {G : Fin d → LiftFunction d m}
    (hG : LiftFluxData G) (hg : MemLp (liftStack G) 2 (cylinderMeasure d))
    {W : LiftLp d m} (hW : LiftEnergyEq bc A n (hg.toLp _) W)
    {J : List (Fin d) → LiftLp d m} (hJ : J [] = W)
    (hstep : ∀ w i, LiftWeakStep (some i) (J w) (J (i :: w)))
    (hbound : ∀ w, w.length ≤ r → ‖J w‖ ≤ B * liftFluxJet G r) :
    ∀ p (w : Word d), w.length ≤ r →
      Rep (distWord w (fluxDist W p))
        (((1 + B + (m : ℝ)) * depthFactor d m r ℓ M ^ (r * (r + 1) + r)) * liftFluxJet G r) := by
  let U := fluxDist W
  let F := fluxDist (hg.toLp (liftStack G))
  have hcurl : CurlEq n U := fun i j α => projectedCurl hW.1 i j α
  have hzero : CoefficientBound 0 M A := fun k hk => hb k (hk.trans (Nat.zero_le r))
  have hdiv : DivEq n (matrixActDist (entryScalar A hs n) U - F) := by
    rw [← coefficientDist hs hM hzero n W, ← fluxDist_sub]
    exact projectedDivergence hs hM hzero hW
  have hS := liftFluxJet_nonneg G r
  have hrep := normal_all_rep hs he hM hB n hn r hb U F hcurl hdiv hS
    (fun p v hv hd => phase_rep hJ hstep hbound v hv hd p)
    (fun p v hv => forcing_rep hG hg v hv p)
  intro p w hw
  exact rep_mono (hrep p w hw) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (depthFactor_ge_one he.1 hM) (jetRank_bound hw)) (by positivity)) hS)

/-- Assemble the L² representatives of all mixed distributional jets.  The
finite-order representatives are selected with the fixed quantitative bound. -/
private theorem mixedJet_assemble {W : LiftLp d m} {r : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hW : ‖W‖ ≤ B)
    (hAll : ∀ p (w : Word d), ∃ b, Rep (distWord w (fluxDist W p)) b)
    (hFinite : ∀ p (w : Word d), w.length ≤ r → Rep (distWord w (fluxDist W p)) B) :
    ∃ K : Word d → LiftLp d m, K [] = W ∧
      (∀ w i, LiftWeakStep i (K w) (K (i :: w))) ∧
      ∀ w, w.length ≤ r → ‖K w‖ ≤ max 1 ((d : ℝ) * m) * B := by
  classical
  have hex (w : Word d) (p : Fin d × Fin m) :
      ∃ v : ScalarLp d, lpDist v = distWord w (fluxDist W p) ∧
        (w.length ≤ r → ‖v‖ ≤ B) := by
    by_cases hw : w.length ≤ r
    · obtain ⟨v, hv, hb⟩ := hFinite p w hw
      exact ⟨v, hv, fun _ => hb⟩
    · obtain ⟨b, v, hv, _⟩ := hAll p w
      exact ⟨v, hv, fun h => (hw h).elim⟩
  choose V hV hnorm using hex
  have hy (w : Word d) : ∃ Y : LiftLp d m,
      (∀ p, fluxDist Y p = distWord w (fluxDist W p)) ∧
      (w.length ≤ r → ‖Y‖ ≤ max 1 ((d : ℝ) * m) * B) := by
    obtain ⟨Y, hY, hb⟩ := assembleFlux (V w)
    refine ⟨Y, fun p => ?_, fun hw => ?_⟩
    · change lpDist (coordLp p Y) = _
      rw [hY p, hV w p]
    · refine hb.trans ?_
      calc
        ∑ p, ‖V w p‖ ≤ ∑ _p : Fin d × Fin m, B :=
          Finset.sum_le_sum fun p _ => hnorm w p hw
        _ = ((d : ℝ) * m) * B := by simp [Fintype.card_prod]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  choose Y hY hYnorm using hy
  let K : Word d → LiftLp d m := List.rec W (fun i w _ => Y (i :: w))
  have hK (w : Word d) (p : Fin d × Fin m) : fluxDist (K w) p = distWord w (fluxDist W p) := by
    cases w with
    | nil => rfl
    | cons i w => exact hY (i :: w) p
  refine ⟨K, rfl, fun w i => weakStep_of_fluxDist i (fun p => ?_), ?_⟩
  · rw [hK w p, hK (i :: w) p]
    rfl
  · intro w hw
    cases w with
    | nil => exact hW.trans (le_mul_of_one_le_left hB (le_max_left _ _))
    | cons i w => exact hYnorm (i :: w) hw

private theorem LiftEnergyNormal_core : LiftEnergyNormal.Stmt := by
  intro d r _ m ℓ M B hℓ hM hB
  let C := (1 + B + (m : ℝ)) * depthFactor d m r ℓ M ^ (r * (r + 1) + r)
  let D := max 1 ((d : ℝ) * m)
  have hK := depthFactor_ge_one (d := d) (m := m) (r := r) hℓ hM
  have hC : 0 < C := mul_pos (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one hK) _)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  intro A he hs hb bc n hn G hG hg W hW J hJ hstep hbound
  have hS := liftFluxJet_nonneg G r
  have hFinite := normal_rep_fixed hs he hM hB n hn r hb hG hg hW hJ hstep hbound
  have hAll (p : Fin d × Fin m) (w : Word d) : ∃ b, Rep (distWord w (fluxDist W p)) b := by
    obtain ⟨M', hm', hb'⟩ := finiteCoefficient hs w.length
    obtain ⟨B', hb₀, hj⟩ := finitePhaseBound J w.length
    let S := 1 + liftFluxJet G w.length
    have hS' : 0 ≤ S := by dsimp [S]; linarith [liftFluxJet_nonneg G w.length]
    let U := fluxDist W
    let F := fluxDist (hg.toLp (liftStack G))
    have hcurl : CurlEq n U := fun i j α => projectedCurl hW.1 i j α
    have hb₀' : CoefficientBound 0 M' A := fun k hk => hb' k (hk.trans (Nat.zero_le _))
    have hdiv : DivEq n (matrixActDist (entryScalar A hs n) U - F) := by
      rw [← coefficientDist hs hm' hb₀' n W, ← fluxDist_sub]
      exact projectedDivergence hs hm' hb₀' hW
    have hphase (p : Fin d × Fin m) (v : Word d) (hv : v.length ≤ w.length)
        (hd : depthCount v = 0) : Rep (distWord v (U p)) (B' * S) :=
      phase_rep hJ hstep (fun l hl => (hj l hl).trans
        (le_mul_of_one_le_right hb₀ (by dsimp [S]; linarith [liftFluxJet_nonneg G w.length]))) v hv hd p
    have hF' (p : Fin d × Fin m) (v : Word d) (hv : v.length ≤ w.length) :
        Rep (distWord v (F p)) ((m : ℝ) * S) :=
      rep_mono (forcing_rep hG hg v hv p)
        (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith) (Nat.cast_nonneg _))
    exact ⟨_, normal_all_rep hs he hm' hb₀ n hn w.length hb' U F hcurl hdiv hS' hphase hF' p w le_rfl⟩
  have hCB : B ≤ C := by
    change B ≤ (1 + B + (m : ℝ)) * depthFactor d m r ℓ M ^ (r * (r + 1) + r)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK))
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hWb : ‖W‖ ≤ C * liftFluxJet G r := by
    rw [← hJ]
    exact (hbound [] (by simp)).trans (mul_le_mul_of_nonneg_right hCB hS)
  obtain ⟨K, hK0, hKstep, hKbound⟩ := mixedJet_assemble
    (mul_nonneg hC.le hS) hWb hAll hFinite
  refine ⟨K, hK0, hKstep, fun w hw => ?_⟩
  simpa only [D, mul_assoc] using hKbound w hw

public theorem LiftEnergyNormal.normalCore : LiftEnergyNormal.Stmt :=
  LiftEnergyNormal_core

end BoundaryLayers
