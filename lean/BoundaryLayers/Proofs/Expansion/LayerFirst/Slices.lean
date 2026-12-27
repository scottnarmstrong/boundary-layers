/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Iterated directional derivatives in the second variable, and the passage from bounds of all derivatives in the
second variable, for a class of functions closed under the derivatives in the first variable, to scaled bounds of all
derivatives. Expansion paper, Lemma 6.2. -/

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated directional derivative. -/
@[expose] public def ds : List E → (E → F) → E → F
  | [], u => u
  | g :: f, u => fun x => fderiv ℝ (ds f u) x g

/-- Iterated directional derivative in the second variable. -/
@[expose] public def dfast (f : List E) (G : Point d × E → F) : Point d × E → F :=
  fun z => ds f (fun w => G (z.1, w)) z.2

public theorem ds_contDiffOn {O : Set E} (hO : IsOpen O) {u : E → F} (hu : ContDiffOn ℝ ∞ u O) (f : List E) :
    ContDiffOn ℝ ∞ (ds f u) O := by
  induction f with
  | nil => exact hu
  | cons g f ih => exact (ih.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

public theorem ds_congr {u v : E → F} {x : E} (h : u =ᶠ[𝓝 x] v) (f : List E) : ds f u =ᶠ[𝓝 x] ds f v := by
  induction f with
  | nil => exact h
  | cons g f ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [ds, hy]

public theorem ds_eq_iteratedFDeriv {O : Set E} (hO : IsOpen O) {u : E → F} (hu : ContDiffOn ℝ ∞ u O)
    (f : List E) {x : E} (hx : x ∈ O) : ds f u x = iteratedFDeriv ℝ f.length u x f.get := by
  induction f generalizing x with
  | nil => simp [ds]
  | cons g f ih =>
    have h : ds f u =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ f.length u y f.get := by
      filter_upwards [hO.mem_nhds hx] with y hy using ih hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ f.length u) x :=
      ((hu.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := f.length)
        (by exact_mod_cast le_top)).differentiableAt (by simp)
    change fderiv ℝ (ds f u) x g = iteratedFDeriv ℝ (f.length + 1) u x (g :: f).get
    rw [h.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]
    rfl

public theorem norm_ds_le {O : Set E} (hO : IsOpen O) {u : E → F} (hu : ContDiffOn ℝ ∞ u O)
    {f : List E} (hf : ∀ g ∈ f, ‖g‖ ≤ 1) {x : E} (hx : x ∈ O) :
    ‖ds f u x‖ ≤ ‖iteratedFDeriv ℝ f.length u x‖ := by
  rw [ds_eq_iteratedFDeriv hO hu f hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf _ (List.get_mem _ _)

/-! ### Joint smoothness -/

public theorem fderiv_slice {O : Set (Point d × E)} (hO : IsOpen O) {G : Point d × E → F}
    (hG : ContDiffOn ℝ ∞ G O) {z : Point d × E} (hz : z ∈ O) (g : E) :
    fderiv ℝ (fun w => G (z.1, w)) z.2 g = fderiv ℝ G z (0, g) := by
  have hd : DifferentiableAt ℝ G z := (hG.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have h := (show HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) from hd.hasFDerivAt).comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  rw [show (fun w => G (z.1, w)) = G ∘ Prod.mk z.1 from rfl, h.fderiv]
  rfl

public theorem dfast_cons_eqOn {O : Set (Point d × E)} (hO : IsOpen O) {G : Point d × E → F} {f : List E}
    (h : ContDiffOn ℝ ∞ (dfast f G) O) (g : E) :
    EqOn (dfast (g :: f) G) (fun z => fderiv ℝ (dfast f G) z (0, g)) O := by
  intro z hz
  exact fderiv_slice hO h hz g

public theorem dfast_contDiffOn {O : Set (Point d × E)} (hO : IsOpen O) {G : Point d × E → F}
    (hG : ContDiffOn ℝ ∞ G O) (f : List E) : ContDiffOn ℝ ∞ (dfast f G) O := by
  induction f with
  | nil => exact hG
  | cons g f ih =>
    exact ((ih.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const).congr (dfast_cons_eqOn hO ih g)

/-- The derivatives in the two variables commute. -/
public theorem dfast_fderiv_comm {O : Set (Point d × E)} (hO : IsOpen O) {G : Point d × E → F}
    (hG : ContDiffOn ℝ ∞ G O) (v : Point d × E) (f : List E) :
    EqOn (dfast f fun z => fderiv ℝ G z v) (fun z => fderiv ℝ (dfast f G) z v) O := by
  induction f with
  | nil => exact fun _ _ => rfl
  | cons g f ih =>
    intro z hz
    have hv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z v) O :=
      (hG.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    have hD := dfast_contDiffOn hO hG f
    have hDz : ContDiffAt ℝ ∞ (dfast f G) z := hD.contDiffAt (hO.mem_nhds hz)
    have h1 : dfast f (fun z => fderiv ℝ G z v) =ᶠ[𝓝 z] fun z => fderiv ℝ (dfast f G) z v := by
      filter_upwards [hO.mem_nhds hz] with y hy using ih hy
    have h2 : dfast (g :: f) G =ᶠ[𝓝 z] fun z => fderiv ℝ (dfast f G) z (0, g) := by
      filter_upwards [hO.mem_nhds hz] with y hy using dfast_cons_eqOn hO hD g hy
    have hdd : DifferentiableAt ℝ (fderiv ℝ (dfast f G)) z :=
      (hDz.fderiv_right (m := 1) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    have hsym : IsSymmSndFDerivAt ℝ (dfast f G) z :=
      hDz.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    rw [dfast_cons_eqOn hO (dfast_contDiffOn hO hv f) g hz]
    change fderiv ℝ (dfast f fun z => fderiv ℝ G z v) z (0, g) = fderiv ℝ (dfast (g :: f) G) z v
    rw [h1.fderiv_eq, h2.fderiv_eq, fderiv_clm_apply hdd (differentiableAt_const _),
      fderiv_clm_apply hdd (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact hsym.eq _ _

/-! ### Scaled bounds of all derivatives -/

/-- A class of functions, closed under `lam` times the derivatives in the first variable at the cost of one level, whose
derivatives in the second variable are bounded, has scaled bounds of all derivatives. -/
public theorem jetBound_of_class [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (R : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (S : Set (Point d × E)) (B : Point d × E → ℝ)
    (P : ℕ → (Point d × E → F) → Prop),
    (∀ n G, P (n + 1) G → P n G) →
    (∀ n G (l : Fin d), P (n + 1) G → P n fun z => fderiv ℝ G z (lam • basis l, 0)) →
    (∀ n G, P n G → SmoothNear S G) →
    (∀ n G, P n G → ∀ f : List E, (∀ g ∈ f, g ∈ range b) → f.length ≤ R → ∀ z ∈ S, ‖dfast f G z‖ ≤ B z) →
    ∀ G, P R G → JetBound (slowScale d E lam) R S (fun z => C * B z) G := by
  let bs : Module.Basis (Fin d ⊕ ι) ℝ (Point d × E) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod b
  let c := JetBound.basisConstant bs
  have hc : 1 ≤ c := JetBound.one_le_basisConstant bs
  refine ⟨c ^ R, pow_pos (zero_lt_one.trans_le hc) _, fun lam S B P hmono hslow hsm hfast G hG => ?_⟩
  have key : ∀ r (f : List E), (∀ g ∈ f, g ∈ range b) → f.length + r ≤ R → ∀ G, P r G →
      JetBound (slowScale d E lam) r S (fun z => c ^ r * B z) (dfast f G) := by
    intro r
    induction r with
    | zero =>
      intro f hf hlen G hG
      rw [JetBound.zero_order_iff]
      intro z hz
      simpa using hfast 0 G hG f hf (by omega) z hz
    | succ r ih =>
      intro f hf hlen G hG
      obtain ⟨O, hO, hSO, hGO⟩ := hsm _ _ hG
      have hD := dfast_contDiffOn hO hGO f
      have sD : SmoothNear S (dfast f G) := ⟨O, hO, hSO, hD⟩
      have hB : ∀ z ∈ S, 0 ≤ B z := fun z hz => (norm_nonneg _).trans (hfast _ _ hG f hf (by omega) z hz)
      have hmul : ∀ z ∈ S, c ^ r * B z ≤ c ^ r * B z := fun _ _ => le_rfl
      have h0 : JetBound (slowScale d E lam) 0 S (fun z => c ^ r * B z) (dfast f G) := by
        rw [JetBound.zero_order_iff]
        intro z hz
        exact (hfast _ _ hG f hf (by omega) z hz).trans
          (le_mul_of_one_le_left (hB z hz) (one_le_pow₀ hc))
      have h := JetBound.succ_of_fderiv (L := slowScale d E lam) (r := r) bs h0 (fun l => ?_) sD
      · refine h.mono fun z _ => le_of_eq ?_
        rw [pow_succ]
        ring
      rcases l with l | l
      · have e : slowScale d E lam (bs (Sum.inl l)) = (lam • basis l, 0) := by
          simp [bs, slowScale, basis]
        rw [e]
        refine (ih f hf (by omega) _ (hslow _ _ l hG)).congr_near fun z hz => ?_
        filter_upwards [hO.mem_nhds (hSO hz)] with y hy
        exact (dfast_fderiv_comm hO hGO (lam • basis l, 0) f hy).symm
      · have e : slowScale d E lam (bs (Sum.inr l)) = (0, b l) := by
          simp [bs, slowScale]
        rw [e]
        have hf' : ∀ g ∈ b l :: f, g ∈ range b := by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact mem_range_self l
          · exact hf g hg
        refine (ih (b l :: f) hf' (by simp only [List.length_cons]; omega) G (hmono _ _ hG)).congr_near
          fun z hz => ?_
        filter_upwards [hO.mem_nhds (hSO hz)] with y hy
        exact (dfast_cons_eqOn hO hD (b l) hy).symm
  exact key R [] (by simp) (by simp) G hG

end BoundaryLayers.LayerFirst
