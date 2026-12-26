/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Iteration
public import BoundaryLayers.Statements.Lip.UniformInputs
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The all-scale patch estimate, PROOF §2.3 and SLN L9576–9671. -/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def patchSize (S : Set (Point d)) (r : ℝ) (v : Field d m) (f : Value m) : ℝ :=
  r ^ (-(1 + (d : ℝ) / 2)) * normLp 2 (volume.restrict S) v + r * ‖f‖

private theorem patchSize_nonneg {S : Set (Point d)} {r : ℝ} (hr : 0 < r)
    (v : Field d m) (f : Value m) : 0 ≤ patchSize S r v f := by
  unfold patchSize
  exact add_nonneg (mul_nonneg (by positivity) lpNorm_nonneg) (by positivity)

private theorem gradVec_norm_le (u : Field d m) (y : Point d) :
    ‖gradVec u y‖ ≤ Real.sqrt (Fintype.card (Fin d × Fin m) : ℝ) * ‖fderiv ℝ u y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (fderiv ℝ u y)),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d × Fin m, ‖fderiv ℝ u y‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖derivCoord i.1 u y i.2‖ ≤ _
      calc
        _ ≤ ‖derivCoord i.1 u y‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖fderiv ℝ u y‖ * ‖basis i.1‖ := (fderiv ℝ u y).le_opNorm _
        _ = _ := by simp [basis]
    _ = _ := by simp [nsmul_eq_mul]

/-- SLN L9614–9648. At radii up to three periods, the scaled coefficient jets
are bounded uniformly. Constant subtraction preserves the flux. -/
private theorem microscopicPatch (hrescale : LipCoefficientRescale.Stmt)
    (hlocal : LocalSmoothEstimate.Stmt) (Ω : Domain d) (hd : 2 ≤ d)
    (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ L > 0, ∀ (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (b ε : ℝ) (f : Value m) (u : Field d m),
        p ∈ closure D → LipRadius D b → 0 < ε → b ≤ 3 * ε →
        ConstantPatch bc D n p b (oscillating A ε) f u →
        ∀ c : Value m, (bc = .dirichlet → c = 0) →
        ∀ y ∈ lipCap (closure D) p (b / 2),
          ‖gradVec u y‖ ≤ L * patchSize (lipCap D p b) b (fun x => u x - c) f := by
  let k := 1 + d + 5
  obtain ⟨L, hL, hl⟩ := hlocal (m := m) Ω 1 hd ell (3 ^ k * M) hell (by positivity)
  let N := Real.sqrt (Fintype.card (Fin d × Fin m) : ℝ)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨(N + 1) * L, by positivity, ?_⟩
  intro A hE hA hbound D n hD bc p b ε f u hp hb hε hbε hu c hc y hy
  let v : Field d m := fun x => u x - c
  have hder (x : Point d) : fderiv ℝ v x = fderiv ℝ u x := fderiv_sub_const _
  have hflux (i : Fin d) : flux (oscillating A ε) v i = flux (oscillating A ε) u i := by
    funext x
    simp only [flux, derivCoord, hder]
  have hv : SmoothNear (closure (lipCap D p b)) v := by
    obtain ⟨U, hU, hsub, hs⟩ := hu.1
    exact ⟨U, hU, hsub, hs.sub contDiffOn_const⟩
  have hveq : EqOn (ellipticOp (oscillating A ε) v) (fun _ => f) (lipCap D p b) := by
    intro x hx
    simpa only [ellipticOp, hflux] using hu.2.1 hx
  have hvbc : HasBoundaryCondition bc (frontier D ∩ ball p b) n (oscillating A ε) v 0 := by
    cases bc with
    | conormal => simpa only [HasBoundaryCondition, conormal, hflux] using hu.2.2
    | dirichlet =>
      have hvu : v = u := by ext x; simp [v, hc rfl]
      rw [hvu]
      exact hu.2.2
  have hs : SmoothCoeffNear (closure D ∩ ball p b) (oscillating A ε) := by
    intro i j α β
    refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
    exact ((hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)).contDiffOn
  have hk : k ≤ 2 * d + 6 := by dsimp [k]; omega
  have hB : ScaledCoeffBound k b (closure D ∩ ball p b) (3 ^ k * M) (oscillating A ε) := by
    have hjets := hrescale k M A hM hA
      (fun l hl x hx i j α β => hbound l (hl.trans hk) x hx i j α β) ε b hε hb.1
    have hmax : max 1 (b / ε) ≤ 3 :=
      max_le (by norm_num) ((div_le_iff₀ hε).2 hbε)
    intro i j α β l hl x _
    exact (hjets i j α β l hl x (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax _) hM)
  have hconst (a : Value m) : SmoothPatch D p b (fun _ => a) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hjet (a : Value m) :
      ScaledDerivBound k b (closure D ∩ ball p b) ‖a‖ (fun _ => a) := by
    intro j _ x _
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have hz : ScaledDerivBound k b (closure D ∩ ball p b) 0 (0 : Field d m) := by
    simpa only [norm_zero, Pi.zero_def] using hjet 0
  have hb' : b ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a :=
    hb.2.imp_left (fun h => h.trans (by norm_num))
  have hpoint := (hl D n hD bc p b (oscillating A ε) (fun _ => f) 0 v ‖f‖ 0
    hp hb.1 hb' ⟨hell, fun x => hE.2 (ε⁻¹ • x)⟩ (norm_nonneg _) le_rfl hs hB
    hv (hconst f) (hconst 0) (hjet f) hz hveq hvbc).2
      1 le_rfl y hy
  have hderiv : ‖fderiv ℝ u y‖ ≤ L * patchSize (lipCap D p b) b v f := by
    have hpoint' : b * ‖fderiv ℝ u y‖ ≤ L *
        (b ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D p b)) v + b ^ 2 * ‖f‖) := by
      cases bc <;> simpa only [lipCap, pow_one, norm_iteratedFDeriv_one, hder, mul_zero, add_zero]
        using hpoint
    apply le_of_mul_le_mul_left _ hb.1
    refine hpoint'.trans_eq ?_
    unfold patchSize
    have hpow : b ^ (-(d : ℝ) / 2) = b * b ^ (-(1 + (d : ℝ) / 2)) := by
      calc
        _ = b ^ (1 + -(1 + (d : ℝ) / 2)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hb.1, Real.rpow_one]
    rw [hpow]
    ring
  calc
    _ ≤ N * ‖fderiv ℝ u y‖ := gradVec_norm_le u y
    _ ≤ N * (L * patchSize (lipCap D p b) b v f) := mul_le_mul_of_nonneg_left hderiv hN
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL.le)
        (patchSize_nonneg hb.1 v f)

private theorem normLp_subset {F : Type*} [NormedAddCommGroup F]
    {S T : Set (Point d)} {v : Point d → F} (hST : S ⊆ T)
    (hv : MemLp v 2 (volume.restrict T)) :
    normLp 2 (volume.restrict S) v ≤ normLp 2 (volume.restrict T) v := by
  have h := ENNReal.toReal_mono hv.eLpNorm_ne_top
    (eLpNorm_mono_measure v (Measure.restrict_mono hST (μ := volume) le_rfl) (p := 2))
  simpa [normLp, exponent, toReal_eLpNorm] using h

private theorem radiusPower_le {r s a e : ℝ}
    (hs : 0 < s) (hr : 0 < r) (he : 0 ≤ e) (hrs : r ≤ a * s) :
    s ^ (-e) ≤ a ^ e * r ^ (-e) := by
  calc
    s ^ (-e) = (r / s) ^ e * r ^ (-e) := by
      rw [Real.div_rpow hr.le hs.le, Real.rpow_neg hs.le, Real.rpow_neg hr.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hs).2 hrs) he) (by positivity)

private theorem patchSize_subset {S T : Set (Point d)} {r s a : ℝ}
    {v : Field d m} {f : Value m} (hST : S ⊆ T) (hv : MemLp v 2 (volume.restrict T))
    (hs : 0 < s) (hsr : s ≤ r) (ha : 1 ≤ a) (hrs : r ≤ a * s) :
    patchSize S s v f ≤ a ^ (1 + (d : ℝ) / 2) * patchSize T r v f := by
  let e := 1 + (d : ℝ) / 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hpow := radiusPower_le hs (hs.trans_le hsr) he hrs
  have h1 : 1 ≤ a ^ e := by simpa using Real.rpow_le_rpow zero_le_one ha he
  change s ^ (-e) * normLp 2 (volume.restrict S) v + s * ‖f‖ ≤
    a ^ e * (r ^ (-e) * normLp 2 (volume.restrict T) v + r * ‖f‖)
  rw [mul_add, ← mul_assoc]
  apply add_le_add
  · exact mul_le_mul hpow (normLp_subset hST hv) lpNorm_nonneg
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ha) _)
        (Real.rpow_nonneg (hs.trans_le hsr).le _))
  · calc
      _ ≤ r * ‖f‖ := mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (hs.trans_le hsr).le (norm_nonneg _)) h1

/-- A centered oscillation bound also covers a stop at the initial radius. -/
private theorem centeredSize (hosc : LipCenteredOscillation.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ K ≥ 1, ∀ (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (r t ε : ℝ) (f : Value m) (u : Field d m),
        LipRadius D r → LipCenter bc D p r → 0 < ε → 0 < t → t ≤ r →
        (ε ≤ t ∨ t = r) → ConstantPatch bc D n p r (oscillating A ε) f u →
        ∀ c : Value m, (bc = .dirichlet → c = 0) →
          MemLp (fun x => u x - c) 2 (volume.restrict (lipCap D p r)) →
          ∃ c' : Value m, (bc = .dirichlet → c' = 0) ∧
            MemLp (fun x => u x - c') 2 (volume.restrict (lipCap D p t)) ∧
            patchSize (lipCap D p t) t (fun x => u x - c') f ≤
              K * patchSize (lipCap D p r) r (fun x => u x - c) f := by
  obtain ⟨C, hC, hosc⟩ := hosc Ω hd m ell M hell hM
  refine ⟨C + 1, by linarith, ?_⟩
  intro A hE hA hM' D n hD bc p r t ε f u hr hp hε ht htr hstop hu c hc hmem
  rcases hstop with hεt | rfl
  · obtain ⟨_, c', hc', hfit⟩ := hosc A hE hA hM' D n hD bc p r t ε f u
      hr hp hε hεt htr hu c hc
    refine ⟨c', hc', by simpa [exponent] using hfit.1, ?_⟩
    let e := 1 + (d : ℝ) / 2
    let P := patchSize (lipCap D p r) r (fun x => u x - c) f
    have hfit' : normLp 2 (volume.restrict (lipCap D p t)) (fun x => u x - c') ≤
        C * t ^ e * P := by
      simpa only [P, patchSize, e, show -1 - (d : ℝ) / 2 = -(1 + (d : ℝ) / 2) by ring]
        using hfit.2
    change t ^ (-e) * normLp 2 (volume.restrict (lipCap D p t)) (fun x => u x - c') +
      t * ‖f‖ ≤ (C + 1) * P
    have hcancel : t ^ (-e) * (C * t ^ e * P) = C * P := by
      rw [show t ^ (-e) * (C * t ^ e * P) = C * P * (t ^ (-e) * t ^ e) by ring,
        ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]
    have hsource : t * ‖f‖ ≤ P := by
      change t * ‖f‖ ≤ r ^ (-e) * normLp 2 (volume.restrict (lipCap D p r))
        (fun x => u x - c) + r * ‖f‖
      exact (mul_le_mul_of_nonneg_right htr (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hr.1.le _) lpNorm_nonneg))
    calc
      _ ≤ t ^ (-e) * (C * t ^ e * P) + P :=
        add_le_add (mul_le_mul_of_nonneg_left hfit' (by positivity)) hsource
      _ = _ := by rw [hcancel]; ring
  · exact ⟨c, hc, hmem, le_mul_of_one_le_left (patchSize_nonneg hr.1 _ _) (by linarith)⟩

private theorem smallerRadius {D : Set (Point d)} {r s : ℝ}
    (hr : LipRadius D r) (hs : 0 < s) (hsr : s ≤ r) : LipRadius D s :=
  ⟨hs, hr.2.imp_left hsr.trans⟩

private theorem smallerPatch {D : Set (Point d)} {n : Point d → Point d}
    {A : Coeff d m} {bc : BoundaryCondition} {p q : Point d} {r s : ℝ}
    {f : Value m} {u : Field d m} (hu : ConstantPatch bc D n p r A f u)
    (hball : ball q s ⊆ ball p r) : ConstantPatch bc D n q s A f u := by
  have hcap : lipCap D q s ⊆ lipCap D p r := inter_subset_inter_right _ hball
  obtain ⟨⟨U, hU, hsub, hs⟩, heq, hbc⟩ := hu
  refine ⟨⟨U, hU, (closure_mono hcap).trans hsub, hs⟩, heq.mono hcap, ?_⟩
  cases bc with
  | dirichlet => exact hbc.mono (inter_subset_inter_right _ hball)
  | conormal => exact fun x hx => hbc x ⟨hx.1, hball hx.2⟩

private theorem fullSpacePatch {D : Set (Point d)} {n : Point d → Point d}
    {A : Coeff d m} {bc : BoundaryCondition} {p q : Point d} {r s : ℝ}
    {f : Value m} {u : Field d m} (hu : ConstantPatch bc D n p r A f u)
    (hball : ball q s ⊆ lipCap D p r) :
    ConstantPatch .conormal univ 0 q s A f u := by
  obtain ⟨⟨U, hU, hsub, hs⟩, heq, _⟩ := hu
  have hcap : lipCap univ q s ⊆ lipCap D p r := inter_subset_right.trans hball
  exact ⟨⟨U, hU, (closure_mono hcap).trans hsub, hs⟩, heq.mono hcap,
    fun x hx => by simp at hx⟩

private theorem nearbyFrontier {D : Set (Point d)} {y : Point d} {s : ℝ}
    (hD : IsOpen D) (hy : y ∈ closure D) (hs : 0 < s) (hball : ¬ ball y s ⊆ D) :
    ∃ q ∈ frontier D, dist y q < s ∧ ball y (dist y q) ⊆ D := by
  by_cases h : y ∈ D
  · have hne : D ≠ univ := by rintro rfl; exact hball (subset_univ _)
    obtain ⟨q, hq, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist h hne
    obtain ⟨z, hz, hzd⟩ := not_subset.mp hball
    refine ⟨q, hq, ?_, heq ▸ ball_infDist_compl_subset⟩
    exact (heq ▸ infDist_le_dist_of_mem hzd).trans_lt (by simpa [dist_comm] using hz)
  · exact ⟨y, by simpa only [frontier, hD.interior_eq, mem_sdiff] using And.intro hy h, by simpa,
      by simp⟩

/-- An interior ball can be treated as a conormal full-space patch. -/
private theorem interiorPatchEstimate (hosc : LipCenteredOscillation.Stmt)
    (hrescale : LipCoefficientRescale.Stmt) (hlocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ I > 0, ∀ (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (y : Point d) (s ε : ℝ) (f : Value m) (u : Field d m),
        0 < s → 0 < ε → ConstantPatch .conormal univ 0 y s (oscillating A ε) f u →
        ∀ c : Value m, MemLp (fun x => u x - c) 2 (volume.restrict (ball y s)) →
          ‖gradVec u y‖ ≤ I * patchSize (ball y s) s (fun x => u x - c) f := by
  obtain ⟨K, hK, hcenter⟩ := centeredSize (m := m) hosc Ω hd ell M hell hM
  obtain ⟨L, hL, hmicro⟩ := microscopicPatch (m := m) hrescale hlocal Ω hd ell M hell hM
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨L * K, by positivity, ?_⟩
  intro A hE hA hbound y s ε f u hs hε hu c hc
  let t := min ε s
  have ht : 0 < t := lt_min hε hs
  have hts : t ≤ s := min_le_right ..
  have hstop : ε ≤ t ∨ t = s := by
    rcases le_total ε s with h | h
    · exact .inl (by simp [t, min_eq_left h])
    · exact .inr (min_eq_right h)
  have hclass : InDomainClass Ω univ 0 := .inr (.inr rfl)
  have hradius : LipRadius (univ : Set (Point d)) s := ⟨hs, .inr (.inl rfl)⟩
  have hcentered : LipCenter .conormal univ y s := .inr ⟨rfl, subset_univ _⟩
  obtain ⟨c', hc', _, hfit⟩ := hcenter A hE hA hbound univ 0 hclass .conormal y s t ε f u
    hradius hcentered hε ht hts hstop hu c (by intro h; cases h)
    (by simpa only [lipCap, univ_inter] using hc)
  have hy : y ∈ lipCap (closure (univ : Set (Point d))) y (t / 2) :=
    ⟨subset_closure (mem_univ _), mem_ball_self (by positivity)⟩
  have hpoint := hmicro A hE hA hbound univ 0 hclass .conormal y t ε f u
    (subset_closure (mem_univ _)) (smallerRadius hradius ht hts) hε
    (by linarith [min_le_left ε s]) (smallerPatch hu (ball_subset_ball hts)) c' hc' y hy
  simpa only [lipCap, univ_inter, mul_assoc] using
    hpoint.trans (mul_le_mul_of_nonneg_left hfit hL.le)

/-- SLN L9664–9669. The boundary stop is at three times the depth or at
the microscopic radius, capped by the starting radius. -/
private theorem boundaryPatchEstimate (hosc : LipCenteredOscillation.Stmt)
    (hrescale : LipCoefficientRescale.Stmt) (hlocal : LocalSmoothEstimate.Stmt)
    (Ω Ωball : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (q : Point d) (s ε : ℝ) (f : Value m) (u : Field d m),
        q ∈ frontier D → LipRadius D s → 0 < ε →
        ConstantPatch bc D n q s (oscillating A ε) f u →
        ∀ c : Value m, (bc = .dirichlet → c = 0) →
        MemLp (fun x => u x - c) 2 (volume.restrict (lipCap D q s)) →
        ∀ y ∈ closure D, dist y q < s / 4 → ball y (dist y q) ⊆ D →
          ‖gradVec u y‖ ≤ B * patchSize (lipCap D q s) s (fun x => u x - c) f := by
  obtain ⟨K, hK, hcenter⟩ := centeredSize (m := m) hosc Ω hd ell M hell hM
  obtain ⟨L, hL, hmicro⟩ := microscopicPatch (m := m) hrescale hlocal Ω hd ell M hell hM
  obtain ⟨I, hI, hinterior⟩ := interiorPatchEstimate (m := m)
    hosc hrescale hlocal Ωball hd ell M hell hM
  let R := (3 : ℝ) ^ (1 + (d : ℝ) / 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(L + I * R) * K, by positivity, ?_⟩
  intro A hE hA hbound D n hD bc q s ε f u hq hs hε hu c hc hmem y hy hyq hball
  let h := dist y q
  let t := min s (max ε (3 * h))
  have hhn : 0 ≤ h := dist_nonneg
  have ht : 0 < t := lt_min hs.1 (hε.trans_le (le_max_left ..))
  have hts : t ≤ s := min_le_left ..
  have hstop : ε ≤ t ∨ t = s := by
    rcases le_total ε s with hεs | hsε
    · exact .inl (le_min hεs (le_max_left ..))
    · exact .inr (min_eq_left (hsε.trans (le_max_left ..)))
  obtain ⟨c', hc', hm', hfit⟩ := hcenter A hE hA hbound D n hD bc q s t ε f u
    hs (.inl hq) hε ht hts hstop hu c hc hmem
  have hut := smallerPatch hu (ball_subset_ball hts)
  have hstep : ‖gradVec u y‖ ≤ (L + I * R) *
      patchSize (lipCap D q t) t (fun x => u x - c') f := by
    have hsize := patchSize_nonneg ht (fun x => u x - c') f (S := lipCap D q t)
    by_cases hh : h ≤ ε
    · have htε : t ≤ 3 * ε := (min_le_right ..).trans (max_le (by linarith) (by linarith))
      have hyt : y ∈ lipCap (closure D) q (t / 2) := by
        refine ⟨hy, mem_ball.2 ?_⟩
        change h < t / 2
        by_cases h0 : h = 0
        · rw [h0]; positivity
        have hpos : 0 < h := lt_of_le_of_ne hhn (Ne.symm h0)
        have hnear : h < s / 4 := hyq
        have hh' : 2 * h < t :=
          lt_min (by linarith [hs.1]) ((by linarith : 2 * h < 3 * h).trans_le (le_max_right ..))
        linarith
      have hp := hmicro A hE hA hbound D n hD bc q t ε f u (frontier_subset_closure hq)
        (smallerRadius hs ht hts) hε htε hut c' hc' y hyt
      exact hp.trans (mul_le_mul_of_nonneg_right (by linarith [mul_pos hI hR]) hsize)
    · have hpos : 0 < h := hε.trans (lt_of_not_ge hh)
      have ht' : t = 3 * h := by
        have hnear : h < s / 4 := hyq
        exact (min_eq_right (max_le (by linarith [lt_of_not_ge hh]) (by linarith [hs.1]))).trans
          (max_eq_right (by linarith [lt_of_not_ge hh]))
      have hsub : ball y h ⊆ lipCap D q t := by
        refine subset_inter hball (ball_subset_ball' ?_)
        change h + h ≤ t
        rw [ht']; linarith
      have hmem' := hm'.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hgrad := hinterior A hE hA hbound y h ε f u hpos hε
        (fullSpacePatch hut hsub) c' hmem'
      have hcompare := patchSize_subset hsub hm' hpos (by linarith) (by norm_num : (1 : ℝ) ≤ 3)
        ht'.le (f := f)
      have hgrad' := hgrad.trans (mul_le_mul_of_nonneg_left hcompare hI.le)
      rw [← mul_assoc] at hgrad'
      exact hgrad'.trans (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) hsize)
  exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfit (by positivity))

private theorem capShiftMemLp {D : Set (Point d)} {p : Point d} {r : ℝ}
    {u : Field d m} (hu : SmoothNear (closure (lipCap D p r)) u) (c : Value m) :
    MemLp (fun x => u x - c) 2 (volume.restrict (lipCap D p r)) := by
  let S := lipCap D p r
  have hS : IsCompact (closure S) :=
    (isBounded_ball.subset (inter_subset_right : S ⊆ ball p r)).isCompact_closure
  obtain ⟨U, _, hU, hcont⟩ := hu
  have hv : ContinuousOn (fun x => u x - c) (closure S) :=
    (hcont.continuousOn.mono hU).sub continuousOn_const
  have h₁ := hv.integrableOn_compact (μ := volume) hS
  have h₂ := (hv.norm.pow 2).integrableOn_compact (μ := volume) hS
  exact ((memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).2 h₂).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

/-- PROOF §2.3 and SLN L9576–9671. Recenter inside the original cap, then
combine the centered oscillation and microscopic estimates. -/
public theorem LipPatchLipschitz.of_inputs (hosc : LipCenteredOscillation.Stmt)
    (hrescale : LipCoefficientRescale.Stmt) (hlocal : LocalSmoothEstimate.Stmt) :
    LipPatchLipschitz.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨Ωball, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨I, hI, hinterior⟩ := interiorPatchEstimate (m := m)
    hosc hrescale hlocal Ωball hd ell M hell hM
  obtain ⟨B, hB, hboundary⟩ := boundaryPatchEstimate (m := m)
    hosc hrescale hlocal Ω Ωball hd ell M hell hM
  obtain ⟨P, hP, hmean⟩ := ConvexMeanPoincare.proof hd
  obtain ⟨Z, hZ, hzero⟩ := CapZeroPoincare.proof hd
  let e := 1 + (d : ℝ) / 2
  let W := (16 : ℝ) ^ e
  let G := 1 + 2 * P + Z
  let J := I + B
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hW : 1 ≤ W := by simpa [W] using Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 16) he
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hG : 1 ≤ G := by dsimp [G]; linarith
  have hG' : 0 < G := zero_lt_one.trans_le hG
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J * (W * G), by positivity, ?_⟩
  intro A hE hA hbound D n hD bc p r ε f u hp hr hε hu
  let S := lipCap D p r
  have hr0 := hr.1
  obtain ⟨hopen, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hD
  have hmeanCap (D' : Set (Point d)) (n' : Point d → Point d) (hD' : InDomainClass Ω D' n')
      (q : Point d) (hq : q ∈ closure D') (s : ℝ) (hs : 0 < s)
      (hsmooth : SmoothNear (closure (lipCap D' q s)) u) :=
    by
      obtain ⟨ho, _, hconv, _⟩ := DomainClassBasic.proof Ω D' n' hd hD'
      have hcap : (lipCap D' q s).Nonempty := by
        obtain ⟨z, hz, hzs⟩ := Metric.mem_closure_iff.1 hq s hs
        exact ⟨z, hz, mem_ball.2 (by simpa only [dist_comm] using hzs)⟩
      have hdiam : ∀ x ∈ lipCap D' q s, ∀ y ∈ lipCap D' q s, dist x y ≤ 2 * s := by
        intro x hx y hy
        have hx' := mem_ball.1 hx.2
        have hy' := mem_ball.1 hy.2
        linarith [dist_triangle_right x y q]
      exact hmean (lipCap D' q s) (2 * s) (ho.inter isOpen_ball) hcap
        (hconv.inter (convex_ball _ _)) (by positivity) hdiam u hsmooth
  have hgrad := (hmeanCap D n hD p hp r hr.1 hu.1).2.1
  have pointBounds (y : Point d) (hy : y ∈ lipCap (closure D) p (r / 2)) :
      (‖gradVec u y‖ ≤ J * (W * G) *
        (r ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict S) (gradVec u) + r * ‖f‖)) ∧
      (∀ c : Value m, LipShift bc D p r c →
        ‖gradVec u y‖ ≤ J * (W * G) * patchSize S r (fun x => u x - c) f) := by
    have transfer (D' : Set (Point d)) (n' : Point d → Point d) (hD' : InDomainClass Ω D' n')
        (bc' : BoundaryCondition) (q : Point d) (s : ℝ) (hs : 0 < s) (hsr : s ≤ r)
        (hrs : r ≤ 16 * s) (hsub : lipCap D' q s ⊆ S) (hq : q ∈ closure D')
        (hdir : bc' = .dirichlet →
          q ∈ frontier D' ∧ bc = .dirichlet ∧ ¬ ball p r ⊆ D)
        (hu' : ConstantPatch bc' D' n' q s (oscillating A ε) f u)
        (hwork : ∀ c : Value m, (bc' = .dirichlet → c = 0) →
          MemLp (fun x => u x - c) 2 (volume.restrict (lipCap D' q s)) →
          ‖gradVec u y‖ ≤ J * patchSize (lipCap D' q s) s (fun x => u x - c) f) :
        (‖gradVec u y‖ ≤ J * (W * G) *
          (r ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict S) (gradVec u) + r * ‖f‖)) ∧
        (∀ c : Value m, LipShift bc D p r c →
          ‖gradVec u y‖ ≤ J * (W * G) * patchSize S r (fun x => u x - c) f) := by
      let T := lipCap D' q s
      have hLpScale : ∃ c : Value m, (bc' = .dirichlet → c = 0) ∧
          MemLp (fun x => u x - c) 2 (volume.restrict T) ∧
          normLp 2 (volume.restrict T) (fun x => u x - c) ≤
            G * s * normLp 2 (volume.restrict T) (gradVec u) := by
        cases bc' with
        | dirichlet =>
          have hz := (hzero Ω D' n' hD' q (hdir rfl).1 s hs u hu'.1 hu'.2.2).2
          refine ⟨0, fun _ => rfl, ?_, ?_⟩
          · simpa [T, lipCap, exponent] using hz.1
          · simp only [sub_zero]
            exact hz.2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp [G]; linarith) hs.le) lpNorm_nonneg)
        | conormal =>
          have hm := (hmeanCap D' n' hD' q hq s hs hu'.1).2.2
          refine ⟨volumeMean T u, ?_, ?_, ?_⟩
          · intro h
            cases h
          · simpa [T, exponent] using hm.1
          · refine hm.2.trans ?_
            rw [show P * (2 * s) = (2 * P) * s by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp [G]; linarith) hs.le) lpNorm_nonneg
      obtain ⟨c₀, hc₀, hm₀, hnorm⟩ := hLpScale
      have hsmall : normLp 2 (volume.restrict T) (fun x => u x - c₀) ≤
          G * r * normLp 2 (volume.restrict S) (gradVec u) :=
        hnorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsr hG'.le)
          (normLp_subset hsub hgrad) lpNorm_nonneg (by positivity))
      have hpower : s ^ (-e) ≤ W * r ^ (-e) := radiusPower_le hs hr.1 he hrs
      have hrpow : r ^ (-e) * r = r ^ (-(d : ℝ) / 2) := by
        calc
          _ = r ^ (-e) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hr.1]; congr 1; dsimp [e]; ring
      have hval := hwork c₀ hc₀ hm₀
      constructor
      · rw [mul_assoc J]
        refine hval.trans (mul_le_mul_of_nonneg_left ?_ hJ.le)
        change s ^ (-e) * normLp 2 (volume.restrict T) (fun x => u x - c₀) + s * ‖f‖ ≤ _
        rw [mul_add, ← hrpow]
        apply add_le_add
        · calc
            _ ≤ (W * r ^ (-e)) * (G * r * normLp 2 (volume.restrict S) (gradVec u)) :=
              mul_le_mul hpower hsmall lpNorm_nonneg (by positivity)
            _ = _ := by ring
        · calc
            _ ≤ r * ‖f‖ := mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
            _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hW hG)
      · intro c hc
        have hcv : bc' = .dirichlet → c = 0 := fun h => hc (hdir h).2.1 (hdir h).2.2
        have hmem := capShiftMemLp hu.1 c
        have hm : MemLp (fun x => u x - c) 2 (volume.restrict T) :=
          hmem.mono_measure (Measure.restrict_mono hsub le_rfl)
        have hcmp := patchSize_subset hsub hmem hs hsr (by norm_num : (1 : ℝ) ≤ 16) hrs (f := f)
        have hpoint := (hwork c hcv hm).trans (mul_le_mul_of_nonneg_left hcmp hJ.le)
        rw [← mul_assoc] at hpoint
        exact hpoint.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hW'.le hG) hJ.le)
          (patchSize_nonneg hr.1 _ _))
    by_cases hball : ball y (r / 16) ⊆ D
    · let s := r / 16
      have hs : 0 < s := by dsimp [s]; positivity
      have hsy : ball y s ⊆ ball p r := ball_subset_ball' (by
        have hy' := mem_ball.1 hy.2
        dsimp [s]
        linarith [hr.1])
      have hsub : lipCap univ y s ⊆ S := inter_subset_right.trans (subset_inter hball hsy)
      have hu' := fullSpacePatch hu (subset_inter hball hsy)
      refine transfer univ 0 (.inr (.inr rfl)) .conormal y s hs (by dsimp [s]; linarith [hr.1])
        (by dsimp [s]; linarith) hsub (subset_closure (mem_univ _)) (by intro h; cases h)
        hu' ?_
      intro c _ hc
      have hpoint := hinterior A hE hA hbound y s ε f u hs hε hu' c
        (by simpa only [lipCap, univ_inter] using hc)
      rw [← univ_inter (ball y s)] at hpoint
      exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith)
        (patchSize_nonneg hs _ _))
    · obtain ⟨q, hq, hyq, hinner⟩ := nearbyFrontier hopen hy.1 (by positivity : 0 < r / 16) hball
      let s := r / 4
      have hs : 0 < s := by dsimp [s]; positivity
      have hsr : s ≤ r := by dsimp [s]; linarith [hr.1]
      have hqyp : dist q p ≤ dist y q + dist y p := by rw [dist_comm y q]; exact dist_triangle _ _ _
      have hsy : ball q s ⊆ ball p r := ball_subset_ball' (by
        have hy' := mem_ball.1 hy.2
        dsimp [s]
        linarith [hr.1])
      have hu' := smallerPatch hu hsy
      refine transfer D n hD bc q s hs hsr (by dsimp [s]; linarith [hr.1])
        (inter_subset_inter_right _ hsy) (frontier_subset_closure hq) ?_ hu' ?_
      · refine fun h => ⟨hq, h, ?_⟩
        intro hin
        have hqp : q ∈ ball p r := hsy (mem_ball_self hs)
        have hn : q ∉ D := ((mem_sdiff q).1 (by simpa only [frontier, hopen.interior_eq] using hq :
          q ∈ closure D \ D)).2
        exact hn (hin hqp)
      · intro c hc hmem
        exact (hboundary A hE hA hbound D n hD bc q s ε f u hq
          (smallerRadius hr hs hsr) hε hu' c hc hmem y hy.1
          (by dsimp [s]; linarith) hinner).trans
          (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (patchSize_nonneg hs _ _))
  refine ⟨hgrad, fun y hy => (pointBounds y hy).1, fun c hc => ⟨capShiftMemLp hu.1 c, ?_⟩⟩
  intro y hy
  simpa only [patchSize, show -(1 + (d : ℝ) / 2) = -1 - (d : ℝ) / 2 by ring]
    using (pointBounds y hy).2 c hc

end BoundaryLayers
