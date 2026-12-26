/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.HigherJets
public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.DifferentiatedPatch
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Higher-order induction using the recovered normal block. AKMP L997–1012,
SZ16 L985–1011. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.NormalJets

variable {q d m : ℕ}

private theorem cap_finite (D : Set (Point d)) (R : ℝ) :
    IsFiniteMeasure (volume.restrict (D ∩ Metric.ball 0 R)) :=
  isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne

private theorem weak_gradient_congr {K : Set (Point d)} {u v : Field d m} {W Z : FluxField d m}
    (h : HasWeakGradientOn K u W) (hu : u =ᵐ[volume.restrict K] v)
    (hW : W =ᵐ[volume.restrict K] Z) : HasWeakGradientOn K v Z := by
  apply weak_gradient (MemLp.ae_eq hu h.1) (MemLp.ae_eq hW h.2.1)
  intro a
  exact (weak_coord h a).congr hu (hW.mono fun x hx => congrArg (rowMap a) hx)

private theorem indicator_congr {D B : Set (Point d)} (hD : MeasurableSet D)
    (hB : MeasurableSet B) {E : Type*} [Zero E] {u v : Point d → E}
    (h : u =ᵐ[volume.restrict (D ∩ B)] v) :
    D.indicator u =ᵐ[volume.restrict B] D.indicator v := by
  have hh := (ae_restrict_iff' (hD.inter hB)).mp h
  apply (ae_restrict_iff' hB).mpr
  filter_upwards [hh] with x hx hxB
  by_cases hxD : x ∈ D
  · simp [hxD, hx ⟨hxD, hxB⟩]
  · simp [hxD]

private theorem lpBound_congr {K : Set (Point d)} {E : Type*}
    [NormedAddCommGroup E] {u v : Point d → E} {C : ℝ}
    (h : LpBound 2 (volume.restrict K) u C) (he : u =ᵐ[volume.restrict K] v) :
    LpBound 2 (volume.restrict K) v C := by
  refine ⟨MemLp.ae_eq he h.1, ?_⟩
  simpa only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae he.symm] using h.2

private theorem row_bound {μ : Measure (Point d)} {W : FluxField d m} {B : ℝ}
    (hW : LpBound 2 μ W B) (a : Fin d) : LpBound 2 μ (fluxRow W a) B := by
  have h : MemLp W 2 μ := by simpa only [exponent_two] using hW.1
  refine ⟨by simpa only [exponent_two] using row_memLp h a, ?_⟩
  apply le_trans _ hW.2
  simp only [normLp, exponent_two, ← lpNorm_norm h.aestronglyMeasurable (p := 2)]
  exact lpNorm_mono_real h.norm (fun x => rowMap_norm a (W x))

private theorem bound_restrict {U K : Set (Point d)} (hKU : K ⊆ U)
    {u : Field d m} {B : ℝ} (h : LpBound 2 (volume.restrict U) u B) :
    LpBound 2 (volume.restrict K) u B := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hKU le_rfl),
    (normLp_restrict hKU (by simpa only [exponent_two] using h.1)).trans h.2⟩

private theorem represents_restrict {U K : Set (Point d)} (hU : MeasurableSet U)
    (hKU : K ⊆ U) {u g : Field d m} {w : List (Fin d)}
    (h : Represents U u w g) : Represents K u w g := by
  intro v hv
  rw [test_pair_restrict hU hKU hv.2.2, test_pair_restrict hU hKU (hv.word w).2.2]
  exact h v ⟨hv.1, hv.2.1, hv.2.2.trans hKU⟩

private theorem rows_ae {K : Set (Point d)} {G H : FluxField d m}
    (h : ∀ i, fluxRow G i =ᵐ[volume.restrict K] fluxRow H i) : G =ᵐ[volume.restrict K] H := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  ext ⟨i, α⟩
  exact congrArg (fun z : Value m => z α) (hx i)

private theorem weak_unique {K : Set (Point d)} (hK : IsOpen K)
    [IsFiniteMeasure (volume.restrict K)] {u v g h : Field d m} {a : Fin d}
    (hu : u =ᵐ[volume.restrict K] v) (hg : MemLp g 2 (volume.restrict K))
    (hh : MemLp h 2 (volume.restrict K)) (hw : Weak K a u g) (hw' : Weak K a v h) :
    g =ᵐ[volume.restrict K] h := by
  apply pair_unique hK (hg.integrable (by norm_num)) (hh.integrable (by norm_num))
  intro φ hφ
  have h := (hw.congr hu EventuallyEq.rfl) φ hφ
  exact neg_inj.mp (h.symm.trans (hw' φ hφ))

private theorem gradient_unique {K : Set (Point d)} (hK : IsOpen K)
    [IsFiniteMeasure (volume.restrict K)] {u v : Field d m} {W Z : FluxField d m}
    (hu : u =ᵐ[volume.restrict K] v) (hW : HasWeakGradientOn K u W)
    (hZ : HasWeakGradientOn K v Z) : W =ᵐ[volume.restrict K] Z :=
  rows_ae fun i => weak_unique hK hu (row_memLp hW.2.1 i) (row_memLp hZ.2.1 i)
    (weak_coord hW i) (weak_coord hZ i)

private theorem diff_eq_forms {q m : ℕ} {flat : Bool} {R : ℝ}
    {A : Coeff (q + 1) m} {f : Field (q + 1) m}
    {G W : FluxField (q + 1) m}
    (hA : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 R) A)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ScaledCoeffBound 1 1 (flatRegion q flat ∩ Metric.ball 0 R) M A)
    (hf : MemLp f 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hG : MemLp G 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hW : MemLp W 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    {v : Field (q + 1) m} (hv : Test (Metric.ball 0 R) v)
    (he : (∫ x in flatRegion q flat ∩ Metric.ball 0 R,
      inner ℝ ((actOnGradient A W - G) x) (gradVec v x)) =
        ∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (f x) (v x)) :
    let K := flatRegion q flat ∩ Metric.ball 0 R
    Integrable (gradientPair A W (gradVec v)) (volume.restrict K) ∧
    Integrable (fun x => inner ℝ (f x) (v x)) (volume.restrict K) ∧
    Integrable (fun x => inner ℝ (G x) (gradVec v x)) (volume.restrict K) ∧
    (∫ x in K, gradientPair A W (gradVec v) x) = volumeLoad K f G v := by
  intro K
  have hK : IsOpen K := (flat_open flat).inter Metric.isOpen_ball
  have hs := (tensor_smooth hA).mono (inter_subset_inter_left _ subset_closure)
  have hC : ContDiffOn ℝ ∞ (matrixOp ∘ tensorMatrix A) K :=
    matrixOp.contDiff.comp_contDiffOn hs
  have hP : MemLp (actOnGradient A W) 2 (volume.restrict K) := by
    simpa only [Function.comp_apply, tensor_apply] using operator_memLp hK.measurableSet
      hC.continuousOn (fun x hx => matrix_norm hM fun i j =>
        (entry_bound hb hx i.1 j.1 i.2 j.2).1) hW
  have hp := pairing_integrable hP (grad_memLp hv _)
  have hg := pairing_integrable hG (grad_memLp hv _)
  refine ⟨hp, pairing_integrable hf (hv.memLp _), hg, ?_⟩
  simp only [Pi.sub_apply, inner_sub_left] at he
  rw [integral_sub hp hg] at he
  unfold gradientPair volumeLoad
  linarith only [he]


@[expose] public def TangentWord (q : ℕ) (flat : Bool) (w : List (Fin (q + 1))) : Prop :=
  ∀ a ∈ w, FlatShift q flat a

private theorem tangent_nil (flat : Bool) : TangentWord q flat [] := by simp [TangentWord]

private theorem tangent_cons {flat : Bool} {a : Fin (q + 1)} {w : List (Fin (q + 1))} :
    TangentWord q flat (a :: w) ↔ FlatShift q flat a ∧ TangentWord q flat w := by
  simp [TangentWord]

@[expose] public def JetTrace (flat : Bool) (bc : BoundaryCondition) (R : ℝ) (k : ℕ)
    (J : List (Fin (q + 1)) → Field (q + 1) m) : Prop :=
  ∀ w, w.length < k → TangentWord q flat w → bc = .dirichlet →
    HasWeakGradientOn (Metric.ball 0 R) ((flatRegion q flat).indicator (J w))
      ((flatRegion q flat).indicator (jetGradient J w))

private theorem trace_restrict {flat : Bool} {bc : BoundaryCondition} {r R : ℝ} {k : ℕ}
    {J : List (Fin (q + 1)) → Field (q + 1) m} (hr : r ≤ R)
    (h : JetTrace flat bc R k J) : JetTrace flat bc r k J :=
  fun w hw ht hbc => weakGradient_restrict Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball hr) (h w hw ht hbc)

private theorem differentiated_data {q m k : ℕ} {flat : Bool} {R M T : ℝ}
    {bc : BoundaryCondition} {A : Coeff (q + 1) m} {f u : Field (q + 1) m}
    {G W : FluxField (q + 1) m} {J Jf : List (Fin (q + 1)) → Field (q + 1) m}
    {JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m}
    (hk : 0 < k) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hA : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 R) A)
    (hb : ScaledCoeffBound k 1 (flatRegion q flat ∩ Metric.ball 0 R) M A)
    (he : PatchWeakEquation bc (flatRegion q flat) 0 R A f G u W)
    (hJ : HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) u J)
    (hJf : HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) f Jf)
    (hJG : ∀ i, HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) (fluxRow G i) (JG i))
    (hJB : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) (J w) T)
    (hfB : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) (Jf w) T)
    (hGB : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) (JG i w) T)
    (htrace : JetTrace flat bc R k J)
    (w : List (Fin (q + 1))) (hw : w.length < k) :
    let D := flatRegion q flat
    let K := D ∩ Metric.ball 0 R
    let μ := volume.restrict K
    let F := Jf w
    let H := diffLoad A J JG w
    let DW := jetGradient J w
    let DH := fun i => stack fun a => fluxRow (diffLoadDeriv A J JG w a) i
    let s : ℝ := q + 1
    let L := (matrixOp (I := Fin (q + 1) × Fin m) (J := Fin (q + 1) × Fin m)).opNorm * M
    let B := 1 + s + 2 ^ k * (L * s) + s + s * (s * (s + 2 * 2 ^ k * (L * s)))
    (∀ i, HasWeakGradientOn K (fluxRow H i) (DH i)) ∧
    normLp 2 μ F + normLp 2 μ H + normLp 2 μ DW + ∑ i, normLp 2 μ (DH i) ≤ B * T ∧
    (∀ v, Test K v → (∫ x in K, gradientPair A DW (gradVec v) x) = volumeLoad K F H v) ∧
    (TangentWord q flat w → PatchWeakEquation bc D 0 R A F H (J w) DW) := by
  intro D K μ F H DW DH s L B
  have hK : IsOpen K := (flat_open flat).inter Metric.isOpen_ball
  let _ := cap_finite D R
  have hs : SmoothCoeffNear K A := by
    intro i j α β
    obtain ⟨U, ho, hu, h⟩ := hA i j α β
    exact ⟨U, ho, (inter_subset_inter_left _ subset_closure).trans hu, h⟩
  have hW : jetGradient J [] =ᵐ[μ] W :=
    gradient_unique hK hJ.1 (hJ.2.2 [] hk) he.1
  have hf := (hfB w hw.le).2
  have hH := diffLoad_bound hK hM hT hs hb hJB hGB hw.le
  have hDW := jetGradient_bound hJB hw
  have hDH (i : Fin (q + 1)) := diffLoad_gradient hK hM hT hs hb hJ hJG hJB hGB hw i
  have hDB (a : Fin (q + 1)) := diffLoadDeriv_bound hK hM hT hs hb hJB hGB hw a
  have hB (i : Fin (q + 1)) :
      normLp 2 μ (DH i) ≤ s * (s * T + 2 * 2 ^ k * (L * (s * T))) := by
    have h := stack_memLp (fun a => by
      have hh := (row_bound (hDB a) i).1
      simpa only [exponent_two] using hh)
    apply h.2.trans
    calc
      _ ≤ ∑ _ : Fin (q + 1), (s * T + 2 * 2 ^ k * (L * (s * T))) :=
        Finset.sum_le_sum fun a _ => by
          simpa only [Nat.cast_add, Nat.cast_one, s, L] using (row_bound (hDB a) i).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, s, Nat.cast_add, Nat.cast_one]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hB i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have h1 : ScaledCoeffBound 1 1 K M A := fun i j α β l hl x hx =>
    hb i j α β l (hl.trans hk) x hx
  have hEq (v : Field (q + 1) m) (hv : EnergyTest bc D v) (hvB : tsupport v ⊆ Metric.ball 0 R)
      (hface : TangentWord q flat w ∨ tsupport v ⊆ D) :=
    differentiated_equation hM hT hA hb he hJ hJf hJG hJB hW w hw v hv hvB hface
  have hforms (v : Field (q + 1) m) (hv : EnergyTest bc D v) (hvB : tsupport v ⊆ Metric.ball 0 R)
      (hface : TangentWord q flat w ∨ tsupport v ⊆ D) := by
    have h := hEq v hv hvB hface
    rw [netFlux_eq] at h
    exact diff_eq_forms hA hM h1 (hJf.2.1 w hw.le)
      (by simpa only [exponent_two] using hH.1) (jetGradient_mem hJ hw)
      ⟨hv.1, hv.2.1, hvB⟩ h
  refine ⟨hDH, ?_, ?_, ?_⟩
  ·
    have hH' := hH.2
    have hDW' := hDW.2
    simp only [Nat.cast_add, Nat.cast_one] at hH' hDW'
    change normLp 2 μ H ≤ s * T + 2 ^ k * (L * (s * T)) at hH'
    change normLp 2 μ DW ≤ s * T at hDW'
    change normLp 2 μ F ≤ T at hf
    change ∑ i, normLp 2 μ (DH i) ≤ s * (s * (s * T + 2 * 2 ^ k * (L * (s * T)))) at hsum
    calc
      _ ≤ T + (s * T + 2 ^ k * (L * (s * T))) + s * T +
        s * (s * (s * T + 2 * 2 ^ k * (L * (s * T)))) := by linarith only [hf, hH', hDW', hsum]
      _ = _ := by dsimp [B]; ring
  · intro v hv
    exact (hforms _ ⟨hv.1, hv.2.1, fun _ => hv.2.2.trans inter_subset_left⟩
      (hv.2.2.trans inter_subset_right) (Or.inr (hv.2.2.trans inter_subset_left))).2.2.2
  · intro ht
    exact ⟨hJ.2.2 w hw, htrace w hw ht, fun v hv hvB => hforms v hv hvB (Or.inl ht)⟩


private theorem two_front {q : ℕ} (flat : Bool) (w : List (Fin (q + 1))) (hw : 2 ≤ w.length) :
    ∃ a b z, w.Perm (a :: b :: z) ∧
      (TangentWord q flat z ∨ flat = false ∧ a = Fin.last q ∧ b = Fin.last q) := by
  classical
  by_cases hf : flat = true
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
    obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_pos (by simp at hw; omega : 0 < t.length)
    exact ⟨a, b, z, List.Perm.refl _, Or.inl (fun i _ => Or.inl hf)⟩
  have hfalse := Bool.eq_false_iff.mpr hf
  let n := Fin.last q
  by_cases hn : n ∈ w
  · let t := w.erase n
    have hp : w.Perm (n :: t) := List.perm_cons_erase hn
    have ht : 0 < t.length := by have hh := hp.length_eq; simp at hh; omega
    by_cases hnt : n ∈ t
    · exact ⟨n, n, t.erase n, hp.trans ((List.perm_cons_erase hnt).cons n),
        Or.inr ⟨hfalse, rfl, rfl⟩⟩
    · obtain ⟨b, z, hz⟩ := List.exists_cons_of_length_pos ht
      have hnz : n ∉ z := fun hh => hnt (hz ▸ List.mem_cons_of_mem _ hh)
      exact ⟨n, b, z, by simpa only [hz] using hp,
        Or.inl fun i hi => Or.inr (fun h => hnz (by simpa only [n, h] using hi))⟩
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
    obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_pos (by simp at hw; omega : 0 < t.length)
    exact ⟨a, b, z, List.Perm.refl _, Or.inl (fun i hi => Or.inr fun h =>
      hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa only [n, h] using hi))))⟩

private theorem complete_words {q m : ℕ} {flat : Bool} {K : Set (Point (q + 1))}
    {u : Field (q + 1) m} {k : ℕ} {T C : ℝ} (hT : 0 ≤ T) (hC : 1 ≤ C)
    (htan : ∀ w, w.length = k → TangentWord q flat w → ∀ a b,
      ∃ g, Represents K u (a :: b :: w) g ∧ LpBound 2 (volume.restrict K) g (C * T))
    (hn : flat = false → ∀ w, w.length = k → ∀ X ≥ T,
      (∀ i j : Fin (q + 1), i ≠ Fin.last q →
        ∃ g, Represents K u (j :: i :: w) g ∧ LpBound 2 (volume.restrict K) g X) →
      ∃ g, Represents K u (Fin.last q :: Fin.last q :: w) g ∧
        LpBound 2 (volume.restrict K) g (C * X)) :
    ∀ w, w.length = k + 2 →
      ∃ g, Represents K u w g ∧ LpBound 2 (volume.restrict K) g (C ^ (k + 3) * T) := by
  classical
  let n := Fin.last q
  have hCp : 0 ≤ C := zero_le_one.trans hC
  have hbase (b : ℕ) : 1 ≤ C ^ b := one_le_pow₀ hC
  have aux (b : ℕ) : ∀ w : List (Fin (q + 1)), w.length = k + 2 → w.count n ≤ b →
      ∃ g, Represents K u w g ∧ LpBound 2 (volume.restrict K) g (C ^ (b+1) * T) := by
    induction b with
    | zero =>
      intro w hw hcount
      obtain ⟨a, b, z, hp, hz⟩ := two_front flat w (by omega)
      have hlen := hp.length_eq
      simp at hlen
      have hzlen : z.length = k := by omega
      rcases hz with hz | ⟨_, ha, hb⟩
      · obtain ⟨g, hg, hgb⟩ := htan z hzlen hz a b
        exact ⟨g, hg.perm hp.symm, by simpa using hgb⟩
      · have hc := hp.count_eq n
        simp [ha, hb, n] at hc
        change w.count (Fin.last q) ≤ 0 at hcount
        omega
    | succ b ih =>
      intro w hw hcount
      obtain ⟨a, a', z, hp, hz⟩ := two_front flat w (by omega)
      have hlen := hp.length_eq
      simp at hlen
      have hzlen : z.length = k := by omega
      rcases hz with hz | ⟨hf, ha, ha'⟩
      · obtain ⟨g, hg, hgb⟩ := htan z hzlen hz a a'
        refine ⟨g, hg.perm hp.symm, hgb.1, hgb.2.trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ hT
        simpa only [pow_one] using (pow_le_pow_right₀ hC (show 1 ≤ b + 1 + 1 by omega))
      · have hc := hp.count_eq n
        have hcn : w.count n = z.count n + 2 := by
          simpa [ha, ha', n, List.count_cons] using hc
        have hX : T ≤ C ^ (b + 1) * T := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbase (b+1)) hT
        have hprev (i j : Fin (q + 1)) (hi : i ≠ n) :
            ∃ g, Represents K u (j :: i :: z) g ∧
              LpBound 2 (volume.restrict K) g (C ^ (b + 1) * T) := by
          apply ih _ (by simp [hzlen])
          have hc' : (j :: i :: z).count n ≤ z.count n + 1 := by
            by_cases hj : j = n <;> simp [hi, hj]
          omega
        obtain ⟨g, hg, hgb⟩ := hn hf z hzlen _ hX hprev
        refine ⟨g, hg.perm (by simpa [ha, ha', n] using hp.symm), hgb.1, ?_⟩
        exact hgb.2.trans_eq (by rw [← mul_assoc, ← pow_succ'])
  intro w hw
  exact aux (k + 2) w hw (by simpa only [hw] using (List.count_le_length (a := n) (l := w)))


public theorem jet_step (hTan : FlatTangentialDerivative.Stmt)
    {q m : ℕ} (flat : Bool) (k : ℕ) (R r ell M : ℝ)
    (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C ≥ 1, ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (J Jf : List (Fin (q + 1)) → Field (q + 1) m)
      (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (T : ℝ),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 R
      let K' := D ∩ Metric.ball 0 r
      let μ := volume.restrict K
      let μ' := volume.restrict K'
      0 ≤ T → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound (k + 1) 1 K M A → PatchWeakEquation bc D 0 R A f G u W →
      HasWeakJet (k + 1) K u J → HasWeakJet (k + 1) K f Jf →
      (∀ i, HasWeakJet (k + 1) K (fluxRow G i) (JG i)) →
      (∀ w, w.length ≤ k + 1 → LpBound 2 μ (J w) T) →
      (∀ w, w.length ≤ k + 1 → LpBound 2 μ (Jf w) T) →
      (∀ i w, w.length ≤ k + 1 → LpBound 2 μ (JG i w) T) →
      JetTrace flat bc R (k + 1) J →
      ∃ J', HasWeakJet (k + 2) K' u J' ∧
        (∀ w, w.length ≤ k + 2 → LpBound 2 μ' (J' w) (C * T)) ∧
        JetTrace flat bc r (k + 2) J' := by
  classical
  obtain ⟨Ct, hCt, ht⟩ := flat_hessian hTan (q := q) (m := m) flat R r ell M hr hrR hell hM
  obtain ⟨Cn, hCn, hn⟩ := normal_interior (q := q) (m := m) r ell M hell hM
  let s : ℝ := q + 1
  let L := (matrixOp (I := Fin (q + 1) × Fin m) (J := Fin (q + 1) × Fin m)).opNorm * M
  let B : ℝ := 1 + s + 2 ^ (k+1) * (L * s) + s + s * (s * (s + 2 * 2 ^ (k+1) * (L * s)))
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin (q + 1) × Fin m) (J := Fin (q + 1) × Fin m)).opNorm_nonneg hM
  have hs : 0 < s := by dsimp [s]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := 1 + Ct * B + Cn * (B + s * s)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hCt.le hB, mul_nonneg hCn.le (add_nonneg hB (mul_nonneg hs.le hs.le))]
  refine ⟨C ^ (k + 3), one_le_pow₀ hC, ?_⟩
  intro bc A f u G W J Jf JG T D K K' μ μ' hT hEll hA hb he hJ hJf hJG hJB hfB hGB htrace
  let _ := cap_finite D r
  let _ := cap_finite D R
  have hK : IsOpen K := (flat_open flat).inter Metric.isOpen_ball
  have hK' : IsOpen K' := (flat_open flat).inter Metric.isOpen_ball
  have hsub : K' ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
  have hJ' := restrictJet hK.measurableSet hsub hJ
  have hf' := restrictJet hK.measurableSet hsub hJf
  have hG' (i : Fin (q + 1)) := restrictJet hK.measurableSet hsub (hJG i)
  have hA' : SmoothCoeffNear (closure D ∩ Metric.ball 0 r) A := by
    intro i j α β
    obtain ⟨U, ho, hu, h⟩ := hA i j α β
    exact ⟨U, ho, (inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)).trans hu, h⟩
  have hb' : ScaledCoeffBound (k+1) 1 K' M A :=
    fun i j α β l hl x hx => hb i j α β l hl x (hsub hx)
  have h1 : ScaledCoeffBound 1 1 K M A := fun i j α β l hl x hx => hb i j α β l (by omega) x hx
  have h1' : ScaledCoeffBound 1 1 K' M A := fun i j α β l hl x hx => h1 i j α β l hl x (hsub hx)
  have he' := restrictPatch (flat_open (q := q) flat).measurableSet hrR.le he
  have htrace' := trace_restrict hrR.le htrace
  have hdata (w : List (Fin (q + 1))) (hw : w.length = k) :=
    differentiated_data (by omega : 0 < k+1) hM hT hA hb he hJ hJf hJG hJB hfB hGB htrace w (by omega)
  have hdata' (w : List (Fin (q + 1))) (hw : w.length = k) :=
    differentiated_data (by omega : 0 < k+1) hM hT hA' hb' he' hJ' hf' hG'
      (fun w hw => bound_restrict hsub (hJB w hw))
      (fun w hw => bound_restrict hsub (hfB w hw))
      (fun i w hw => bound_restrict hsub (hGB i w hw)) htrace' w (by omega)
  let DG (w : List (Fin (q + 1))) (i : Fin (q + 1)) :=
    stack fun a => fluxRow (diffLoadDeriv A J JG w a) i
  have htan (w : List (Fin (q + 1))) (hw : w.length = k) (hwt : TangentWord q flat w) :
      ∃ V : Fin (q + 1) → FluxField (q + 1) m,
        (∀ a, HasWeakGradientOn K' (J (a :: w)) (V a)) ∧
        (∀ a, FlatShift q flat a → bc = .dirichlet →
          HasWeakGradientOn (Metric.ball 0 r) (D.indicator (J (a :: w))) (D.indicator (V a))) ∧
        ∀ a, normLp 2 μ' (V a) ≤ C * T := by
    obtain ⟨V, hV, hZ, hB'⟩ := ht bc A (Jf w) (J w) (diffLoad A J JG w)
      (jetGradient J w) (DG w) hEll hA h1 (hJf.2.1 w (by omega))
      (hdata w hw).1 ((hdata w hw).2.2.2 hwt)
    refine ⟨V, fun a => ?_, fun a ha hbc => ?_, fun a => ?_⟩
    · simpa only [jetGradient, row_stack] using hV a
    · simpa only [jetGradient, row_stack] using hZ a ha hbc
    · apply (hB' a).trans
      calc
        _ ≤ Ct * (B * T) := mul_le_mul_of_nonneg_left (hdata w hw).2.1 hCt.le
        _ ≤ C * T := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hT
          dsimp [C]
          nlinarith [mul_nonneg hCn.le (add_nonneg hB (mul_nonneg hs.le hs.le))]
  have htRep (w : List (Fin (q + 1))) (hw : w.length = k) (hwt : TangentWord q flat w)
      (a b : Fin (q + 1)) :
      ∃ g, Represents K' u (a :: b :: w) g ∧ LpBound 2 μ' g (C * T) := by
    obtain ⟨V, hV, _, hBV⟩ := htan w hw hwt
    exact ⟨fluxRow (V b) a,
      (HasWeakJet.represents hJ' (b :: w) (by simp [hw])).cons (weak_coord (hV b) a),
      row_bound ⟨by simpa only [exponent_two] using (hV b).2.1, hBV b⟩ a⟩
  have hnRep (hflat : flat = false) (w : List (Fin (q + 1))) (hw : w.length = k)
      (X : ℝ) (hX : T ≤ X)
      (hprev : ∀ i j : Fin (q + 1), i ≠ Fin.last q →
        ∃ g, Represents K' u (j :: i :: w) g ∧ LpBound 2 μ' g X) :
      ∃ g, Represents K' u (Fin.last q :: Fin.last q :: w) g ∧ LpBound 2 μ' g (C * X) := by
    let n := Fin.last q
    have hX' : 0 ≤ X := hT.trans hX
    let V : Fin (q + 1) → FluxField (q + 1) m :=
      fun i => if hi : i ≠ n then stack fun j => (hprev i j hi).choose else 0
    have hV (i : Fin (q + 1)) (hi : i ≠ n) :
        HasWeakGradientOn K' (J (i :: w)) (V i) ∧ normLp 2 μ' (V i) ≤ s * X := by
      have hmem j : MemLp (hprev i j hi).choose 2 μ' := by
        simpa only [exponent_two] using (hprev i j hi).choose_spec.2.1
      have hstack := stack_memLp hmem
      simp only [V, dite_eq_left hi]
      refine ⟨weak_gradient (hJ'.2.1 (i :: w) (by simp [hw])) hstack.1 (fun j => ?_), ?_⟩
      · rw [row_stack]
        exact (HasWeakJet.represents hJ' (i :: w) (by simp [hw])).successor
          (hprev i j hi).choose_spec.1
      · apply hstack.2.trans
        calc
          _ ≤ ∑ _ : Fin (q + 1), X := Finset.sum_le_sum fun j _ => (hprev i j hi).choose_spec.2.2
          _ = _ := by simp [s]
    have hnorm := hn A (Jf w) (J w) (diffLoad A J JG w) (jetGradient J w) (DG w) V hEll
      (by simpa only [← hflat] using hA') (by simpa only [← hflat] using h1')
      (by simpa only [← hflat] using hf'.2.1 w (by omega))
      (fun i => by simpa only [← hflat] using (hdata' w hw).1 i)
      (by
        have h : HasWeakGradientOn K' (J w) (jetGradient J w) := hJ'.2.2 w (by omega)
        simpa only [← hflat] using h)
      (fun v hv => by
        have hh := (hdata' w hw).2.2.1 v (by simpa only [hflat] using hv)
        simpa only [hflat] using hh)
      (fun i hi => by simpa only [← hflat, jetGradient, row_stack] using (hV i hi).1)
    rw [← hflat] at hnorm
    obtain ⟨Z, hZ, hBZ⟩ := hnorm
    have hZv : HasWeakGradientOn K' (J (n :: w)) Z := by
      simpa only [jetGradient, row_stack] using hZ
    have hsum : ∑ i ∈ Finset.univ.erase n, normLp 2 μ' (V i) ≤ s * (s * X) := by
      calc
        _ ≤ ∑ _ ∈ Finset.univ.erase n, s * X := Finset.sum_le_sum fun i hi =>
          (hV i (Finset.ne_of_mem_erase hi)).2
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hs.le hX')
          have hc := Finset.card_le_univ (Finset.univ.erase n)
          rw [Fintype.card_fin] at hc
          simpa only [Nat.cast_add, Nat.cast_one, s] using
            (show ((Finset.univ.erase n).card : ℝ) ≤ ((q+1 : ℕ) : ℝ) by exact_mod_cast hc)
    have hd := (hdata' w hw).2.1
    have hnorm' : normLp 2 μ' (Jf w) + normLp 2 μ' (jetGradient J w) +
        ∑ i, normLp 2 μ' (DG w i) + ∑ i ∈ Finset.univ.erase n, normLp 2 μ' (V i)
        ≤ (B + s*s) * X := by
      have hGnn := norm_nonnegative (μ := μ') (diffLoad A J JG w)
      have hd' : normLp 2 μ' (Jf w) + normLp 2 μ' (diffLoad A J JG w) +
        normLp 2 μ' (jetGradient J w) + ∑ i, normLp 2 μ' (DG w i) ≤ B*T := hd
      have hBX := mul_le_mul_of_nonneg_left hX hB
      rw [add_mul, mul_assoc]
      linarith only [hd', hGnn, hsum, hBX]
    have hZB : LpBound 2 μ' Z (C * X) := by
      refine ⟨by simpa only [exponent_two] using hZ.2.1, hBZ.trans ?_⟩
      calc
        _ ≤ Cn * ((B+s*s)*X) := mul_le_mul_of_nonneg_left hnorm' hCn.le
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hX'
          dsimp [C]
          nlinarith [mul_nonneg hCt.le hB]
    exact ⟨fluxRow Z n, (HasWeakJet.represents hJ' (n :: w) (by simp [hw])).cons
      (weak_coord hZv n), row_bound hZB n⟩
  have hnew := complete_words hT hC htRep hnRep
  let Jnew : List (Fin (q + 1)) → Field (q + 1) m :=
    fun w => if hw : w.length = k+2 then (hnew w hw).choose else J w
  have hsame (w : List (Fin (q + 1))) (hw : w.length ≤ k+1) : Jnew w = J w := by
    exact dite_eq_right (by omega)
  have hJN (w : List (Fin (q + 1))) (hw : w.length ≤ k+2) :
      Represents K' u w (Jnew w) ∧ LpBound 2 μ' (Jnew w) (C^(k+3)*T) := by
    by_cases hw' : w.length = k+2
    · simpa only [Jnew, dite_eq_left hw'] using (hnew w hw').choose_spec
    · have hwold : w.length ≤ k+1 := by omega
      rw [hsame w hwold]
      have h := bound_restrict hsub (hJB w hwold)
      refine ⟨HasWeakJet.represents hJ' w hwold, h.1, h.2.trans ?_⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hC (n := k+3)) hT
  refine ⟨Jnew, ?_, fun w hw => (hJN w hw).2, ?_⟩
  · exact assembleJet hK' (he'.1.1) Jnew (fun w hw => ⟨by
      simpa only [exponent_two] using (hJN w hw).2.1, (hJN w hw).1⟩)
  · intro w hw hwt hbc
    have hJnew' := assembleJet hK' (he'.1.1) Jnew (fun w hw => ⟨by
      simpa only [exponent_two] using (hJN w hw).2.1, (hJN w hw).1⟩)
    have hwold : w.length ≤ k+1 := by omega
    rw [hsame w hwold]
    by_cases hwsmall : w.length < k+1
    · have heq : jetGradient Jnew w = jetGradient J w := by
        unfold jetGradient
        congr 1
        funext i
        exact hsame _ (by simp; omega)
      rw [heq]
      exact htrace' w hwsmall hwt hbc
    · have hwlen : w.length = k+1 := by omega
      obtain ⟨a, z, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
      have hz : z.length = k := by simp at hwlen; omega
      obtain ⟨ha, hzt⟩ := tangent_cons.mp hwt
      obtain ⟨V, hV, hZ, _⟩ := htan z hz hzt
      have heq : V a =ᵐ[μ'] jetGradient Jnew (a :: z) :=
        gradient_unique hK' (.of_forall fun x => congrArg (fun f : Field (q+1) m => f x) (hsame _ hwold).symm)
          (hV a) (hJnew'.2.2 (a :: z) hw)
      exact weak_gradient_congr (hZ a ha hbc) EventuallyEq.rfl
        (indicator_congr (flat_open (q := q) flat).measurableSet Metric.isOpen_ball.measurableSet heq)


private theorem lower_jet {K : Set (Point d)} {u : Field d m}
    {J : List (Fin d) → Field d m} {j k : ℕ} (hj : j ≤ k) (h : HasWeakJet k K u J) :
    HasWeakJet j K u J :=
  ⟨h.1, fun w hw => h.2.1 w (hw.trans hj), fun w hw => h.2.2 w (hw.trans_le hj)⟩

private theorem lower_coeff {K : Set (Point d)} {A : Coeff d m} {M : ℝ} {j k : ℕ}
    (hj : j ≤ k) (h : ScaledCoeffBound k 1 K M A) : ScaledCoeffBound j 1 K M A :=
  fun i j α β a ha x hx => h i j α β a (ha.trans hj) x hx

private theorem base_one (hCacc : FlatWeakCaccioppoli.Stmt) {q m : ℕ}
    (flat : Bool) (R r ell M : ℝ) (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C ≥ 1, ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (Jf : List (Fin (q + 1)) → Field (q + 1) m)
      (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 R
      let U := D ∩ Metric.ball 0 r
      let μ := volume.restrict K
      0 ≤ N → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 2 1 K M A → HasWeakJet 1 K f Jf →
      (∀ i, HasWeakJet 1 K (fluxRow G i) (JG i)) →
      (∀ w, w.length ≤ 1 → normLp 2 μ (Jf w) + ∑ i, normLp 2 μ (JG i w) ≤ N) →
      PatchWeakEquation bc D 0 R A f G u W →
      ∃ J, HasWeakJet 1 U u J ∧
        (∀ w, w.length ≤ 1 → LpBound 2 (volume.restrict U) (J w) (C * (normLp 2 μ u + N))) ∧
        JetTrace flat bc r 1 J := by
  obtain ⟨C0, hC0, hc⟩ := hCacc (q := q) (m := m) ell M hell hM
  let C : ℝ := 1 + C0 * ((R-r)⁻¹ + (R-r) + 1)
  have hsep : 0 < R-r := sub_pos.mpr hrR
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro bc A f u G W Jf JG N D K U μ hN hEll hA hb hf hG hdata he
  have hsub : U ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
  have hfb : LpBound 2 μ (Jf []) N := by
    refine ⟨by simpa only [exponent_two] using hf.2.1 [] (by simp), ?_⟩
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonnegative (JG i []))).trans
      (hdata [] (by simp))
  have hf' := lpBound_congr hfb hf.1
  have hGmem (i : Fin (q + 1)) := (hG i).2.1 [] (by simp)
  have hstack := stack_memLp hGmem
  have hGe : stack (fun i => JG i []) =ᵐ[μ] G := by
    filter_upwards [ae_all_iff.mpr (fun i => (hG i).1)] with x hx
    ext ⟨i, α⟩
    exact congrArg (fun z : Value m => z α) (hx i)
  have hGb : LpBound 2 μ G N := by
    refine lpBound_congr ⟨by simpa only [exponent_two] using hstack.1, hstack.2.trans ?_⟩ hGe
    exact (le_add_of_nonneg_left (norm_nonnegative (Jf []))).trans (hdata [] (by simp))
  have hfmem : MemLp f 2 μ := by simpa only [exponent_two] using hf'.1
  have hGmem' : MemLp G 2 μ := by simpa only [exponent_two] using hGb.1
  obtain ⟨he', hW⟩ := hc flat bc R r A f u G W hr hrR hEll hA
    (lower_coeff (by omega : 0 ≤ 2) hb) hfmem hGmem' he
  let S := normLp 2 μ u + N
  have hS : 0 ≤ S := add_nonneg (norm_nonnegative u) hN
  have hU : normLp 2 μ u ≤ S := le_add_of_nonneg_right hN
  have hNS : N ≤ S := le_add_of_nonneg_left (norm_nonnegative u)
  have hUb : LpBound 2 (volume.restrict U) u (C * S) := by
    refine ⟨by simpa only [exponent_two] using he'.1.1, ?_⟩
    exact ((normLp_restrict hsub he.1.1).trans hU).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hS)
  have hWb : LpBound 2 (volume.restrict U) W (C * S) := by
    refine ⟨by simpa only [exponent_two] using he'.1.2.1, hW.trans ?_⟩
    calc
      _ ≤ C0 * ((R-r)⁻¹ * S + (R-r) * S + S) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hsep.le))
          (mul_le_mul_of_nonneg_left (hf'.2.trans hNS) hsep.le)) (hGb.2.trans hNS)) hC0.le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show C0 * ((R-r)⁻¹ + (R-r) + 1) ≤ C by
          dsimp [C]; linarith) hS
        convert h using 1; ring
  let J : List (Fin (q + 1)) → Field (q + 1) m := fun w => match w with
    | [] => u
    | a :: _ => fluxRow W a
  have heq : jetGradient J [] = W := by
    funext x
    ext ⟨i, α⟩
    rfl
  have hJ (w : List (Fin (q + 1))) (hw : w.length ≤ 1) :
      LpBound 2 (volume.restrict U) (J w) (C*S) := by
    cases w with
    | nil => exact hUb
    | cons a w => exact row_bound hWb a
  refine ⟨J, ⟨EventuallyEq.rfl, fun w hw => by simpa only [exponent_two] using (hJ w hw).1, ?_⟩,
    hJ, ?_⟩
  · intro w hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    change HasWeakGradientOn U u (jetGradient J [])
    rw [heq]
    exact he'.1
  · intro w hw _ hbc
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rw [heq]
    exact he'.2.1 hbc

public theorem higher_jet_general (hTan : FlatTangentialDerivative.Stmt)
    (hCacc : FlatWeakCaccioppoli.Stmt) {q m : ℕ} (flat : Bool) (k : ℕ) (ell M : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) :
    ∀ R r : ℝ, 0 < r → r < R → ∃ C ≥ 1,
      ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
        (G W : FluxField (q + 1) m) (Jf : List (Fin (q + 1)) → Field (q + 1) m)
        (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
        let D := flatRegion q flat
        let K := D ∩ Metric.ball 0 R
        let U := D ∩ Metric.ball 0 r
        let μ := volume.restrict K
        0 ≤ N → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
        ScaledCoeffBound (k+1) 1 K M A → HasWeakJet k K f Jf →
        (∀ i, HasWeakJet k K (fluxRow G i) (JG i)) →
        (∀ w, w.length ≤ k → normLp 2 μ (Jf w) + ∑ i, normLp 2 μ (JG i w) ≤ N) →
        PatchWeakEquation bc D 0 R A f G u W →
        ∃ J, HasWeakJet k U u J ∧
          (∀ w, w.length ≤ k → LpBound 2 (volume.restrict U) (J w) (C*(normLp 2 μ u + N))) ∧
          JetTrace flat bc r k J := by
  induction k with
  | zero =>
    intro R r hr hrR
    refine ⟨1, le_rfl, ?_⟩
    intro bc A f u G W Jf JG N D K U μ hN hEll hA hb hf hG hd he
    let J : List (Fin (q + 1)) → Field (q + 1) m := fun _ => u
    have hsub : U ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
    have hu : MemLp u 2 (volume.restrict U) := he.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    refine ⟨J, ⟨EventuallyEq.rfl, fun _ _ => hu, fun w hw => by omega⟩,
      fun w hw => ⟨by simpa only [exponent_two] using hu, ?_⟩, fun w hw => by omega⟩
    rw [one_mul]
    exact (normLp_restrict hsub he.1.1).trans (le_add_of_nonneg_right hN)
  | succ k ih =>
    intro R r hr hrR
    cases k with
    | zero => exact base_one hCacc flat R r ell M hr hrR hell hM
    | succ k =>
      let t := (R+r)/2
      have hrt : r < t := by dsimp [t]; linarith
      have htR : t < R := by dsimp [t]; linarith
      obtain ⟨C₀, hC₀, hprev⟩ := ih R t (hr.trans hrt) htR
      obtain ⟨C₁, hC₁, hstep⟩ := jet_step hTan (q := q) (m := m) flat k t r ell M hr hrt hell hM
      refine ⟨C₁*C₀, one_le_mul_of_one_le_of_one_le hC₁ hC₀, ?_⟩
      intro bc A f u G W Jf JG N D K U μ hN hEll hA hb hf hG hd he
      obtain ⟨J, hJ, hJB, htrace⟩ := hprev bc A f u G W Jf JG N hN hEll hA
        (lower_coeff (by omega) hb) (lower_jet (by omega) hf)
        (fun i => lower_jet (by omega) (hG i)) (fun w hw => hd w (by omega)) he
      let Kt := D ∩ Metric.ball 0 t
      let T := C₀ * (normLp 2 μ u + N)
      have hT : 0 ≤ T := mul_nonneg (zero_le_one.trans hC₀) (add_nonneg (norm_nonnegative u) hN)
      have hNT : N ≤ T := by
        have hh : N ≤ normLp 2 μ u + N := le_add_of_nonneg_left (norm_nonnegative u)
        have hS : 0 ≤ normLp 2 μ u + N := add_nonneg (norm_nonnegative u) hN
        exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₀ hS)
      have hsub : Kt ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball htR.le)
      have hKm : MeasurableSet K := (flat_open flat).measurableSet.inter Metric.isOpen_ball.measurableSet
      have hA' : SmoothCoeffNear (closure D ∩ Metric.ball 0 t) A := by
        intro i j α β
        obtain ⟨U, ho, hu, hs⟩ := hA i j α β
        exact ⟨U, ho, (inter_subset_inter_right _ (Metric.ball_subset_ball htR.le)).trans hu, hs⟩
      have hb' : ScaledCoeffBound (k+1) 1 Kt M A :=
        fun i j α β l hl x hx => hb i j α β l (by omega) x (hsub hx)
      have he' := restrictPatch (flat_open (q := q) flat).measurableSet htR.le he
      have hf' := lower_jet (j := k+1) (by omega) (restrictJet hKm hsub hf)
      have hG' i := lower_jet (j := k+1) (by omega) (restrictJet hKm hsub (hG i))
      have hfB (w : List (Fin (q + 1))) (hw : w.length ≤ k+1) :
          LpBound 2 (volume.restrict Kt) (Jf w) T := by
        apply bound_restrict hsub
        refine ⟨by simpa only [exponent_two] using hf.2.1 w (by omega), ?_⟩
        exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonnegative (JG i w))).trans
          (hd w (by omega))).trans hNT
      have hGB (i : Fin (q + 1)) (w : List (Fin (q + 1))) (hw : w.length ≤ k+1) :
          LpBound 2 (volume.restrict Kt) (JG i w) T := by
        apply bound_restrict hsub
        refine ⟨by simpa only [exponent_two] using (hG i).2.1 w (by omega), ?_⟩
        have hh := Finset.single_le_sum (f := fun j => normLp 2 μ (JG j w))
          (fun j _ => norm_nonnegative (JG j w)) (Finset.mem_univ i)
        exact (hh.trans ((le_add_of_nonneg_left (norm_nonnegative (Jf w))).trans
          (hd w (by omega)))).trans hNT
      obtain ⟨J', hJ', hB', htrace'⟩ := hstep bc A f u G W J Jf JG T hT hEll hA' hb' he'
        hJ hf' hG' hJB hfB hGB htrace
      refine ⟨J', hJ', fun w hw => ?_, htrace'⟩
      simpa only [T, mul_assoc] using hB' w hw

end BoundaryLayers.NormalJets

namespace BoundaryLayers

public theorem FlatHigherJet.of_inputs (ht : FlatTangentialDerivative.Stmt)
    (hc : FlatWeakCaccioppoli.Stmt) : FlatHigherJet.Stmt := by
  intro q m flat k ell M hell hM
  obtain ⟨C, hC, h⟩ := NormalJets.higher_jet_general ht hc (q := q) (m := m)
    flat k ell M hell hM 2 1 (by norm_num) (by norm_num)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro bc A f u G W Jf JG N D K U μ hN hEll hSmooth hAB hf hG hdata he
  obtain ⟨J, hw, hb, _⟩ := h bc A f u G W Jf JG N hN hEll hSmooth hAB hf hG hdata he
  exact ⟨J, hw, fun w hlen => (hb w hlen).2⟩

end BoundaryLayers
