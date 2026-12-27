/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
import BoundaryLayers.Proofs.Expansion.Decay.Main
import BoundaryLayers.Proofs.Expansion.LayerCalculus.Basic
import BoundaryLayers.Proofs.Expansion.LayerCalculus.Defect
import BoundaryLayers.Proofs.Expansion.LayerNext.Source
import BoundaryLayers.Proofs.Expansion.LayerNext.Value

/-! The layer of the next order on a piece. Expansion paper, Proposition 6.5. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

private theorem isOpen_region : IsOpen col.region := isOpen_thickening

/-- A layer field with rapid decay, extended to negative depth. -/
private theorem rapid_extension {S : Set (Point d)} {F : LayerField d m} (hF : RapidLayer col S F) :
    ∃ g : LayerField d m, Rapid col.region g ∧ (∀ p t, Periodic fun y => g (p, y, t)) ∧
      EqOn g F (layerSet col) := by
  obtain ⟨g, hg, hp, he⟩ := exists_extension isOpen_region hF.1.smooth hF.1.periodic
  refine ⟨g, rapid_of_bounds hg fun r M => ?_, hp, he⟩
  obtain ⟨B, hB⟩ := hF.2 r M
  exact ⟨B, hB.congr_closure hF.1.smooth ⟨_, isOpen_slab isOpen_region, depthSet_subset_slab, hg⟩ he.symm
    (subset_closure_interior_depthSet isOpen_region)⟩

private theorem jet_congr {lam : ℝ} {r : ℕ} {B : Point d × Point d × ℝ → ℝ} {f g : LayerField d m}
    (h : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet col.region) B f)
    (hf : SmoothNear (depthSet col.region) f) (hg : SmoothNear (depthSet col.region) g)
    (he : EqOn g f (depthSet col.region)) : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet col.region) B g :=
  h.congr_closure hf hg he.symm (subset_closure_interior_depthSet isOpen_region)

private theorem isLayerField_sum {S : Set (Point d)} {F : Fin d → LayerField d m}
    (hF : ∀ i, RapidLayer col S (F i)) : RapidLayer col S fun z => ∑ i, F i z := by
  refine ⟨⟨SmoothNear.finset_sum Finset.univ fun i _ => (hF i).1.smooth, fun p hp t ht y k => ?_,
    fun z hz => ?_, fun z hz h => ?_⟩, fun r M => ?_⟩
  · exact Finset.sum_congr rfl fun i _ => (hF i).1.periodic p hp t ht y k
  · exact Finset.sum_congr rfl fun i _ => (hF i).1.foot z hz
  · exact Finset.sum_eq_zero fun i _ => (hF i).1.support z hz h
  · choose B hB using fun i => (hF i).2 r M
    refine ⟨∑ i, B i, (JetBound.finset_sum Finset.univ (fun i _ => hB i) fun i _ =>
      (hF i).1.smooth).mono fun z _ => le_of_eq (Finset.sum_mul _ _ _).symm⟩

/-- `ε^4 ω_{M+4}` is smaller than `ω_{M+3}/(1+t)`. -/
private theorem weight_defect {q T t : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hT : 1 ≤ T) (hTq : T ≤ q⁻¹) (M : ℕ)
    (ht : 0 ≤ t) : q ^ 4 * layerWeight T (M + 4) t ≤ layerWeight T (M + 3) t / (1 + t) := by
  have hT0 : 0 < T := by linarith
  have h1 : 0 < 1 + t := by linarith
  have hb := base_pos hT ht
  have hw := weight_pos hT (M + 3) ht
  have h2 : q ≤ T⁻¹ := (le_inv_comm₀ hT0 hq).1 hTq
  have h3 : q ^ 4 ≤ q := pow_le_of_le_one hq.le hq1 (by norm_num)
  have h4 : q ^ 4 * (1 + t) ≤ 1 + t / T := by
    have h5 : q ^ 4 * t ≤ T⁻¹ * t := mul_le_mul_of_nonneg_right (h3.trans h2) ht
    have h6 : T⁻¹ * t = t / T := by ring
    linarith
  rw [show M + 4 = (M + 3) + 1 from rfl, weight_succ, le_div_iff₀ h1]
  calc q ^ 4 * (layerWeight T (M + 3) t * (1 + t / T)⁻¹) * (1 + t)
      = layerWeight T (M + 3) t * ((q ^ 4 * (1 + t)) * (1 + t / T)⁻¹) := by ring
    _ ≤ layerWeight T (M + 3) t * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        exact h4
    _ = layerWeight T (M + 3) t := mul_one _

/-- The free part, from the values of the remainder at depth zero. -/
private theorem jet_trace {lam K : ℝ} {T : ℝ} {r M : ℕ} {Z : LayerField d m} (hZ : Rapid col.region Z)
    (h : JetBound (slowScale d (Point d × ℝ) lam) r (depthSet col.region) (fun z => K * layerWeight T M z.2.2) Z) :
    JetBound (slowScale d (Point d) lam) r (col.region ×ˢ univ) (fun _ => K)
      fun x : Point d × Point d => -Z (x.1, x.2, 0) := by
  let P : Point d × Point d →L[ℝ] Point d × Point d × ℝ :=
    (ContinuousLinearMap.id ℝ (Point d)).prodMap (ContinuousLinearMap.inl ℝ (Point d) ℝ)
  have hP : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul]
    change ‖((x.1, x.2, 0) : Point d × Point d × ℝ)‖ ≤ ‖x‖
    simp [Prod.norm_def]
  have h1 := ((h.comp_dir_of_norm_le_one P hP).comp_linear (hZ.smoothNear isOpen_region) P
    (slowScale d (Point d) lam) (ContinuousLinearMap.ext fun x => by simp [P, slowScale])).neg
  refine (h1.mono_set fun x hx => ⟨hx.1, le_refl (0 : ℝ)⟩).mono fun x _ => le_of_eq ?_
  change K * layerWeight T M 0 = K
  rw [weight_zero, mul_one]

/-- The limit along the lines of constant phase. -/
private theorem limit_of_split {ν : Point d} {W Z : LayerField d m} {b : Point d × Point d → Value m}
    (hZ : Rapid col.region Z) (hs : ∀ z ∈ slab col.region, W z = Z z + b (z.1, z.2.1 + z.2.2 • ν)) {p : Point d}
    (hp : p ∈ col.region) (θ : Point d) : Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (b (p, θ))) := by
  have h1 := (hZ.tendsto isOpen_region ν (mem_slab.2 hp : (p, θ, (0 : ℝ)) ∈ slab col.region)).add_const (b (p, θ))
  rw [zero_add] at h1
  refine h1.congr fun t => ?_
  have h2 := hs (p, θ - t • ν, t) (mem_slab.2 hp)
  simp only [sub_add_cancel] at h2
  rw [add_smul_depthDir, h2]
  simp only [zero_add]

/-- The integral over larger depths sees only the layer field. -/
private theorem tail_congr {Y : LayerField d m} {f : Point d × ℝ → Value m} {p : Point d} (ν : Point d)
    (h : ∀ y t, 0 ≤ t → Y (p, y, t) = f (y, t)) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    tailInt (depthDir ν) Y (p, z) = ∫ u in Ioi (0 : ℝ), f (z.1 - u • ν, z.2 + u) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [add_smul_depthDir]
  exact h _ _ (add_nonneg hz (le_of_lt hu))

private theorem source_foot {A : Coeff d m} {ν : Point d} {S : Set (Point d)} {X₀ X : Fin d → LayerField d m}
    {Y₀ Y : LayerField d m} (hX₀ : ∀ i, IsLayerField col S (X₀ i)) (hY₀ : IsLayerField col S Y₀)
    (hXe : ∀ i, EqOn (X i) (X₀ i) (layerSet col)) (hYe : EqOn Y Y₀ (layerSet col)) {p : Point d}
    (hp : p ∈ col.region) (i : Fin d) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
    source A ν X Y i (p, z) = source A ν X Y i (col.foot p, z) := by
  have hf := LayerCalculus.foot_mem_region col hp
  have hm : ∀ z : Point d × ℝ, 0 ≤ z.2 → ((p, z) : Point d × Point d × ℝ) ∈ layerSet col ∧
      ((col.foot p, z) : Point d × Point d × ℝ) ∈ layerSet col := fun z hz => ⟨⟨hp, hz⟩, ⟨hf, hz⟩⟩
  have hXf : ∀ j, X j (p, z) = X j (col.foot p, z) := fun j =>
    (hXe j (hm z hz).1).trans (((hX₀ j).foot _ (hm z hz).1).trans (hXe j (hm z hz).2).symm)
  have h1 := tail_congr (Y := Y) (p := p) (f := fun z => Y (col.foot p, z)) ν (fun y t ht =>
    (hYe (hm (y, t) ht).1).trans ((hY₀.foot _ (hm (y, t) ht).1).trans (hYe (hm (y, t) ht).2).symm)) hz
  have h2 := tail_congr (Y := Y) (p := col.foot p) (f := fun z => Y (col.foot p, z)) ν (fun _ _ _ => rfl) hz
  simp only [source, hXf, h1, h2]

private theorem source_zero {A : Coeff d m} {ν : Point d} {S : Set (Point d)} {X₀ X : Fin d → LayerField d m}
    {Y₀ Y : LayerField d m} (hX₀ : ∀ i, IsLayerField col S (X₀ i)) (hY₀ : IsLayerField col S Y₀)
    (hXe : ∀ i, EqOn (X i) (X₀ i) (layerSet col)) (hYe : EqOn Y Y₀ (layerSet col)) {p : Point d}
    (hp : p ∈ col.region) (hpS : col.foot p ∉ S) (i : Fin d) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
    source A ν X Y i (p, z) = 0 := by
  have hm : ∀ z : Point d × ℝ, 0 ≤ z.2 → ((p, z) : Point d × Point d × ℝ) ∈ layerSet col := fun z hz => ⟨hp, hz⟩
  have hXf : ∀ j, X j (p, z) = 0 := fun j => (hXe j (hm z hz)).trans ((hX₀ j).support _ (hm z hz) hpS)
  have h1 := tail_congr (Y := Y) (p := p) (f := fun _ => 0) ν (fun y t ht =>
    (hYe (hm (y, t) ht)).trans (hY₀.support _ (hm (y, t) ht) hpS)) hz
  rw [integral_zero] at h1
  simp only [source, hXf, h1, smul_zero, add_zero]
  ext α
  simp [act, vec]

/-- The solution is a layer field and its limit is a trace field. -/
private theorem fields {A : Coeff d m} {ell : ℝ} {ν : Point d} {S : Set (Point d)} (hd : 2 ≤ d)
    (hE : Elliptic ell A) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1) {X₀ X : Fin d → LayerField d m}
    {Y₀ Y W : LayerField d m} {b : Point d × Point d → Value m}
    (hX₀ : ∀ i, IsLayerField col S (X₀ i)) (hY₀ : IsLayerField col S Y₀)
    (hXe : ∀ i, EqOn (X i) (X₀ i) (layerSet col)) (hYe : EqOn Y Y₀ (layerSet col))
    (hW : Family A ν col.region (source A ν X Y) W) (hWp : ∀ p t, Periodic fun y => W (p, y, t))
    (hb : ContDiffOn ℝ ∞ b (col.region ×ˢ univ)) (hbp : ∀ p ∈ col.region, Periodic fun y => b (p, y))
    (hlim : ∀ p ∈ col.region, ∀ θ, Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (b (p, θ)))) :
    IsLayerField col S W ∧ IsTraceField col S b := by
  have hU := isOpen_region (col := col)
  have hWfoot : ∀ p ∈ col.region, ∀ z ∈ cylinder d, W (p, z) = W (col.foot p, z) := fun p hp =>
    hW.eq_of_source hd hE hA hν hp (LayerCalculus.foot_mem_region col hp) (source_foot hX₀ hY₀ hXe hYe hp)
  have hWzero : ∀ p ∈ col.region, col.foot p ∉ S → ∀ z ∈ cylinder d, W (p, z) = 0 := fun p hp hpS =>
    hW.eq_zero hd hE hA hν hp (source_zero hX₀ hY₀ hXe hYe hp hpS)
  refine ⟨⟨⟨_, isOpen_slab hU, depthSet_subset_slab, hW.smooth⟩, fun p _ t _ => hWp p t,
    fun z hz => hWfoot z.1 hz.1 z.2 hz.2, fun z hz h => hWzero z.1 hz.1 h z.2 hz.2⟩,
    ⟨⟨_, hU.prod isOpen_univ, Subset.rfl, hb⟩, hbp, fun p hp y => ?_, fun p hp hpS y => ?_⟩⟩
  · refine tendsto_nhds_unique ((hlim p hp y).congr' ?_) (hlim _ (LayerCalculus.foot_mem_region col hp) y)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hWfoot p hp (y - t • ν, t) ht
  · refine tendsto_nhds_unique ((hlim p hp y).congr' (f₂ := fun _ => 0) ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hWzero p hp hpS (y - t • ν, t) ht

/-- The remainder on the set of the layers. -/
private theorem remainder_field {ν : Point d} {S : Set (Point d)} {W : LayerField d m}
    {b : Point d × Point d → Value m} (hW : IsLayerField col S W) (hb : IsTraceField col S b)
    (hs : SmoothNear (layerSet col) fun z => W z - b (z.1, z.2.1 + z.2.2 • ν)) :
    IsLayerField col S fun z => W z - b (z.1, z.2.1 + z.2.2 • ν) := by
  refine ⟨hs, fun p hp t ht y k => ?_, fun z hz => ?_, fun z hz h => ?_⟩
  · have h1 := hW.periodic p hp t ht y k
    have h2 := hb.periodic p hp (y + t • ν) k
    simp only at h1 h2 ⊢
    rw [h1, add_right_comm, h2]
  · rw [hW.foot z hz, hb.foot z.1 hz.1]
  · rw [hW.support z hz h, hb.support z.1 hz.1 h, sub_zero]

private theorem flux_field {A : Coeff d m} (hA : SmoothCoefficients A) {S : Set (Point d)}
    {V X : Fin d → LayerField d m} (hV : ∀ j, IsLayerField col S (V j)) (hX : ∀ j, IsLayerField col S (X j))
    (i : Fin d) : IsLayerField col S fun z => act (A z.2.1) (fun j => V j z + X j z) i := by
  refine ⟨smoothNear_act hA (fun j => ?_) i, fun p hp t ht y k => ?_, fun z hz => ?_, fun z hz h => ?_⟩
  · obtain ⟨O, hO, hsub, h⟩ := (hV j).smooth
    obtain ⟨O', hO', hsub', h'⟩ := (hX j).smooth
    exact ⟨O ∩ O', hO.inter hO', subset_inter hsub hsub', (h.mono inter_subset_left).add (h'.mono inter_subset_right)⟩
  · have h1 : ∀ j, V j (p, y + lattice k, t) = V j (p, y, t) := fun j => (hV j).periodic p hp t ht y k
    have h2 : ∀ j, X j (p, y + lattice k, t) = X j (p, y, t) := fun j => (hX j).periodic p hp t ht y k
    change act (A (y + lattice k)) _ i = act (A y) _ i
    simp only [h1, h2, hA.1 y k]
  · simp only [← (hV _).foot z hz, ← (hX _).foot z hz]
  · simp only [(hV _).support z hz h, (hX _).support z hz h, add_zero]
    ext α
    simp [act, vec]

private theorem weight_flux {T t K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (M : ℕ) (ht : 0 ≤ t) {N : ℕ} (hN : M + 1 ≤ N) :
    K * layerWeight T N t ≤ K * T * layerWeight T M t / (1 + t) := by
  have hT0 : 0 < T := by linarith
  have h1 : layerWeight T N t / T ≤ layerWeight T M t / (1 + t) :=
    (div_le_div_of_nonneg_right (weight_mono_order hT ht hN) hT0.le).trans (weight_div hT M ht)
  calc K * layerWeight T N t = K * T * (layerWeight T N t / T) := by field_simp
    _ ≤ K * T * (layerWeight T M t / (1 + t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * T * layerWeight T M t / (1 + t) := by ring

/-- One step of the recursion for sources with rapid decay. -/
private theorem one_step (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (σ r M : ℕ) : ∃ k : ℕ, ∀ M₀ H : ℝ,
    0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (Ω : SmoothDomain d) (col : Collar Ω) (S : Set (Point d)) (ν : Point d) (T : ℝ), IsClosed S → ‖ν‖ = 1 → 1 ≤ T →
    ModeGap H σ ν T → ∀ (X₀ : Fin d → LayerField d m) (Y₀ : LayerField d m) (lam K : ℝ), 0 ≤ K →
      (∀ i, RapidLayer col S (X₀ i)) → RapidLayer col S Y₀ →
      (∀ i, LayerBound col lam k (fun t => K * layerWeight T (M + 4) t) (X₀ i)) →
      (∀ i l, LayerBound col lam k (fun t => K * layerWeight T (M + 3) t / (1 + t)) (frozenD ν l (X₀ i))) →
      LayerBound col lam k (fun t => K * layerWeight T (M + 4) t / (1 + t)) Y₀ →
      ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
        SmoothNear (layerSet col) W ∧ (∀ p t, Periodic fun y => W (p, y, t)) ∧
        (∀ p ∈ col.region, ∀ i, MemLp (fun z : Point d × ℝ => frozenD ν i W (p, z)) 2 (cylinderMeasure d)) ∧
        (∀ p ∈ col.region, ∀ y, W (p, y, 0) = 0) ∧
        (∀ z i, Q i z = act (A z.2.1) (fun j => frozenD ν j W z + X₀ j z) i) ∧
        (∀ z ∈ layerSet col, 0 < z.2.2 → ∑ i, frozenD ν i (Q i) z = -Y₀ z) ∧
        (∀ p ∈ col.region, ∀ θ, Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (b (p, θ)))) ∧
        (∀ p y t, Z (p, y, t) = W (p, y, t) - b (p, y + t • ν)) ∧
        RapidLayer col S Z ∧ (∀ i, RapidLayer col S (Q i)) ∧ IsTraceField col S b ∧
        (∀ p ∈ col.region, IsFree ν fun y => b (p, y)) ∧
        JetBound (slowScale d (Point d) lam) r (col.region ×ˢ univ) (fun _ => C * (K * T)) b ∧
        StepBounds col ν lam T r M (C * (K * T)) Z Q := by
  obtain ⟨kg, hg⟩ := gradient_bound d m ell hd hell r M
  obtain ⟨kv, hv⟩ := value_bound Expansion.ForcedDecay.proof d m ell hd hell σ (max kg r) M
  refine ⟨max (max kg kv) r, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨Cv, hCv, hvalue⟩ := hv M₀ H hM₀ hH
  obtain ⟨Cg, hCg, hgrad⟩ := hg M₀ hM₀
  have hkg : kg ≤ max (max kg kv) r := (le_max_left _ _).trans (le_max_left _ _)
  have hkv : kv ≤ max (max kg kv) r := (le_max_right _ _).trans (le_max_left _ _)
  have hkr : r ≤ max (max kg kv) r := le_max_right _ _
  generalize max (max kg kv) r = k at hkg hkv hkr
  let CG : ℝ := 2 ^ kv * d * m ^ 2 * M₀ + 4
  let C₁ : ℝ := Cv * CG
  let C₂ : ℝ := Cg * (C₁ + 1)
  let C₃ : ℝ := 2 ^ r * d * m ^ 2 * M₀ * (C₂ + 1)
  have hCG : 0 < CG := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro A hE hA hAb Ω col S ν T hS hν hT hgap X₀ Y₀ lam K hK hX₀ hY₀ hXb hDXb hYb
  have hT0 : 0 < T := by linarith
  have hKT : 0 ≤ K * T := by positivity
  have hU := isOpen_region (col := col)
  have hO := isOpen_slab hU
  choose X hX hXp hXe using fun i => rapid_extension (hX₀ i)
  obtain ⟨Y, hY, hYp, hYe⟩ := rapid_extension hY₀
  have jX : ∀ i, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet col.region)
      (fun z => K * layerWeight T (M + 4) z.2.2) (X i) := fun i =>
    jet_congr (hXb i) (hX₀ i).1.smooth ((hX i).smoothNear hU) (hXe i)
  have jDX : ∀ i l, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet col.region)
      (fun z => K * layerWeight T (M + 3) z.2.2 / (1 + z.2.2)) (frozenD ν l (X i)) := fun i l =>
    jet_congr (hDXb i l) ((hX₀ i).1.smooth.fderiv_apply _) (((hX i).dir hU _).smoothNear hU) fun z hz =>
      congrArg (fun L => L (0, basis l, -ν l))
        (LayerCalculus.fderiv_eq_of_eqOn col ((hX i).smoothNear hU) (hX₀ i).1.smooth (hXe i) hz)
  have jY : JetBound (slowScale d (Point d × ℝ) lam) k (depthSet col.region)
      (fun z => K * layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) Y :=
    jet_congr hYb hY₀.1.smooth (hY.smoothNear hU) hYe
  -- the solution, its limit and the remainder
  obtain ⟨W, hW, hWp⟩ := exists_family hd hE hA hν hU (fun i => rapid_source (ν := ν) hU hA hX hY i)
    fun i p _ t => periodic_source hA hXp hYp i p t
  have hDW := fun i => rapid_gradient Expansion.ForcedDecay.proof hd hE hA hH hν hT hgap hU hW i
  have hW0 : ∀ p ∈ col.region, ∀ y, W (p, y, 0) = 0 := fun p hp y => (hW.solution 1 [] p hp).trace y
  obtain ⟨Z, b, hZ, hb, hbp, hs, hbZ⟩ := splitting hν hU hW.smooth (fun p _ t => hWp p t) hW0 hDW
  have hAv : CoefficientBound kv M₀ A := fun j hj => hAb j (hj.trans hkv)
  obtain ⟨jZ, hfree⟩ := hvalue A hE hA hAv ν T hν hT hgap col.region hU _ W hW Z b hZ hb hs lam (CG * K)
    (by positivity) fun i => jet_source hU hA hν hM₀ hT hK hAv hX hY (fun j => (jX j).of_le hkv) (jY.of_le hkv) i
  obtain ⟨hDe, hR⟩ := remainder_equation hU hA hν hX hY hW hZ hb hfree hs
  have hlim := fun p (hp : p ∈ col.region) θ => limit_of_split hZ hs hp θ
  obtain ⟨hWL, hbT⟩ := fields hd hE hA hν (fun i => (hX₀ i).1) hY₀.1 hXe hYe hW hWp hb hbp hlim
  -- the gradient
  have hK₁ : K ≤ (C₁ + 1) * K := le_mul_of_one_le_left hK (by linarith)
  have jDZ := hgrad A hE hA (fun j hj => hAb j (hj.trans hkg)) ν T hν hT col.region hU Z X Y lam ((C₁ + 1) * K)
    (by positivity) hR
    ((jZ.of_le (le_max_left _ _)).mono fun z hz => by
      have hw := weight_pos hT M (show 0 ≤ z.2.2 from hz.2)
      have h1 : C₁ * (K * T) ≤ (C₁ + 1) * (K * T) := by gcongr; linarith
      calc Cv * (CG * K * T) * layerWeight T M z.2.2 = C₁ * (K * T) * layerWeight T M z.2.2 := by
            dsimp only [C₁]; ring
        _ ≤ (C₁ + 1) * (K * T) * layerWeight T M z.2.2 := by gcongr
        _ = (C₁ + 1) * K * T * layerWeight T M z.2.2 := by ring)
    (fun j => ((jX j).of_le hkg).mono fun z hz => mul_le_mul hK₁
      (weight_mono_order hT (show 0 ≤ z.2.2 from hz.2) (by omega)) (weight_pos hT _ hz.2).le (by positivity))
    (fun j l => ((jDX j l).of_le hkg).mono fun z hz => by
      have hz2 : 0 ≤ z.2.2 := hz.2
      have hw := weight_pos hT (M + 3) hz2
      gcongr)
    ((jY.of_le hkg).mono fun z hz => by
      have hz2 : 0 ≤ z.2.2 := hz.2
      have hw := weight_pos hT (M + 3) hz2
      have hw' := weight_mono_order hT hz2 (show M + 3 ≤ M + 4 by omega)
      exact div_le_div_of_nonneg_right (mul_le_mul hK₁ hw' (weight_pos hT _ hz2).le (by positivity)) (by linarith))
  -- the remainder and the flux of the step
  let Z' : LayerField d m := fun z => W z - b (z.1, z.2.1 + z.2.2 • ν)
  have hZe : EqOn Z' Z (slab col.region) := fun z hz => by
    simp only [Z', hs z hz, add_sub_cancel_right]
  have hZ' : Rapid col.region Z' := hZ.congr hU (hZ.1.congr hZe) fun z hz => hZe (depthSet_subset_slab hz)
  have hZL : IsLayerField col S Z' := remainder_field hWL hbT (hZ'.smoothNear hU)
  let Q : Fin d → LayerField d m := fun i z => act (A z.2.1) (fun j => frozenD ν j W z + X₀ j z) i
  let F : Fin d → LayerField d m := fun i z => act (A z.2.1) (fun j => frozenD ν j Z z + X j z) i
  have hF : ∀ i, Rapid col.region (F i) := Rapid.act hU hA fun j => (hZ.dir hU _).add hU (hX j)
  have hQL : ∀ i, IsLayerField col S (Q i) :=
    flux_field hA (fun j => LayerCalculus.isLayerField_fderiv col hS hWL (basis j, -ν j)) fun j => (hX₀ j).1
  have hQe : ∀ i, EqOn (Q i) (F i) (layerSet col) := fun i z hz => by
    have h1 : ∀ j, frozenD ν j W z = frozenD ν j Z z := fun j => hDe j (depthSet_subset_slab hz)
    have h2 : ∀ j, X₀ j z = X j z := fun j => (hXe j hz).symm
    simp only [Q, F, h1, h2]
  have hcl := subset_closure_interior_depthSet hU
  -- bounds of the flux
  have jF : ∀ i, JetBound (slowScale d (Point d × ℝ) lam) r (depthSet col.region)
      (fun z => 2 ^ r * d * m ^ 2 * M₀ * ((C₂ + 1) * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)))) (F i) := fun i =>
    jet_act hA (fun j hj => hAb j (hj.trans hkr))
      (fun j => ((jDZ j).add ((jX j).of_le hkr) ((hZ.dir hU _).smoothNear hU) ((hX j).smoothNear hU)).mono
        fun z hz => by
          have h1 := weight_flux hT hK M (show 0 ≤ z.2.2 from hz.2) (show M + 1 ≤ M + 4 by omega)
          have h2 : Cg * ((C₁ + 1) * K * T) * layerWeight T M z.2.2 / (1 + z.2.2) =
              C₂ * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by dsimp only [C₂]; ring
          rw [h2, add_mul, one_mul]
          exact add_le_add le_rfl h1)
      (fun j => ((hZ.dir hU _).add hU (hX j)).smoothNear hU) i
  have hpos : ∀ {z : Point d × Point d × ℝ}, z ∈ depthSet col.region →
      0 ≤ K * T * layerWeight T M z.2.2 ∧ 0 ≤ K * T * layerWeight T M z.2.2 / (1 + z.2.2) := fun {z} hz => by
    have hz2 : 0 ≤ z.2.2 := hz.2
    have := weight_pos hT M hz2
    exact ⟨by positivity, by positivity⟩
  refine ⟨W, Z', Q, b, hWL.smooth, hWp, fun p hp i => ?_, hW0, fun _ _ => rfl, fun z hz ht => ?_, hlim,
    fun _ _ _ => rfl, ⟨hZL, fun r' M' => ?_⟩, fun i => ⟨hQL i, fun r' M' => ?_⟩, hbT, hfree, ?_, ⟨?_, fun i => ?_,
      fun i => ?_⟩⟩
  · have h1 := (hW.solution 1 [] p hp).energy i
    simp only [List.map_nil, word_nil] at h1
    have h2 : (fun z : Point d × ℝ => frozenD ν i W (p, z)) = phaseD ν i fun z => W (p, z) :=
      funext fun z => frozenD_slice hU hW.smooth hp i z
    rw [h2]
    exact h1
  · rw [← hYe hz]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hR.equation z (depthSet_subset_slab hz) ht)
    exact congrArg (fun L => L (0, basis i, -ν i))
      (LayerCalculus.fderiv_eq_of_eqOn col (hQL i).smooth ((hF i).smoothNear hU) (hQe i) hz)
  · obtain ⟨B, _, hB⟩ := hZ'.2 r' M'
    exact ⟨B, hB⟩
  · obtain ⟨B, _, hB⟩ := (hF i).2 r' M'
    exact ⟨B, hB.congr_closure ((hF i).smoothNear hU) (hQL i).smooth (hQe i).symm hcl⟩
  · have h1 := jet_trace hZ (jZ.of_le (le_max_right _ _))
    rw [show b = _ from funext hbZ]
    refine h1.mono fun x _ => ?_
    have h2 : Cv * (CG * K * T) = C₁ * (K * T) := by dsimp only [C₁]; ring
    rw [h2]
    gcongr
    linarith
  · have h1 := jet_congr (jZ.of_le (le_max_right _ _)) (hZ.smoothNear hU) (hZ'.smoothNear hU)
      fun z hz => hZe (depthSet_subset_slab hz)
    refine JetBound.mono h1 fun z hz => ?_
    have h2 : Cv * (CG * K * T) * layerWeight T M z.2.2 = C₁ * (K * T * layerWeight T M z.2.2) := by
      dsimp only [C₁]; ring
    have h3 : (C₁ + C₂ + C₃) * (K * T) * layerWeight T M z.2.2 =
        (C₁ + C₂ + C₃) * (K * T * layerWeight T M z.2.2) := by ring
    rw [h2]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (hpos hz).1) h3.symm
    linarith
  · have h1 := jet_congr (jDZ i) ((hZ.dir hU _).smoothNear hU) ((hZ'.dir hU (0, basis i, -ν i)).smoothNear hU)
      fun z hz => dir_congr hO hZe (0, basis i, -ν i) (depthSet_subset_slab hz)
    refine JetBound.mono h1 fun z hz => ?_
    have h2 : Cg * ((C₁ + 1) * K * T) * layerWeight T M z.2.2 / (1 + z.2.2) =
        C₂ * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by dsimp only [C₂]; ring
    have h3 : (C₁ + C₂ + C₃) * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2) =
        (C₁ + C₂ + C₃) * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by ring
    rw [h2]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (hpos hz).2) h3.symm
    linarith
  · have h1 := jet_congr (jF i) ((hF i).smoothNear hU) (hQL i).smooth (hQe i)
    refine JetBound.mono h1 fun z hz => ?_
    have h2 : 2 ^ r * d * m ^ 2 * M₀ * ((C₂ + 1) * (K * T * layerWeight T M z.2.2 / (1 + z.2.2))) =
        C₃ * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by dsimp only [C₃]; ring
    have h3 : (C₁ + C₂ + C₃) * (K * T) * layerWeight T M z.2.2 / (1 + z.2.2) =
        (C₁ + C₂ + C₃) * (K * T * layerWeight T M z.2.2 / (1 + z.2.2)) := by ring
    rw [h2]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (hpos hz).2) h3.symm
    linarith

end LayerNext

open LayerNext

/-- The next layer on a piece is smaller by the factor `q`. Expansion paper, Proposition 6.5. -/
public theorem Expansion.LayerNext.proof : Expansion.LayerNext.Stmt := by
  intro d m Ω col ell hd hell σ r M
  obtain ⟨k, hk⟩ := one_step d m ell hd hell σ r M
  refine ⟨k + 1, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hk M₀ H hM₀ hH
  obtain ⟨C₁, hC₁, hdef⟩ := Expansion.DefectBound.proof (m := m) Ω col hd H hH σ k
  refine ⟨C * ((d + 2) * C₁), by positivity, ?_⟩
  intro A hE hA hAb q S ν T hP Z₀ Q₀ Θ hZ₀ hQ₀ hB
  obtain ⟨hq, hq1⟩ := hP.q_mem
  obtain ⟨hT, hTq⟩ := hP.scale
  have hT0 : 0 < T := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the number `Θ` is not negative when there is anything to show
  have hΘ : ∀ p ∈ col.region, |Θ| = Θ := fun p hp => by
    have h := hB.value.nonneg (show ((p, 0, 0) : Point d × Point d × ℝ) ∈ layerSet col from ⟨hp, le_refl (0 : ℝ)⟩)
    simp only [weight_zero, mul_one] at h
    exact abs_of_nonneg h
  let K₀ : ℝ := C₁ * (q / T) * |Θ|
  have hK₀ : 0 ≤ K₀ := by positivity
  have hKT : C * ((d + 2) * K₀ * T) = C * ((d + 2) * C₁) * q * |Θ| := by
    dsimp only [K₀]
    field_simp
  have hrapid : ∀ F : LayerField d m, RapidLayer col S F → ∀ i, RapidLayer col S (defect col (q ^ 4) ν i F) :=
    fun F hF i => (Expansion.DefectRapid.proof Ω col S hd hP.subset hP.closed (q ^ 4) ν F hF i).1
  obtain ⟨W, Z, Q, b, hWs, hWp, hWe, hW0, hQ, heq, hlim, hZW, hZ, hQr, hb, hbf, hbb, hbd⟩ :=
    hstep A hE hA (fun j hj => hAb j (by omega)) Ω col S ν T hP.closed hP.unit hT hP.gap
      (fun i => defect col (q ^ 4) ν i Z₀) (fun z => ∑ i, defect col (q ^ 4) ν i (Q₀ i) z) (q ^ 3 * T)
      ((d + 2) * K₀) (by positivity) (hrapid Z₀ hZ₀) (isLayerField_sum fun i => hrapid _ (hQ₀ i) i)
      (fun i => JetBound.mono ((hdef q S ν T hP Z₀ hZ₀.1 i).2.1 _ hB.value) fun z hz => by
        have hw := weight_pos hT (M + 4) (show 0 ≤ z.2.2 from hz.2)
        have h1 : C₁ * (q / T) * (Θ * layerWeight T (M + 4) z.2.2) = K₀ * layerWeight T (M + 4) z.2.2 := by
          dsimp only [K₀]
          rw [hΘ z.1 hz.1]
          ring
        exact h1.trans_le (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₀ (by linarith)) hw.le))
      (fun i l => JetBound.mono ((hdef q S ν T hP Z₀ hZ₀.1 i).2.2 _ _ hB.value hB.gradient l) fun z hz => by
        have hz2 : 0 ≤ z.2.2 := hz.2
        have hw := weight_pos hT (M + 3) hz2
        have h1 := weight_defect hq hq1 hT hTq M hz2
        have h2 : layerWeight T (M + 4) z.2.2 / (1 + z.2.2) ≤ layerWeight T (M + 3) z.2.2 / (1 + z.2.2) :=
          div_le_div_of_nonneg_right (weight_mono_order hT hz2 (by omega)) (by linarith)
        have h3 : 0 ≤ layerWeight T (M + 3) z.2.2 / (1 + z.2.2) := by positivity
        have h4 : C₁ * (q / T) * (Θ * layerWeight T (M + 4) z.2.2 / (1 + z.2.2) +
            q ^ 4 * (Θ * layerWeight T (M + 4) z.2.2)) =
            K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2) + q ^ 4 * layerWeight T (M + 4) z.2.2) := by
          dsimp only [K₀]
          rw [hΘ z.1 hz.1]
          ring
        refine h4.trans_le ?_
        calc K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2) + q ^ 4 * layerWeight T (M + 4) z.2.2)
            ≤ K₀ * (2 * (layerWeight T (M + 3) z.2.2 / (1 + z.2.2))) :=
              mul_le_mul_of_nonneg_left (by linarith) hK₀
          _ ≤ K₀ * ((d + 2) * (layerWeight T (M + 3) z.2.2 / (1 + z.2.2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h3) hK₀
          _ = (d + 2) * K₀ * layerWeight T (M + 3) z.2.2 / (1 + z.2.2) := by ring)
      (JetBound.mono (JetBound.finset_sum Finset.univ
        (fun i _ => (hdef q S ν T hP (Q₀ i) (hQ₀ i).1 i).2.1 _ (hB.flux i))
        fun i _ => (hrapid _ (hQ₀ i) i).1.smooth) fun z hz => by
          have hz2 : 0 ≤ z.2.2 := hz.2
          have hw := weight_pos hT (M + 4) hz2
          have h1 : C₁ * (q / T) * (Θ * layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) =
              K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) := by
            dsimp only [K₀]
            rw [hΘ z.1 hz.1]
            ring
          have h2 : 0 ≤ K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2)) := by positivity
          simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc d * (K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2)))
              ≤ (d + 2) * (K₀ * (layerWeight T (M + 4) z.2.2 / (1 + z.2.2))) :=
                mul_le_mul_of_nonneg_right (by linarith) h2
            _ = (d + 2) * K₀ * layerWeight T (M + 4) z.2.2 / (1 + z.2.2) := by ring)
  rw [hKT] at hbb hbd
  refine ⟨W, Z, Q, b, ⟨hWs, hWp, hWe, hQ, heq, hW0, hlim, hZW⟩, hZ, hQr, hb, hbf, hbb.mono fun x hx => ?_,
    ⟨hbd.value.mono fun z hz => ?_, fun i => (hbd.gradient i).mono fun z hz => ?_,
      fun i => (hbd.flux i).mono fun z hz => ?_⟩⟩
  · rw [hΘ x.1 hx.1]
  · rw [hΘ z.1 hz.1]
  · rw [hΘ z.1 hz.1]
  · rw [hΘ z.1 hz.1]

end BoundaryLayers
