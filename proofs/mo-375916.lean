import OMAStatements.S_mo_375916

open MeasureTheory
open scoped BigOperators
namespace OMA375

lemma integrable_unit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (h x).1] using (h x).2)
lemma marginal_ge {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → ι) (q : ι → ℝ) (c : ι) (hm : MeasurableSet (P ⁻¹' {c}))
    (hiq : Integrable (fun x ↦ q (P x)) μ) (hn : ∀ j, 0 ≤ q j) :
    μ.real (P ⁻¹' {c}) * q c ≤ ∫ x, q (P x) ∂μ := by
  have h := integral_mono ((integrable_const (q c)).indicator hm) hiq
    (show ∀ x, (P ⁻¹' {c}).indicator (fun _ ↦ q c) x ≤ q (P x) from
      fun x ↦ by by_cases hx : P x = c
                 · simp [hx]
                 · simpa [hx] using hn (P x))
  rwa [integral_indicator_const (q c) hm, smul_eq_mul] at h
lemma cell_pos_ae {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsFiniteMeasure μ] (P : α → ι) :
    ∀ᵐ x ∂μ, 0 < μ.real (P ⁻¹' {P x}) := by
  have hh (c : ι) : ∀ᵐ x ∂μ, P x = c → 0 < μ.real (P ⁻¹' {c}) := by
    by_cases h : 0 < μ.real (P ⁻¹' {c})
    · exact Filter.Eventually.of_forall fun _ _ ↦ h
    · have hz : μ (P ⁻¹' {c}) = 0 := by
        have hzr : μ.real (P ⁻¹' {c}) = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
        exact ((ENNReal.toReal_eq_zero_iff (μ (P ⁻¹' {c}))).mp hzr).resolve_right (measure_ne_top μ _)
      have hn : ∀ᵐ x ∂μ, x ∉ P ⁻¹' {c} := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hz)
      filter_upwards [hn] with x hx hc
      exact (hx (by simpa using hc)).elim
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact hx (P x) rfl
lemma integrable_comp_unit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (g ∘ f) μ := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc.image hg.norm).bddAbove)
  refine (integrable_const B).mono (hg.measurable.comp hf).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ (hB ⟨_,h x,rfl⟩).trans (le_abs_self B)
lemma weighted_log_div (a b : ℝ) (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb]; ring
lemma integral_weighted_log {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) (hb : b ≠ 0) :
    (∫ x, f x * Real.log (f x / b) ∂μ) =
    (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log b := by
  simp_rw [weighted_log_div _ b hb]
  have hi : Integrable (fun x ↦ f x * Real.log (f x)) μ :=
    integrable_comp_unit μ f hf h _ Real.continuous_mul_log
  have hj : Integrable (fun x ↦ f x * Real.log b) μ := (integrable_unit μ f hf h).mul_const _
  rw [integral_sub hi hj, integral_mul_const]
lemma entropy_member {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    let p := ∫ x, f x ∂μ
    p * (∫ x, (f x / p) * Real.log (f x / p) ∂μ) =
      (∫ x, f x * Real.log (f x) ∂μ) - p * Real.log p := by
  dsimp
  let p := ∫ x, f x ∂μ
  change p * (∫ x, (f x / p) * Real.log (f x / p) ∂μ) = _
  by_cases hp : p = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (fun x ↦ (h x).1) (integrable_unit μ f hf h)).mp hp
    have hh : (∫ x, f x * Real.log (f x) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hzx
      simp [show f x = 0 from hzx]
    simpa [p] using (show p * (∫ x, (f x / p) * Real.log (f x / p) ∂μ) =
       (∫ x, f x * Real.log (f x) ∂μ) - p * Real.log p by rw [hp, hh]; simp)
  · rw [← integral_const_mul] 
    have eq (x : α) : p * ((f x / p) * Real.log (f x / p)) = f x * Real.log (f x / p) := by
      have hc : p * (f x / p) = f x := by field_simp
      rw [← mul_assoc, hc]
    simp_rw [eq]
    exact integral_weighted_log μ f hf h p hp
lemma sum_mass {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : ι → α → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ x, ∑ i, f i x = 1) :
    ∑ i, (∫ x, f i x ∂μ) = 1 := by
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_unit μ (f i) (hf i) (hb i))]
  simp_rw [hs]
  simp
lemma mass_pos {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have h : 0 ≤ ∫ x, f x ∂μ := integral_nonneg (fun x ↦ (hb x).1)
  refine lt_of_le_of_ne h ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hb x).1) (integrable_unit μ f hf hb)).mp he.symm
  obtain ⟨x,hx⟩ := hz.exists
  exact (hp x).ne' hx
lemma reference_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) (h : b ≠ 0) :
    Integrable (fun x ↦ f x * Real.log (f x / b)) μ := by
  simp_rw [weighted_log_div _ b h]
  exact (integrable_comp_unit μ f hf hb _ Real.continuous_mul_log).sub
    ((integrable_unit μ f hf hb).mul_const _)
lemma obs_log_integral {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    [IsFiniteMeasure μ] (P : α → ι) (hP : ∀ c, MeasurableSet (P ⁻¹' {c})) :
    let m := fun c ↦ μ.real (P ⁻¹' {c})
    Integrable (fun x ↦ - Real.log (m (P x))) μ ∧
      (∫ x, - Real.log (m (P x)) ∂μ) = ∑ c, -(m c * Real.log (m c)) := by
  classical
  dsimp
  let m := fun c ↦ μ.real (P ⁻¹' {c})
  let g := fun c ↦ (P ⁻¹' {c}).indicator (fun _ : α ↦ - Real.log (m c))
  have hi (c : ι) : Integrable (g c) μ := (integrable_const _).indicator (hP c)
  have he (x : α) : (∑ c, g c x) = - Real.log (m (P x)) := by
    rw [Finset.sum_eq_single (P x)]
    · simp [g]
    · intro b _ hb
      have hxb : P x ≠ b := Ne.symm hb
      simp [g,hxb]
    · simp
  constructor
  · exact (integrable_finsetSum Finset.univ (fun c _ ↦ hi c)).congr (Filter.Eventually.of_forall he)
  · change (∫ x, - Real.log (m (P x)) ∂μ) = _
    simp_rw [← he]
    rw [integral_finsetSum Finset.univ (fun c _ ↦ hi c)]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    change (∫ x, (P ⁻¹' {c}).indicator (fun _ : α ↦ - Real.log (m c)) x ∂μ) = _
    rw [integral_indicator_const _ (hP c), smul_eq_mul]
    ring
lemma envelope {k : ℕ} (f q : Fin k → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ t, 0 ≤ f t) (hq : ∀ t, 0 ≤ q t)
    (h : ∀ t, f t ≤ A * q t) :
    (∏ t, f t) ≤ A ^ k * ∏ t, q t := by
  calc
    (∏ t, f t) ≤ ∏ t, A * q t := Finset.prod_le_prod (fun i _ ↦ hf i) (fun i _ ↦ h i)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp
lemma likelihood {k : ℕ} (f q : Fin k → ℝ) (A m Q : ℝ)
    (hA : 0 < A) (hf : ∀ t, 0 < f t) (hq : ∀ t, 0 < q t)
    (hm : 0 < m) (h : ∀ t, f t ≤ A * q t)
    (hmQ : m * ∏ t, q t ≤ Q) :
    Real.log ((∏ t, f t) / Q) ≤ -(Real.log m) + k * Real.log A := by
  have hp : 0 < ∏ t, f t := Finset.prod_pos (fun i _ ↦ hf i)
  have hqp : 0 < ∏ t, q t := Finset.prod_pos (fun i _ ↦ hq i)
  have hQ : 0 < Q := (mul_pos hm hqp).trans_le hmQ
  have he := envelope f q A hA.le (fun t ↦ (hf t).le) (fun t ↦ (hq t).le) h
  have hr : (∏ t, f t) / Q ≤ A ^ k / m := by
    apply (div_le_div_iff₀ hQ hm).mpr
    calc
      (∏ t, f t) * m ≤ (A ^ k * ∏ t, q t) * m := mul_le_mul_of_nonneg_right he hm.le
      _ = A ^ k * (m * ∏ t, q t) := by ring
      _ ≤ A ^ k * Q := mul_le_mul_of_nonneg_left hmQ (pow_nonneg hA.le k)
  calc
    _ ≤ Real.log (A^k/m) := Real.log_le_log (div_pos hp hQ) hr
    _ = _ := by rw [Real.log_div (pow_ne_zero _ hA.ne') hm.ne', Real.log_pow]; ring
lemma gibbs {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hS : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, (p i * Real.log (p i / q i)) := by
  classical
  have h (i : ι) : p i - q i ≤ p i * Real.log (p i / q i) := by
    rcases (hp i).eq_or_lt with he | he
    · rw [← he]; simp [(hq i).le]
    · have hl := Real.log_le_sub_one_of_pos (div_pos (hq i) he)
      have hm := mul_le_mul_of_nonneg_left hl he.le
      rw [Real.log_div (hq i).ne' he.ne'] at hm
      have hm' : p i * (q i / p i - 1) = q i - p i := by field_simp
      rw [hm'] at hm
      rw [Real.log_div he.ne' (hq i).ne']
      linarith
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)
  rwa [Finset.sum_sub_distrib, hS, sub_self] at hh
lemma integral_bound {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ x, ∑ i, f i x = 1)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQS : ∑ i, Q i = 1)
    (P : α → κ) (hP : ∀ c, MeasurableSet (P ⁻¹' {c})) (C : ℝ)
    (h : ∀ᵐ x ∂μ, ∀ i, 0 < f i x →
      Real.log (f i x / Q i) ≤ - Real.log (μ.real (P ⁻¹' {P x})) + C) :
    (∑ i, (∫ x, f i x ∂μ) * ∫ x, (f i x / (∫ y, f i y ∂μ)) *
      Real.log (f i x / (∫ y, f i y ∂μ)) ∂μ) ≤
      (∑ c, -(μ.real (P ⁻¹' {c}) * Real.log (μ.real (P ⁻¹' {c})))) + C := by
  classical
  let p := fun i ↦ ∫ x, f i x ∂μ
  let r := fun i x ↦ f i x * Real.log (f i x / Q i)
  let H := fun x ↦ - Real.log (μ.real (P ⁻¹' {P x}))
  have hp (i : ι) : 0 ≤ p i := integral_nonneg (fun x ↦ (hb i x).1)
  have hi (i : ι) : Integrable (r i) μ := reference_integrable μ _ (hf i) (hb i) _ (hQ i).ne'
  have hsG := gibbs p Q hp hQ ((sum_mass μ f hf hb hs).trans hQS.symm)
  have hbG (i : ι) : p i * Real.log (p i / Q i) = p i * Real.log (p i) - p i * Real.log (Q i) :=
    weighted_log_div _ _ (hQ i).ne'
  have h1 (i : ι) : (∫ x, r i x ∂μ) =
      p i * (∫ x, (f i x / p i) * Real.log (f i x / p i) ∂μ) + p i * Real.log (p i / Q i) := by
    rw [integral_weighted_log μ (f i) (hf i) (hb i) _ (hQ i).ne', hbG,
      entropy_member μ (f i) (hf i) (hb i)]
    change _ = _ + _
    try dsimp [p]
    ring
  calc
    _ ≤ ∑ i, ∫ x, r i x ∂μ := by
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      exact le_add_of_nonneg_right hsG
    _ ≤ _ := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
      have ho := obs_log_integral μ P hP
      have H1 : Integrable H μ := ho.1
      have HI : ∫ x, H x ∂μ = _ := ho.2
      have h2 : (∫ x, ∑ i, r i x ∂μ) ≤ ∫ x, H x + C ∂μ := by
        apply integral_mono_ae (integrable_finsetSum _ (fun i _ ↦ hi i))
          (H1.add (integrable_const C))
        filter_upwards [h] with x hx
        change (∑ i, r i x) ≤ H x + C
        calc
          (∑ i, r i x) ≤ ∑ i, f i x * (H x + C) := by
            apply Finset.sum_le_sum
            intro i _
            rcases (hb i x).1.eq_or_lt with he | he
            · simp [r, ← he]
            · exact mul_le_mul_of_nonneg_left (hx i he) he.le
          _ = _ := by rw [← Finset.sum_mul, hs x, one_mul]
      simpa only [integral_add H1 (integrable_const C), HI, integral_const, probReal_univ, one_smul] using h2
end OMA375

namespace OMA375

noncomputable def idx (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min ⌊(N : ℝ) * x⌋₊ N, Nat.lt_succ_of_le (min_le_right ..)⟩
lemma idx_eq (N : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (idx N x).val = ⌊(N : ℝ) * x⌋₊ := by
  apply min_eq_left
  have h : (N : ℝ) * x ≤ N := by nlinarith [show 0 ≤ (N : ℝ) by positivity]
  simpa using Nat.floor_mono h
lemma idx_measurable (N : ℕ) : Measurable (idx N) := by
  have h : Measurable (fun a : ℕ ↦ (⟨min a N,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (N+1))) :=
    measurable_of_countable _
  exact h.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
noncomputable def weight {n N : ℕ} (c : Fin n → Fin (N+1)) (i : Fin n) : ℝ :=
  (c i).val + 1
noncomputable def quant {n N : ℕ} (c : Fin n → Fin (N+1)) (i : Fin n) : ℝ :=
  weight c i / ∑ j, weight c j
lemma weight_pos {n N : ℕ} (c : Fin n → Fin (N+1)) (i : Fin n) : 0 < weight c i := by
  unfold weight; positivity
lemma weight_sum_pos {n N : ℕ} (hn : 0 < n) (c : Fin n → Fin (N+1)) : 0 < ∑ j, weight c j :=
  Finset.sum_pos (fun i _ ↦ weight_pos c i) ⟨⟨0,hn⟩, Finset.mem_univ _⟩
lemma quant_pos {n N : ℕ} (c : Fin n → Fin (N+1)) (i : Fin n) : 0 < quant c i :=
  div_pos (weight_pos c i) (weight_sum_pos (Nat.zero_lt_of_lt i.isLt) c)
lemma quant_sum {n N : ℕ} (hn : 0 < n) (c : Fin n → Fin (N+1)) : ∑ j, quant c j = 1 := by
  simp only [quant]; rw [← Finset.sum_div, div_self (weight_sum_pos hn c).ne']
lemma weight_envelope {n N : ℕ} (f : Fin n → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (i : Fin n) : (N : ℝ) * f i ≤ weight (fun j ↦ idx N (f j)) i ∧
      weight (fun j ↦ idx N (f j)) i ≤ (N : ℝ) * f i + 1 := by
  unfold weight
  rw [idx_eq N (h i).2]
  have hp : 0 ≤ (N : ℝ) * f i := mul_nonneg (by positivity) (h i).1
  exact ⟨(Nat.lt_floor_add_one ((N : ℝ) * f i)).le, add_le_add_left (Nat.floor_le hp) _⟩
lemma quant_envelope {n N : ℕ} (hN : 0 < N) (f : Fin n → ℝ)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∑ i, f i = 1) (i : Fin n) :
    f i ≤ (1 + (n : ℝ) / N) * quant (fun j ↦ idx N (f j)) i := by
  let c := fun j ↦ idx N (f j)
  let s := ∑ j, weight c j
  have hn := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < s := weight_sum_pos hn c
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hl : s ≤ (N : ℝ) + n := by
    calc
      s ≤ ∑ j, ((N : ℝ) * f j + 1) := Finset.sum_le_sum fun j _ ↦ (weight_envelope f h j).2
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]; simp
  have h1 : (N : ℝ) * f i ≤ weight c i := (weight_envelope f h i).1
  change f i ≤ (1 + (n : ℝ) / N) * (weight c i / s)
  rw [← mul_div_assoc, le_div_iff₀ hp]
  rw [show (1 + (n : ℝ) / N) = ((N : ℝ)+n)/N by field_simp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hNp]
  calc
    f i * s * N = (N * f i) * s := by ring
    _ ≤ weight c i * s := mul_le_mul_of_nonneg_right h1 hp.le
    _ ≤ ((N : ℝ)+n) * weight c i := by
      rw [mul_comm ((N : ℝ)+n)]
      exact mul_le_mul_of_nonneg_left hl (weight_pos c i).le
end OMA375

namespace OMA.S_mo_375916
open MeasureTheory
open scoped BigOperators
open OMA375
lemma one_of_sum {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hs : ∑ i, g i = 1) (i : ι) : g i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  exact ⟨hg i, hs ▸ Finset.single_le_sum (fun j _ ↦ hg j) (Finset.mem_univ i)⟩
lemma univ_prod_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (g : ι → κ → ℝ) (hs : ∀ i, ∑ j, g i j = 1) :
    (∑ a : ι → κ, ∏ i, g i (a i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp_rw [hs]
  simp
noncomputable def pObs {α : Type} {n : ℕ} (f : Fin n → α → ℝ) (N : ℕ) :
    α → Fin (Fintype.card (Fin n → Fin (N+1))) :=
  fun x ↦ Fintype.equivFin _ (fun i ↦ idx N (f i x))
noncomputable def qObs {n : ℕ} (N : ℕ)
    (c : Fin (Fintype.card (Fin n → Fin (N+1)))) : Fin n → ℝ :=
  quant ((Fintype.equivFin _).symm c)
lemma pObs_measurable {α : Type} [MeasurableSpace α] {n : ℕ} (f : Fin n → α → ℝ)
    (hf : ∀ i, Measurable (f i)) (N : ℕ) : Measurable (pObs f N) := by
  have h : Measurable (Fintype.equivFin (Fin n → Fin (N+1))) := measurable_of_countable _
  exact h.comp (measurable_pi_lambda _ fun i ↦ (idx_measurable N).comp (hf i))
lemma noisy_le_obs_block {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (T : α → α) (hT : Measurable T) {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (f : Fin n → α → ℝ) (hf : IsPartitionOfUnity f) (k : ℕ) :
    entropy μ (block T f k) ≤ observationEntropy μ (word T (pObs f N) k) +
      k * Real.log (1 + (n : ℝ) / N) := by
  classical
  let F := block T f k
  let P := word T (pObs f N) k
  let q := fun (a : Fin k → Fin n) (c : Fin k → Fin (Fintype.card (Fin n → Fin (N+1)))) ↦ ∏ t, qObs N (c t) (a t)
  let Q := fun a ↦ ∫ x, q a (P x) ∂μ
  have hFm (a : Fin k → Fin n) : Measurable (F a) :=
    Finset.measurable_prod _ fun t _ ↦ (hf.1 (a t)).comp (hT.iterate _)
  have hFn (a : Fin k → Fin n) (x : α) : 0 ≤ F a x :=
    Finset.prod_nonneg fun t _ ↦ hf.2.1 (a t) _
  have hFS (x : α) : ∑ a, F a x = 1 := univ_prod_sum _ fun t ↦ hf.2.2 _
  have hFb (a : Fin k → Fin n) (x : α) := one_of_sum _ (fun b ↦ hFn b x) (hFS x) a
  have hP : Measurable P :=
    measurable_pi_lambda _ fun t ↦ (pObs_measurable f hf.1 N).comp (hT.iterate _)
  have hPc (c : Fin k → Fin (Fintype.card (Fin n → Fin (N+1)))) :
      MeasurableSet (P ⁻¹' {c}) := hP (measurableSet_singleton c)
  have hqPos (a : Fin k → Fin n) (c : Fin k → Fin (Fintype.card (Fin n → Fin (N+1)))) :
      0 < q a c := Finset.prod_pos fun t _ ↦ quant_pos _ _
  have hqSum (c : Fin k → Fin (Fintype.card (Fin n → Fin (N+1)))) :
      ∑ a, q a c = 1 := univ_prod_sum _ fun t ↦ quant_sum hn _
  have hqm (a : Fin k → Fin n) : Measurable (fun x ↦ q a (P x)) :=
    (measurable_of_countable (q a)).comp hP
  have hqb (a : Fin k → Fin n) (x : α) :=
    one_of_sum _ (fun b ↦ (hqPos b (P x)).le) (hqSum (P x)) a
  have hQp (a : Fin k → Fin n) : 0 < Q a := mass_pos μ _ (hqm a) (hqb a) fun x ↦ hqPos a (P x)
  have hQS : ∑ a, Q a = 1 := sum_mass μ _ hqm hqb fun x ↦ hqSum (P x)
  apply integral_bound μ F hFm hFb hFS Q hQp hQS P hPc
  filter_upwards [cell_pos_ae μ P] with x hx a ha
  have hA : 0 < 1 + (n : ℝ) / N := by positivity
  have hFpos (t : Fin k) : 0 < f (a t) ((T^[t.val]) x) := by
    by_contra! hh
    exact ha.ne' (Finset.prod_eq_zero (Finset.mem_univ t) (le_antisymm hh (hf.2.1 _ _)))
  have hdom (t : Fin k) :
      f (a t) ((T^[t.val]) x) ≤ (1 + (n : ℝ) / N) * qObs N (P x t) (a t) := by
    have H := quant_envelope hN (fun i ↦ f i ((T^[t.val]) x))
      (fun i ↦ one_of_sum _ (fun j ↦ hf.2.1 j _) (hf.2.2 _) i) (hf.2.2 _) (a t)
    simpa [P,word,qObs,pObs] using H
  exact likelihood _ _ _ _ _ hA hFpos (fun t ↦ quant_pos _ _) hx hdom
    (marginal_ge μ P (q a) (P x) (hPc _) (integrable_unit μ _ (hqm a) (hqb a))
      (fun c ↦ (hqPos a c).le))
end OMA.S_mo_375916

namespace OMA.S_mo_375916
open MeasureTheory Filter
open scoped BigOperators Topology
open OMA375
noncomputable def crisp {α ι : Type*} [DecidableEq ι] (P : α → ι) (i : ι) (x : α) : ℝ :=
  if P x = i then 1 else 0
lemma crisp_PU {α : Type} [MeasurableSpace α] {n : ℕ} (P : α → Fin n)
    (hP : IsObservation P) : IsPartitionOfUnity (crisp P) := by
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_, fun x ↦ ?_⟩
  · exact measurable_const.ite (hP i) measurable_const
  · by_cases h : P x = i <;> simp [crisp,h]
  · simp [crisp]
lemma block_crisp {α : Type} {n k : ℕ} (T : α → α) (P : α → Fin n)
    (a : Fin k → Fin n) (x : α) : block T (crisp P) k a x = crisp (word T P k) a x := by
  classical
  by_cases h : word T P k x = a
  · unfold block
    simp [crisp,h,show ∀ t, P ((T^[t.val]) x) = a t from fun t ↦ congrFun h t]
  · rw [show crisp (word T P k) a x = 0 by simp [crisp,h]]
    obtain ⟨t,ht⟩ : ∃ t, P ((T^[t.val]) x) ≠ a t := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [crisp,ht])
lemma crisp_entropy {α ι : Type} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (P : α → ι)
    (hP : ∀ i, MeasurableSet (P ⁻¹' {i})) :
    entropy μ (crisp P) = observationEntropy μ P := by
  unfold entropy observationEntropy shannon
  apply Finset.sum_congr rfl
  intro i _
  have hm : Measurable (crisp P i) := measurable_const.ite (hP i) measurable_const
  have hb (x : α) : crisp P i x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hh : P x = i <;> simp [crisp,hh]
  change mass μ (crisp P i) * _ = _
  unfold mass
  rw [entropy_member μ _ hm hb]
  have hz (x : α) : crisp P i x * Real.log (crisp P i x) = 0 := by
    by_cases hh : P x = i <;> simp [crisp,hh]
  simp_rw [hz, integral_zero, zero_sub]
  have he : (crisp P i) = (P ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hh : P x = i <;> simp [crisp,hh]
  rw [he, integral_indicator_const (1 : ℝ) (hP i), smul_eq_mul, mul_one]
lemma word_obs {α : Type} [MeasurableSpace α] {n k : ℕ} (T : α → α)
    (hT : Measurable T) (P : α → Fin n) (hP : IsObservation P) :
    IsObservation (word T P k) := by
  have hm : Measurable P := measurable_to_countable (fun x ↦ hP (P x))
  have hw : Measurable (word T P k) := measurable_pi_lambda _ (fun t : Fin k ↦ hm.comp (hT.iterate t.val))
  exact fun i ↦ hw (measurableSet_singleton i)
lemma det_le_noisy {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (T : α → α) (hT : Measurable T) : ordinaryKS μ T ≤ noisyKS μ T := by
  classical
  refine iSup_le (fun n ↦ iSup_le (fun P ↦ iSup_le (fun hP ↦ ?_)))
  have he : ordinaryRate μ T P = noisyRate μ T (crisp P) := by
    unfold ordinaryRate noisyRate
    congr 1
    funext k
    have hh : block T (crisp P) (k+1) = crisp (word T P (k+1)) := by
      ext a x
      exact block_crisp T P a x
    rw [hh, crisp_entropy μ _ (word_obs T hT P hP)]
  rw [he]
  unfold noisyKS
  exact le_iSup_of_le n (le_iSup_of_le (crisp P) (le_iSup_of_le (crisp_PU P hP) le_rfl))
lemma noisy_le_det {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (T : α → α) (hT : Measurable T) : noisyKS μ T ≤ ordinaryKS μ T := by
  classical
  refine iSup_le (fun n ↦ iSup_le (fun f ↦ iSup_le (fun hf ↦ ?_)))
  have hn : 0 < n := by
    by_contra! hn
    have he : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    obtain ⟨x⟩ : Nonempty α := nonempty_of_neBot (f := ae μ)
    simpa using hf.2.2 x
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨b,hb,hba⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have hd : 0 < a-b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hba)
  obtain ⟨N,hN⟩ := exists_nat_gt ((n : ℝ) / (a-b))
  have hNp : 0 < N := by
    exact_mod_cast (lt_of_le_of_lt (div_nonneg (by positivity : (0 : ℝ) ≤ n) hd.le) hN)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hNp
  have hδ : Real.log (1 + (n : ℝ) / N) < a-b := by
    have hA : 0 < 1+(n : ℝ)/N := by positivity
    have hL := Real.log_le_sub_one_of_pos hA
    have hD : (n : ℝ)/N < a-b := (div_lt_iff₀ hNreal).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hd).mp hN)
    linarith
  let P := pObs f N
  have hm : IsObservation P := fun i ↦ (pObs_measurable f hf.1 N) (measurableSet_singleton i)
  have hbLE : ordinaryRate μ T P ≤ ordinaryKS μ T := by
    unfold ordinaryKS
    exact le_iSup_of_le _ (le_iSup_of_le P (le_iSup_of_le hm le_rfl))
  have hb0 : ordinaryRate μ T P < (b : EReal) := lt_of_le_of_lt hbLE hb
  unfold ordinaryRate at hb0
  have hev := eventually_lt_of_limsup_lt hb0
  have hlast : noisyRate μ T f ≤ (a : EReal) := by
    unfold noisyRate
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hev] with k hk
    apply EReal.coe_le_coe_iff.mpr
    have hk' := EReal.coe_lt_coe_iff.mp hk
    have hs := noisy_le_obs_block μ T hT hn hNp f hf (k+1)
    have hs' : entropy μ (block T f (k+1)) / (k+1) ≤
        observationEntropy μ (word T P (k+1)) / (k+1) + Real.log (1 + (n : ℝ) / N) := by
      have hkp : 0 < (k+1 : ℝ) := by positivity
      apply (div_le_iff₀ hkp).mpr
      dsimp [P]
      push_cast at hs
      calc
        _ ≤ _ := hs
        _ = _ := by field_simp
    linarith
  exact (not_lt_of_ge hlast) ha'
end OMA.S_mo_375916

open OMA.S_mo_375916 in
theorem OMA.solution : type_of% @OMA.S_mo_375916.main := by
  intro α _ μ _ T hT
  exact le_antisymm (noisy_le_det μ T hT.measurable) (det_le_noisy μ T hT.measurable)
