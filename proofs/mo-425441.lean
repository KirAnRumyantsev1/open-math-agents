import OMAStatements.S_mo_425441

open Set MeasureTheory
open scoped Interval ENNReal

namespace Jump425441

noncomputable def f (x : ℝ) : ℝ := (Icc (-1 : ℝ) (1/2)).indicator (fun _ => (1:ℝ)) x
noncomputable def g (x : ℝ) : ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => (1:ℝ)) x

theorem profilePoint {h : ℝ} (hh : 0 < h) (hH : h ≤ 1 / 2) (x : ℝ) :
    f x * f (x+h) * (g (x+h) - g x) / h^2 =
      (Ico (-h) 0).indicator (fun _ => (h^2)⁻¹) x := by
  by_cases hx : x ∈ Ico (-h) 0
  · have x0 : x < 0 := hx.2
    have y0 : 0 ≤ x+h := by linarith [hx.1]
    have xf : x ∈ Icc (-1 : ℝ) (1/2) := ⟨by linarith [hx.1], by linarith⟩
    have yf : x+h ∈ Icc (-1 : ℝ) (1/2) := ⟨by linarith, by linarith⟩
    have xg : x ∉ Icc (0 : ℝ) 1 := fun z => (not_le_of_gt x0) z.1
    have yg : x+h ∈ Icc (0 : ℝ) 1 := ⟨y0, by linarith⟩
    rw [show f x = 1 from indicator_of_mem xf _,
      show f (x+h) = 1 from indicator_of_mem yf _, show g x = 0 from indicator_of_notMem xg _,
      show g (x+h) = 1 from indicator_of_mem yg _, indicator_of_mem hx]
    simp [one_div]
  · rw [indicator_of_notMem hx]
    by_cases xf : x ∈ Icc (-1 : ℝ) (1/2)
    · by_cases yf : x+h ∈ Icc (-1 : ℝ) (1/2)
      · by_cases xp : 0 ≤ x
        · have xg : x ∈ Icc (0 : ℝ) 1 := ⟨xp, by linarith [xf.2]⟩
          have yg : x+h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [yf.2]⟩
          simp only [f, g, indicator_of_mem xf, indicator_of_mem yf, indicator_of_mem xg,
            indicator_of_mem yg, sub_self, mul_one, mul_zero, zero_div]
        · have x0 : x < 0 := lt_of_not_ge xp
          have xh : x < -h := by
            by_contra! H
            exact hx ⟨H, x0⟩
          have xg : x ∉ Icc (0 : ℝ) 1 := fun z => xp z.1
          have yg : x+h ∉ Icc (0 : ℝ) 1 := fun z => by linarith [z.1]
          simp only [f, g, indicator_of_mem xf, indicator_of_mem yf, indicator_of_notMem xg,
            indicator_of_notMem yg, sub_self, mul_one, mul_zero, zero_div]
      · simp only [f, indicator_of_notMem yf, mul_zero, zero_mul, zero_div]
    · simp only [f, indicator_of_notMem xf, zero_mul, zero_div]

theorem profileIntegral {h : ℝ} (hh : 0 < h) (hH : h ≤ 1 / 2) :
    (∫ x : ℝ, f x * f (x+h) * (g (x+h) - g x) / h^2) = h⁻¹ := by
  simp_rw [profilePoint hh hH]
  rw [integral_indicator measurableSet_Ico, integral_const]
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ico]
  rw [max_eq_left (by linarith : 0 ≤ 0 - (-h))]
  simp only [sub_neg_eq_add, zero_add, smul_eq_mul]
  field_simp

theorem testFieldIntegral (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hb : ∀ x, |φ x| ≤ 1) :
    (∫ x in Icc (0 : ℝ) 1, deriv φ x) ≤ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hφ.differentiable (by decide)).differentiableAt)
    ((hφ.continuous_deriv le_rfl).intervalIntegrable 0 1)]
  linarith [(abs_le.mp (hb 1)).2, (abs_le.mp (hb 0)).1]

theorem logNotBounded (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      2 * C < ∫ h : ℝ in ε..1/2, h⁻¹ := by
  let ε := 1/2 / Real.exp (2*C+1)
  have ep : 0 < ε := by exact div_pos (by norm_num) (Real.exp_pos _)
  refine ⟨ε, ep, ?_, ?_⟩
  · have h : 1 ≤ Real.exp (2*C+1) := Real.one_le_exp_iff.mpr (by linarith)
    exact div_le_self (by norm_num) h
  · rw [integral_inv_of_pos ep (by norm_num : 0 < (1/2:ℝ))]
    have he : (1/2 : ℝ) / ε = Real.exp (2*C+1) := by
      dsimp [ε]
      field_simp
    rw [he, Real.log_exp]
    linarith


abbrev V := EuclideanSpace ℝ (Fin 1)
noncomputable def e : ℝ ≃ₗᵢ[ℝ] V := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
theorem e_apply (x : ℝ) (i : Fin 1) : e x i = x := OrthonormalBasis.singleton_repr x i
theorem e_symm_apply (x : V) : e.symm x = x 0 := by
  rw [← e_apply (e.symm x) 0, e.apply_symm_apply]
theorem e_one : e 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  simp [e_apply]

noncomputable def fV (x : V) : ℝ := f (e.symm x)
noncomputable def gV (x : V) : V := e (g (e.symm x))
theorem gV_e (x : ℝ) : gV (e x) = e (g x) := by simp [gV]
theorem fV_e (x : ℝ) : fV (e x) = f x := by simp [fV]

theorem e_integral (k : V → ℝ) : (∫ x : ℝ, k (e x)) = ∫ x : V, k x := by
  exact (e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) k)

theorem f_contDiff (φ : V → V) (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun t : ℝ => e.symm (φ (e t))) := by
  exact e.symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.comp e.toContinuousLinearEquiv.contDiff)

theorem e_deriv (φ : V → V) (hφ : Differentiable ℝ φ) (x : ℝ) :
  deriv (fun t : ℝ => e.symm (φ (e t))) x =
      (fderiv ℝ φ (e x) (EuclideanSpace.single 0 1)) 0 := by
  have h1 := (hφ (e x)).hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt
  have h2 := e.symm.toContinuousLinearEquiv.hasFDerivAt.comp x h1
  have hd : HasDerivAt (fun t : ℝ => e.symm (φ (e t))) _ x := h2.hasDerivAt
  rw [hd.deriv]
  change e.symm (fderiv ℝ φ (e x) (e 1)) = _
  rw [e_one, e_symm_apply]


open OMA.S_mo_425441

theorem fMeas : Measurable f := measurable_const.indicator measurableSet_Icc
theorem gMeas : Measurable g := measurable_const.indicator measurableSet_Icc

theorem fVMeas : Measurable fV := fMeas.comp e.symm.continuous.measurable

theorem fCompact : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) (1/2)) isCompact_Icc ?_
  intro x hx
  by_contra hbad
  exact (Function.mem_support.mp hx) (indicator_of_notMem hbad _)

theorem fVCompact : HasCompactSupport fV :=
  fCompact.comp_homeomorph e.symm.toHomeomorph

theorem fVBound : ∀ᵐ x ∂(volume : Measure V), |fV x| ≤ 1 := by
  filter_upwards [] with x
  by_cases hx : e.symm x ∈ Icc (-1 : ℝ) (1/2)
  · rw [show fV x = 1 from (by unfold fV f; exact indicator_of_mem hx (fun _ => (1:ℝ)))]
    norm_num
  · rw [show fV x = 0 from (by unfold fV f; exact indicator_of_notMem hx (fun _ => (1:ℝ)))]
    norm_num

theorem gIntegrable : Integrable g := by
  refine (integrableOn_const (C := (1:ℝ)) ?_).integrable_indicator measurableSet_Icc
  exact measure_Icc_lt_top.ne

theorem gVIntegrable : Integrable gV := by
  let A := e.symm ⁻¹' Icc (0 : ℝ) 1
  have hA : MeasurableSet A := e.symm.continuous.measurable measurableSet_Icc
  have hm : (volume : Measure V) A ≠ ∞ := by
    rw [show A = e.symm ⁻¹' Icc (0:ℝ) 1 from rfl,
      e.symm.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet]
    exact measure_Icc_lt_top.ne
  have hi : Integrable (A.indicator (fun _ : V => (e 1 : V))) (volume : Measure V) := by
    exact (integrableOn_const (μ := (volume : Measure V)) (s := A)
      (C := (e 1 : V)) hm).integrable_indicator hA
  have heq : gV = A.indicator (fun _ : V => e 1) := by
    funext x
    by_cases hx : e.symm x ∈ Icc (0:ℝ) 1
    · have hy : x ∈ A := hx
      rw [indicator_of_mem hy, gV, show g (e.symm x) = 1 from indicator_of_mem hx _]
    · have hy : x ∉ A := hx
      rw [indicator_of_notMem hy, gV, show g (e.symm x) = 0 from indicator_of_notMem hx _, map_zero]
  rw [heq]
  exact hi

theorem tvBound : totalVariation gV ≤ ENNReal.ofReal 2 := by
  apply sSup_le
  intro v hv
  obtain ⟨φ,hd,hb,rfl⟩ := hv
  apply ENNReal.ofReal_le_ofReal
  rw [← e_integral]
  let psi : ℝ → ℝ := fun t => e.symm (φ 0 (e t))
  have hc : ContDiff ℝ 1 psi := f_contDiff _ ((hd 0).1.of_le le_top)
  have htest (t : ℝ) : |psi t| ≤ 1 := by
    have hp : ‖φ 0 (e t)‖ ^ 2 ≤ 1 := by simpa only [Fin.sum_univ_one] using hb (e t)
    have hpos := norm_nonneg (φ 0 (e t))
    have hn : ‖φ 0 (e t)‖ ≤ 1 := by nlinarith
    change ‖e.symm (φ 0 (e t))‖ ≤ 1
    rw [e.symm.norm_map]
    exact hn
  have der (t : ℝ) : divergence (φ 0) (e t) = deriv psi t := by
    rw [e_deriv (φ 0) ((hd 0).1.differentiable (by simp))]
    simp only [divergence, Fin.sum_univ_one]
  simp only [Fin.sum_univ_one, gV_e, e_apply, der]
  simp_rw [g, ← indicator_mul_left, one_mul]
  rw [integral_indicator measurableSet_Icc]
  exact testFieldIntegral psi hc htest


abbrev T : Set ℝ := Icc (-1 : ℝ) (1/2)
noncomputable def μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

noncomputable def kernel (p : ℝ × ℝ) : ℝ :=
  f p.1 * f p.2 * ((g p.2 - g p.1) * (p.2 - p.1)) / |p.2 - p.1|^3

def ann (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | ε ≤ |p.2 - p.1| ∧ |p.2 - p.1| ≤ 1/2}

noncomputable def K (ε : ℝ) := (ann ε).indicator kernel

theorem fValues (x : ℝ) : f x = 0 ∨ f x = 1 := by
  by_cases hx : x ∈ T
  · exact Or.inr (indicator_of_mem hx _)
  · exact Or.inl (indicator_of_notMem hx _)

theorem gValues (x : ℝ) : g x = 0 ∨ g x = 1 := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact Or.inr (indicator_of_mem hx _)
  · exact Or.inl (indicator_of_notMem hx _)

theorem gMono : MonotoneOn g T := by
  intro x hx y hy hxy
  by_cases hx0 : 0 ≤ x
  · have hgx : x ∈ Icc (0:ℝ) 1 := ⟨hx0, by linarith [hx.2]⟩
    have hgy : y ∈ Icc (0:ℝ) 1 := ⟨hx0.trans hxy, by linarith [hy.2]⟩
    rw [show g x = 1 from indicator_of_mem hgx _, show g y = 1 from indicator_of_mem hgy _]
  · rw [show g x = 0 from indicator_of_notMem (fun hx => hx0 hx.1) _]
    rcases gValues y with hy | hy <;> simp [hy]

theorem kernel_nonneg (p : ℝ × ℝ) : 0 ≤ kernel p := by
  by_cases h1 : p.1 ∈ T
  · by_cases h2 : p.2 ∈ T
    · unfold kernel
      rw [show f p.1 = 1 from indicator_of_mem h1 _, show f p.2 = 1 from indicator_of_mem h2 _]
      simp only [one_mul]
      apply div_nonneg _ (by positivity)
      rcases le_total p.1 p.2 with h | h
      · exact mul_nonneg (sub_nonneg.mpr (gMono h1 h2 h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (gMono h2 h1 h)) (sub_nonpos.mpr h)
    · unfold kernel
      rw [show f p.2 = 0 from indicator_of_notMem h2 _]
      simp
  · unfold kernel
    rw [show f p.1 = 0 from indicator_of_notMem h1 _]
    simp

theorem K_nonneg (ε : ℝ) (p : ℝ × ℝ) : 0 ≤ K ε p := by
  by_cases hp : p ∈ ann ε
  · rw [K, indicator_of_mem hp]
    exact kernel_nonneg p
  · simp [K, indicator_of_notMem hp]

theorem annMeas (ε : ℝ) : MeasurableSet (ann ε) := by
  have h : Measurable (fun p : ℝ × ℝ => |p.2 - p.1|) :=
    (measurable_snd.sub measurable_fst).abs
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem KMeas (ε : ℝ) : Measurable (K ε) := by
  apply Measurable.indicator _ (annMeas ε)
  unfold kernel
  exact (((fMeas.comp measurable_fst).mul (fMeas.comp measurable_snd)).mul
    (((gMeas.comp measurable_snd).sub (gMeas.comp measurable_fst)).mul
      (measurable_snd.sub measurable_fst))).div ((measurable_snd.sub measurable_fst).abs.pow_const 3)

theorem K_int {ε : ℝ} (he : 0 < ε) : Integrable (K ε) μ := by
  have hb : Integrable ((T ×ˢ T).indicator (fun _ : ℝ × ℝ => (ε^2)⁻¹)) μ := by
    refine (integrableOn_const ?_).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
    rw [μ, Measure.prod_prod]
    exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
  apply hb.mono' (KMeas ε).aestronglyMeasurable
  filter_upwards [] with p
  by_cases hp : p ∈ ann ε
  · rw [K, indicator_of_mem hp]
    by_cases h1 : p.1 ∈ T
    · by_cases h2 : p.2 ∈ T
      · rw [indicator_of_mem (show p ∈ T ×ˢ T from ⟨h1,h2⟩)]
        unfold kernel
        rw [show f p.1 = 1 from indicator_of_mem h1 _, show f p.2 = 1 from indicator_of_mem h2 _]
        simp only [one_mul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_abs]
        have hd : 0 < |p.2-p.1| := he.trans_le hp.1
        have hg : |g p.2 - g p.1| ≤ 1 := by
          rcases gValues p.1 with h0 | h0 <;> rcases gValues p.2 with h3 | h3 <;> simp [h0,h3]
        calc
          _ ≤ |p.2 - p.1| / |p.2 - p.1|^3 :=
            div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (p.2-p.1)]) (by positivity)
          _ = (|p.2 - p.1|^2)⁻¹ := by field_simp
          _ ≤ (ε^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ he.le hp.1 2)
      · rw [indicator_of_notMem (show p ∉ T ×ˢ T from fun h => h2 h.2)]
        simp only [kernel, show f p.2 = 0 from indicator_of_notMem h2 _, mul_zero, zero_mul, zero_div, norm_zero, le_refl]
    · rw [indicator_of_notMem (show p ∉ T ×ˢ T from fun h => h1 h.1)]
      simp only [kernel, show f p.1 = 0 from indicator_of_notMem h1 _, zero_mul, zero_div, norm_zero, le_refl]
  · rw [K, indicator_of_notMem hp, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

noncomputable def shear : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1,p.2+p.1)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

theorem shearPreserving : MeasurePreserving shear μ μ :=
  measurePreserving_prod_add_right volume volume

theorem positiveProfile {ε h : ℝ} (he : 0 < ε) (hl : ε ≤ h) (hh : h ≤ 1/2) :
    (∫ x : ℝ, K ε (shear (x,h))) = h⁻¹ := by
  have h0 := he.trans_le hl
  convert profileIntegral h0 hh using 1
  apply integral_congr_ae
  filter_upwards [] with x
  have hd : h+x-x=h := by ring
  have inA : (x,h+x) ∈ ann ε := by
    change ε ≤ |h+x-x| ∧ |h+x-x| ≤ 1/2
    simpa [hd, abs_of_pos h0] using And.intro hl hh
  simp only [shear, K, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, indicator_of_mem inA,
    kernel, hd, abs_of_pos h0]
  rw [add_comm h x]
  field_simp

theorem K_lower {ε : ℝ} (he : 0 < ε) (hh : ε ≤ 1/2) :
    (∫ h : ℝ in ε..1/2, h⁻¹) ≤ ∫ p, K ε p ∂μ := by
  rw [← shearPreserving.integral_comp' (K ε)]
  have hI := shearPreserving.integrable_comp_of_integrable (K_int he)
  have hz : (∫ p, K ε (shear p) ∂μ) = ∫ h : ℝ, ∫ x : ℝ, K ε (shear (x,h)) :=
    integral_prod_symm _ hI
  rw [hz, intervalIntegral.integral_of_le hh, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ h in Icc ε (1/2), ∫ x : ℝ, K ε (shear (x,h)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact (positiveProfile he hx.1 hx.2).symm
    _ ≤ _ := setIntegral_le_integral hI.integral_prod_right
      (Filter.Eventually.of_forall fun h => integral_nonneg fun x => K_nonneg ε (shear (x,h)))


open scoped RealInnerProductSpace

theorem truncEq (ε : ℝ) : truncatedIntegral ε fV gV = ∫ p, K ε p ∂μ := by
  classical
  let c : Set (V × V) :=
    {p | ε ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ 1/2}
  have hc : MeasurableSet c := by
    have hm : Measurable (fun p : V × V => ‖p.1 - p.2‖) :=
      (measurable_fst.sub measurable_snd).norm
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  let ep : ℝ × ℝ ≃ᵐ V × V := e.toMeasurableEquiv.prodCongr e.toMeasurableEquiv
  have hep : MeasurePreserving ep μ ((volume : Measure V).prod volume) :=
    e.measurePreserving.prod e.measurePreserving
  change (∫ p in c,
    fV p.1 * fV p.2 * (⟪gV p.1 - gV p.2, p.1 - p.2⟫ / ‖p.1 - p.2‖ ^ (1 + 2 : ℕ))
    ∂((volume : Measure V).prod volume)) = ∫ p, K ε p ∂μ
  rw [← integral_indicator hc, ← hep.integral_comp']
  apply integral_congr_ae
  filter_upwards [] with p
  have hn : ‖e p.1 - e p.2‖ = |p.2-p.1| := by
    rw [← e.map_sub, e.norm_map, Real.norm_eq_abs, abs_sub_comm]
  have hi :
      ⟪gV (e p.1) - gV (e p.2), e p.1 - e p.2⟫ =
        (g p.2 - g p.1) * (p.2-p.1) := by
    rw [gV_e, gV_e, ← e.map_sub, ← e.map_sub, e.inner_map_map]
    rw [Real.inner_apply]
    ring
  have hcut : ep p ∈ c ↔ p ∈ ann ε := by
    change (ε ≤ ‖e p.1 - e p.2‖ ∧ ‖e p.1 - e p.2‖ ≤ 1/2) ↔ _
    rw [hn]
    rfl
  rw [K]
  by_cases hp : p ∈ ann ε
  · rw [indicator_of_mem (hcut.mpr hp), indicator_of_mem hp]
    change fV (e p.1) * fV (e p.2) *
        (⟪gV (e p.1) - gV (e p.2), e p.1 - e p.2⟫ / ‖e p.1 - e p.2‖ ^ 3) = kernel p
    rw [fV_e, fV_e, hi, hn, kernel]
    simp only [div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem (fun h => hp (hcut.mp h)), indicator_of_notMem hp]

theorem exactDisproof : ¬ (type_of% @OMA.S_mo_425441.main) := by
  intro h
  obtain ⟨C, hC, est⟩ := h 1 (by norm_num)
  obtain ⟨ε, he, hε, hlog⟩ := logNotBounded C hC
  have htv : totalVariation gV < ⊤ := lt_of_le_of_lt tvBound (by simp)
  have htvr : (totalVariation gV).toReal ≤ 2 := by
    simpa [ENNReal.toReal_ofReal] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top tvBound
  have hei := est fV gV fVMeas fVCompact fVBound gVIntegrable htv ε he hε
  rw [truncEq] at hei
  have hlo := K_lower he hε
  have hbound := mul_le_mul_of_nonneg_left htvr hC.le
  linarith [le_abs_self (∫ p, K ε p ∂μ)]
end Jump425441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425441.main) :=
  Jump425441.exactDisproof

