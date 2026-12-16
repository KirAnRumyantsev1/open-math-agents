import OMAStatements.S_mo_115689

namespace OMA.S_mo_115689
open scoped ContDiff

open Set
noncomputable def arcFiber : FiberCoordinate where
  coord := Real.arctan
  smooth := Real.contDiff_arctan
  injective := Real.arctan_injective
  openRange := by rw [Real.range_arctan]; exact isOpen_Ioo
  deriv_pos p := by rw [Real.deriv_arctan]; positivity

theorem chartNorm (h : FiberCoordinate) (q : Tube) :
    ‖planeChart h q‖ = Real.exp (-h.coord q.2) := by
  rw [planeChart, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem chartBound (q : Tube) :
    ‖planeChart arcFiber q‖ ≤ Real.exp (Real.pi / 2) := by
  rw [chartNorm]
  apply Real.exp_le_exp.mpr
  simpa [arcFiber] using (neg_lt_neg (Real.neg_pi_div_two_lt_arctan q.2)).le

theorem chartInj (h : FiberCoordinate) : Function.Injective (planeChart h) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ he
  have hpq : p = q := h.injective (neg_injective (Real.exp_injective (by
    simpa only [chartNorm] using congrArg (fun z : ℂ => ‖z‖) he)))
  subst q
  have hxy : x.toCircle = y.toCircle := by
    apply Subtype.ext
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    exact he
  have hxy' : x = y := by simpa using congrArg (fun z : Circle => (Complex.arg z : Real.Angle)) hxy
  exact Prod.ext hxy' rfl
theorem chartRange (h : FiberCoordinate) :
    Set.range (planeChart h) = { z | z ≠ 0 ∧ -Real.log ‖z‖ ∈ Set.range h.coord } := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, q.2, ?_⟩
    · have hpos : 0 < ‖planeChart h q‖ := by rw [chartNorm]; positivity
      exact norm_pos_iff.mp hpos
    · rw [chartNorm, Real.log_exp, neg_neg]
  · rintro ⟨hz, p, hp⟩
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hex : Real.exp (-h.coord p) = ‖z‖ := by rw [hp, neg_neg, Real.exp_log hr]
    let w : Circle := ⟨z / (‖z‖ : ℂ), by
      change dist (z / (‖z‖ : ℂ)) 0 = 1
      rw [dist_zero_right]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective w
    refine ⟨((t : Real.Angle), p), ?_⟩
    change (↑(Real.exp (-h.coord p)) : ℂ) * (Real.Angle.toCircle (t : Real.Angle) : ℂ) = z
    rw [hex, Real.Angle.toCircle_coe, ht]
    change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
    field_simp [hr.ne']

theorem chartOpen (h : FiberCoordinate) : IsOpen (Set.range (planeChart h)) := by
  rw [chartRange]
  change IsOpen (({0} : Set ℂ)ᶜ ∩ (fun z : ℂ => -Real.log ‖z‖) ⁻¹' Set.range h.coord)
  exact (Real.continuousOn_log.comp continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr hz)).neg.isOpen_inter_preimage isOpen_compl_singleton h.openRange

theorem standardRange : Set.range (planeChart standard) = (({0} : Set ℂ)ᶜ) := by
  rw [chartRange]
  ext z
  simp [standard]

open Set Filter
open scoped Topology
theorem pilotBounded {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (({0} : Set ℂ)ᶜ))
    (hb : ∀ z ≠ 0, ‖f z‖ ≤ M) :
    ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → f x = f y := by
  let c := limUnder (𝓝[≠] (0 : ℂ)) f
  let g := Function.update f 0 c
  have hdg : Differentiable ℂ g := by
    apply differentiableOn_univ.mp
    apply Complex.differentiableOn_update_limUnder_of_bddAbove (s := Set.univ)
      (by simp)
    · simpa only [Set.compl_eq_univ_sdiff] using hd
    · refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hb z (by simpa using hz)
  have hg : Bornology.IsBounded (Set.range g) := by
    apply isBounded_iff_forall_norm_le.2
    refine ⟨max M ‖c‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = 0
    · subst z
      simpa [g] using le_max_right M ‖c‖
    · exact (by simpa [g, Function.update_of_ne hz] using
        (le_trans (hb z hz) (le_max_left M ‖c‖)))
  intro x y hx hy
  simpa [g, Function.update_of_ne hx, Function.update_of_ne hy] using
    hdg.apply_eq_apply_of_bounded hg x y

theorem kahlerOf (h : FiberCoordinate) (h0 : deriv h.coord 0 = 1) : KahlerCylinder h := by
  refine ⟨chartInj h, chartOpen h, ?_, ?_, ?_, ?_⟩
  · intro p u
    have H := (h.deriv_pos p).ne'
    apply Prod.ext <;> simp [rotation] <;> field_simp
  · intro p u v
    unfold symplecticForm rotation metric
    ring
  · rintro p ⟨x,y⟩ hxy
    have hh := h.deriv_pos p
    have hsx : 0 ≤ x*x / deriv h.coord p := div_nonneg (mul_self_nonneg _) hh.le
    have hsy : 0 ≤ deriv h.coord p * (y*y) := mul_nonneg hh.le (mul_self_nonneg _)
    simp only [metric]
    rw [mul_assoc]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by intro H; apply hxy; simp [hx,H]
      exact add_pos_of_nonneg_of_pos hsx (mul_pos hh (mul_self_pos.mpr hy))
    · exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr hx) hh) hsy
  · intro x y
    simp [symplecticForm, metric, h0]

theorem standardAdapted : IsAdapted standard := by
  intro c v
  have he : (fun z : ℂ => planeChart standard (↑(c + v*z.re), v*z.im)) =
      (fun z : ℂ => Complex.exp (((c : ℂ) + (v : ℂ) * z) * Complex.I)) := by
    funext z
    rw [planeChart, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    change (↑(-(v*z.im)) : ℂ) + ↑(c+v*z.re)*Complex.I = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  fun_prop

theorem noBiholo : ¬ Biholomorphic (Set.range (planeChart standard))
    (Set.range (planeChart arcFiber)) := by
  rw [standardRange]
  rintro ⟨f,g,hmap,_,hl,_,hdf,_⟩
  have hb : ∀ z ≠ 0, ‖f z‖ ≤ Real.exp (Real.pi / 2) := by
    intro z hz
    obtain ⟨q,hq⟩ := hmap (by simpa using hz)
    rw [← hq]
    exact chartBound q
  have eq := pilotBounded hdf hb 1 2 (by norm_num) (by norm_num)
  have h1 := hl (show (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ by norm_num)
  have h2 := hl (show (2 : ℂ) ∈ ({0} : Set ℂ)ᶜ by norm_num)
  rw [eq, h2] at h1
  norm_num at h1

theorem pilotMain :
    Topology.IsEmbedding zeroSection ∧ IsCompact (Set.range zeroSection) ∧
    KahlerCylinder standard ∧ IsAdapted standard ∧
    ∃ h : FiberCoordinate, KahlerCylinder h ∧
      ¬ Biholomorphic (Set.range (planeChart standard)) (Set.range (planeChart h)) := by
  refine ⟨isEmbedding_prodMkLeft 0, ?_,
    kahlerOf standard (by simp [standard]), standardAdapted, arcFiber, ?_, noBiholo⟩
  · letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    letI : CompactSpace Base := (inferInstance : CompactSpace (AddCircle (2 * Real.pi)))
    exact isCompact_range (continuous_id.prodMk continuous_const)
  · apply kahlerOf
    simp [arcFiber, Real.deriv_arctan]

end OMA.S_mo_115689

theorem OMA.solution : type_of% @OMA.S_mo_115689.main := OMA.S_mo_115689.pilotMain
