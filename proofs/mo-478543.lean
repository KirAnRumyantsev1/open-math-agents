import OMAStatements.S_mo_478543
/- Refutes the universal claim for allowed singleton supports; does not address nondegenerate continuous densities. -/

namespace Mo478543Independent
open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_478543
open MeasureTheory Set Filter
theorem pilotCoupling (π : Measure (ℝ × ℝ))
    (hf : π.map Prod.fst = Measure.dirac (0 : ℝ))
    (hs : π.map Prod.snd = Measure.dirac (1 : ℝ)) :
    π = Measure.dirac ((0 : ℝ), (1 : ℝ)) := by
  have ha : ∀ᵐ p ∂π, p.1 = (0 : ℝ) := by
    apply (ae_map_iff (μ := π) (f := Prod.fst) measurable_fst.aemeasurable (p := fun x : ℝ => x = 0) (measurableSet_singleton (0 : ℝ))).mp
    rw [hf]
    exact ae_eq_dirac (fun x : ℝ => x)
  have hb : ∀ᵐ p ∂π, p.2 = (1 : ℝ) := by
    apply (ae_map_iff (μ := π) (f := Prod.snd) measurable_snd.aemeasurable (p := fun x : ℝ => x = 1) (measurableSet_singleton (1 : ℝ))).mp
    rw [hs]
    exact ae_eq_dirac (fun x : ℝ => x)
  have hc : ∀ᵐ p ∂π, p = ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [ha, hb] with p ha' hb'
    exact Prod.ext ha' hb'
  have hu : π Set.univ = 1 := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun m : Measure ℝ => m Set.univ) hf
  have hd : π = π {((0 : ℝ), (1 : ℝ))} • Measure.dirac (0, 1) := by
    have hh : ∀ᵐ p ∂π, p ∈ ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)) := by simpa using hc
    simpa using Measure.ae_mem_finset_iff.mp hh
  have hmass : π {((0 : ℝ), (1 : ℝ))} = 1 := by
    simpa [hu] using (congrArg (fun m : Measure (ℝ × ℝ) => m Set.univ) hd).symm
  simpa [hmass] using hd
open MeasureTheory Set Filter
theorem pilotSupport (x : ℝ) : (Measure.dirac x).support = {x} := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_singleton
    simpa using ae_eq_dirac (fun y : ℝ => y)
  · intro y hy
    obtain rfl : y = x := by simpa using hy
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one
theorem pilotSample (n : ℕ) :
    Measure.pi (fun _ : Fin (n+1) => (Measure.dirac (0:ℝ)).prod (Measure.dirac (1:ℝ))) =
      Measure.dirac (fun _ : Fin (n+1) => ((0:ℝ),(1:ℝ))) := by
  classical
  simp only [Measure.dirac_prod_dirac]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  simp only [Measure.dirac_apply' _ (hs _), Set.mem_pi, Set.mem_univ, true_implies]
  by_cases h : ∀ i, (0,1) ∈ s i
  · simp [h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hx : (fun _ : Fin (n+1) => ((0:ℝ),(1:ℝ))) ∉ Set.pi Set.univ s := by
      intro hm
      exact hi (hm i (mem_univ i))
    rw [Set.indicator_of_notMem hx]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])


private theorem opt : optimalCost 2 (Measure.dirac 0) (Measure.dirac 1) = cost 2 0 1 := by
  unfold optimalCost
  have he : {v | ∃ π : Measure (ℝ × ℝ), IsCoupling (Measure.dirac 0) (Measure.dirac 1) π ∧
      v = ∫ p, cost 2 p.1 p.2 ∂π} = {cost 2 0 1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, h, rfl⟩
      rw [pilotCoupling π h.1 h.2, integral_dirac]
    · rintro rfl
      refine ⟨Measure.dirac ((0 : ℝ), (1 : ℝ)), ⟨?_, ?_⟩, ?_⟩
      · exact Measure.map_dirac' measurable_fst _
      · exact Measure.map_dirac' measurable_snd _
      · rw [integral_dirac]
  rw [he, csInf_singleton]

theorem disproof : ¬ (type_of% @OMA.S_mo_478543.main) := by
  intro h
  have hdis : Disjoint (Icc (0:ℝ) 0) (Icc (1:ℝ) 1) := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_Icc] at hx hy
    linarith [hx.2, hy.1]
  obtain ⟨L, hL, hlim⟩ := h 2 (by norm_num) 0 0 1 1 (Measure.dirac 0) (Measure.dirac 1)
    (by simpa using pilotSupport 0) (by simpa using pilotSupport 1)
    hdis (fun n _ => Equiv.refl (Fin (n+1))) (fun _ _ => measurable_const) (by
      intro n
      rw [sampleLaw, pilotSample, ae_dirac_eq]
      simp only [Filter.eventually_pure]
      change IsGreedy 2 (fun _ : Fin (n+1) => ((0:ℝ),(1:ℝ))) (Equiv.refl (Fin (n+1)))
      intro i j _
      exact le_rfl)
  let ε := |L| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr hL) (by norm_num)
  have he : ∀ n, sampleLaw n (Measure.dirac 0) (Measure.dirac 1)
       {s | ε < abs (abs (meanCost 2 s (Equiv.refl (Fin (n+1))) -
         optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)} = 1 := by
    intro n
    rw [sampleLaw, pilotSample]
    apply Measure.dirac_apply_of_mem
    have hc : meanCost 2 (fun _ : Fin (n+1) => ((0:ℝ),(1:ℝ))) (Equiv.refl (Fin (n+1))) = cost 2 0 1 := by
      unfold meanCost
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    change ε < abs (abs (meanCost 2 (fun _ : Fin (n+1) => ((0:ℝ),(1:ℝ))) (Equiv.refl (Fin (n+1))) -
      optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)
    rw [hc, opt, sub_self, abs_zero, zero_sub, abs_neg]
    dsimp [ε]
    linarith [abs_pos.mpr hL]
  have hzero := hlim ε hε
  simp_rw [he] at hzero
  have ht : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique ht hzero)

end Mo478543Independent

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478543.main) := Mo478543Independent.disproof
