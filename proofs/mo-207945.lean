import OMAStatements.S_mo_207945

namespace OMA.S_mo_207945

open scoped BigOperators InnerProductSpace

theorem pilotNotTrace (a t : ℝ) : ¬ IsTraceClass (evolution a t) := by
  rintro ⟨C, hC⟩
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let e (n : ℕ) (i : Fin n) : CircleL2 := (@fourierBasis 1 _ (i.val : ℤ))
  have ho (n : ℕ) : Orthonormal ℂ (e n) :=
    (@fourierBasis 1 _).orthonormal.comp (fun i : Fin n => (i.val : ℤ)) (fun i j h => Fin.ext (Int.ofNat.inj h))
  have hs (n : ℕ) : (n : ℝ) * Real.exp (-a*t) ≤ C := by
    have H := hC n (e n) (e n) (ho n) (ho n)
    have hOne (i : Fin n) : ⟪e n i, e n i⟫_ℂ = 1 := by
      simpa using (orthonormal_iff_ite.mp (ho n) i i)
    simp only [evolution, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right_eq_smul, hOne, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at H
    exact H
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a*t))
  exact (not_lt_of_ge (hs n)) ((div_lt_iff₀ (Real.exp_pos _)).1 hn)
theorem pilotMain : ∀ a : ℝ, 0 < a →
    ContDiff ℝ ⊤ (generator a) ∧
    (∀ t, IsPositiveDefinite (generator a t) ∧ HasDerivAt (generator a) 0 t) ∧
    evolution a 0 = ContinuousLinearMap.id ℂ CircleL2 ∧
    (∀ t, HasDerivAt (evolution a) (-((generator a t).comp (evolution a t))) t) ∧
    (∀ t > 0, ¬ IsTraceClass (evolution a t)) := by
  intro a ha
  refine ⟨contDiff_const, ?_, ?_, ?_, fun t _ => pilotNotTrace a t⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, hasDerivAt_const t _⟩
    · intro x y
      simp [generator, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    · intro x hx
      simpa [generator, inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul] using
        mul_pos ha ((re_inner_self_pos (𝕜 := ℂ)).2 hx)
  · simp [evolution]
  · intro t
    have d : HasDerivAt (fun s : ℝ => Real.exp (-a*s)) (Real.exp (-a*t)*(-a)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-a)).exp
    change HasDerivAt (fun s : ℝ => Real.exp (-a*s) • ContinuousLinearMap.id ℂ CircleL2)
      (-((generator a t).comp (evolution a t))) t
    simpa [generator, evolution, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, neg_smul, mul_comm] using d.smul_const (ContinuousLinearMap.id ℂ CircleL2)
end OMA.S_mo_207945

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := OMA.S_mo_207945.pilotMain
