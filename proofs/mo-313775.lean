import OMAStatements.S_mo_313775

namespace OMA.S_mo_313775

open WeierstrassCurve

noncomputable section

noncomputable def gaussCoords : IntermediateField ℚ ℂ where
  carrier := {z | ∃ a b : ℚ, z.re = a ∧ z.im = b}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  one_mem' := ⟨1,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    exact ⟨a+c,b+d,by simp [Complex.add_re,ha,hc],by simp [Complex.add_im,hb,hd]⟩
  mul_mem' := by
    rintro x y ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    exact ⟨a*c-b*d,a*d+b*c,by simp [Complex.mul_re,ha,hb,hc,hd],
      by simp [Complex.mul_im,ha,hb,hc,hd]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨r,0,by simp,by simp⟩
  inv_mem' := by
    rintro x ⟨a,b,ha,hb⟩
    refine ⟨a/(a*a+b*b),-b/(a*a+b*b),?_,?_⟩
    · simp [Complex.inv_re,Complex.normSq_apply,ha,hb]
    · simp [Complex.inv_im,Complex.normSq_apply,ha,hb]

lemma irrational_not_gauss :
    ((Real.sqrt 2 : ℝ) : ℂ) ∉ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) := by
  have hle : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) ≤ gaussCoords := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro z hz
    obtain rfl : z = Complex.I := hz
    exact ⟨0,1,by simp,by simp⟩
  intro hx
  obtain ⟨a,b,ha,hb⟩ := hle hx
  exact irrational_sqrt_two ⟨a, by simpa using ha.symm⟩

lemma torsion_y_zero {x y : ℂ} (h : affineTwoTorsion x y) : y=0 := by
  obtain ⟨hn,h⟩ := h
  have hp : (Affine.Point.some x y hn : EC.Point) = -(Affine.Point.some x y hn) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using h)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hp
  have hy := hp.2
  norm_num [Affine.negY, EC,E,baseChange,map] at hy
  linear_combination hy / 2

lemma torsion_x_sq {x y : ℂ} (h : affineTwoTorsion x y) : x^2 = 0 ∨ x^2=2 := by
  have hy := torsion_y_zero h
  obtain ⟨hn,_⟩ := h
  have he := (Affine.equation_iff' x y).mp hn.1
  norm_num [hy, EC,E,baseChange,map] at he
  have hf : x * (x^2-2) = 0 := by linear_combination -he
  rcases mul_eq_zero.mp hf with h0|h0
  · simp [h0]
  · exact Or.inr (sub_eq_zero.mp h0)

lemma witness_torsion : affineTwoTorsion (Real.sqrt 2 : ℂ) 0 := by
  let x : ℂ := (Real.sqrt 2 : ℝ)
  have hx : x^2 = 2 := by
    change ((Real.sqrt (2:ℝ) : ℝ) : ℂ)^2 = 2
    exact_mod_cast (Real.sq_sqrt (show (0:ℝ)≤2 by norm_num))
  have he : EC.Equation x 0 := by
    apply (Affine.equation_iff' _ _).mpr
    norm_num [EC,E,baseChange,map]
    linear_combination -x*hx
  have hn : EC.Nonsingular x 0 := by
    apply (Affine.nonsingular_iff' _ _).mpr
    refine ⟨he, Or.inl ?_⟩
    norm_num [EC,E,baseChange,map,hx]
  refine ⟨hn,?_⟩
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp [Affine.negY,EC,E,baseChange,map]


end

end OMA.S_mo_313775

open OMA.S_mo_313775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro h
  let x : ℂ := (Real.sqrt (2:ℝ) : ℂ)
  have ht : x ∈ torsionField := by
    unfold torsionField
    exact SetLike.le_def.mp le_sup_right (IntermediateField.subset_adjoin ℚ _
      ⟨x,0,witness_torsion,Or.inl rfl⟩)
  have hw : weberField ≤ K := by
    refine sup_le le_rfl (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro z ⟨u,v,ht,hz⟩
    rcases torsion_x_sq ht with h0|h0 <;> rw [hz,h0] <;> norm_cast
    · exact K.zero_mem
    · exact K.natCast_mem 2
  exact irrational_not_gauss (hw (h ▸ ht))
