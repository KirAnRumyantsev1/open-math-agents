import OMAStatements.S_mo_411941

namespace OMA.S_mo_411941

open Set MeasureTheory

lemma rot_radial (θ : ℝ) (p : V) : radialSq (rotateY θ p) = radialSq p := by
  simp [radialSq, rotateY, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2)*(p 0 ^ 2+p 2 ^ 2)+p 1^2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

noncomputable def cp (θ : ℝ) : V := vec (Real.sin θ) 0 (-Real.cos θ)

lemma cp_mem (b θ : ℝ) : cp θ ∈ body b := by
  change radialSq (cp θ) ≤ 1 ∧ cylinderSq b (cp θ) ≤ 1
  constructor
  · simp [radialSq, cp, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.sin_sq_add_cos_sq]
  · simp [cylinderSq, cp, vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.abs_sin_le_one θ

lemma rot_cp (θ : ℝ) : rotateY θ (cp θ) = vec 0 0 (-1) := by
  funext i
  fin_cases i <;>
    simp [rotateY, cp, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rot_injective (θ : ℝ) : Function.Injective (rotateY θ) := by
  intro p q hpq
  have inv (p : V) : rotateY (-θ) (rotateY θ p) = p := by
    funext i
    fin_cases i <;>
      simp [rotateY, cp, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · linear_combination p 0 * Real.sin_sq_add_cos_sq θ
    · linear_combination p 2 * Real.sin_sq_add_cos_sq θ
  simpa only [inv] using congrArg (rotateY (-θ)) hpq

lemma contact_bound (b θ : ℝ) (p : V) (hp : p ∈ body b) :
    0 ≤ (rotateY θ p) 2 + 1 ∧ ((rotateY θ p) 2 + 1 = 0 ↔ p = cp θ) := by
  have hrad : radialSq (rotateY θ p) ≤ 1 := by rw [rot_radial]; exact hp.1
  change (rotateY θ p) 0 ^ 2 + (rotateY θ p) 1 ^ 2 + (rotateY θ p) 2 ^ 2 ≤ 1 at hrad
  constructor
  · nlinarith [sq_nonneg ((rotateY θ p) 0), sq_nonneg ((rotateY θ p) 1)]
  · constructor
    · intro hz
      have hz' : (rotateY θ p) 2 = -1 := by linarith
      have hx : (rotateY θ p) 0 = 0 := by
        rw [hz'] at hrad
        nlinarith [sq_nonneg ((rotateY θ p) 1), sq_nonneg ((rotateY θ p) 0)]
      have hy : (rotateY θ p) 1 = 0 := by
        nlinarith [sq_nonneg ((rotateY θ p) 0), sq_nonneg ((rotateY θ p) 1)]
      apply rot_injective θ
      rw [rot_cp]
      funext i
      fin_cases i <;> simpa [vec] using (show _ from by first | exact hx | exact hy | exact hz')
    · rintro rfl
      rw [rot_cp]
      simp [vec]

def signCoord (i j : Fin 3) : ℝ ≃ᵐ ℝ :=
  if j = i then
    { toEquiv := Equiv.neg ℝ
      measurable_toFun := measurable_neg
      measurable_invFun := measurable_neg }
  else MeasurableEquiv.refl ℝ

def reflection (i : Fin 3) : V ≃ᵐ V :=
  MeasurableEquiv.piCongrRight (signCoord i)

lemma reflection_apply (i j : Fin 3) (p : V) :
    reflection i p j = if j=i then -p j else p j := by
  change signCoord i j (p j) = _
  by_cases h : j=i
  · rw [if_pos h, signCoord, if_pos h]
    rfl
  · rw [if_neg h, signCoord, if_neg h]
    rfl

lemma sign_measure (i j : Fin 3) :
    MeasurePreserving (signCoord i j) volume volume := by
  by_cases h : j=i
  · rw [signCoord, if_pos h]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · rw [signCoord, if_neg h]
    exact MeasurePreserving.id (volume : Measure ℝ)

lemma ref_vol (i : Fin 3) : MeasurePreserving (reflection i) volume volume := by
  refine ⟨(reflection i).measurable, ?_⟩
  letI (j : Fin 3) : SigmaFinite ((volume : Measure ℝ).map (signCoord i j)) :=
    (sign_measure i j).map_eq.symm ▸ inferInstance
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).map
    (fun p j => signCoord i j (p j)) = Measure.pi (fun _ => volume)
  rw [Measure.pi_map_pi (fun j => (sign_measure i j).measurable.aemeasurable)]
  congr
  funext j
  exact (sign_measure i j).map_eq

lemma ref_mem (b : ℝ) (i : Fin 3) (p : V) : reflection i p ∈ body b ↔ p ∈ body b := by
  fin_cases i <;> simp [body, radialSq, cylinderSq, reflection_apply, mul_neg, neg_sq]

lemma body_closed (b : ℝ) : IsClosed (body b) := by
  have h0 : Continuous radialSq := by unfold radialSq; fun_prop
  have h1 : Continuous (cylinderSq b) := by unfold cylinderSq; fun_prop
  change IsClosed ({p : V | radialSq p ≤ (1 : ℝ)} ∩ {p : V | cylinderSq b p ≤ (1 : ℝ)})
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

lemma ref_restrict (b : ℝ) (i : Fin 3) :
    MeasurePreserving (reflection i) (volume.restrict (body b)) (volume.restrict (body b)) := by
  let T := reflection i
  have hb : MeasurableSet (body b) := (body_closed b).measurableSet
  have pre : T ⁻¹' body b = body b := Set.ext (ref_mem b i)
  refine ⟨T.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply T.measurable hs, Measure.restrict_apply (T.measurable hs),
    Measure.restrict_apply hs, ← pre, ← Set.preimage_inter,
    ← Measure.map_apply T.measurable (hs.inter hb), (ref_vol i).map_eq]
  rw [pre]

lemma oddRef_integral (b : ℝ) (i : Fin 3) (f : V → ℝ)
    (hf : ∀ p : V, f (reflection i p) = -f p) :
    (∫ p in body b, f p) = 0 := by
  have h := (ref_restrict b i).integral_comp' f
  simp_rw [hf, integral_neg] at h
  linarith

lemma centered (b : ℝ) : CenteredPrincipal (body b) := by
  refine ⟨fun i => oddRef_integral b i (fun p => p i) (by simp [reflection_apply]), ?_, ?_⟩
  · apply oddRef_integral b 1
    intro p
    simp [reflection_apply]
  · apply oddRef_integral b 1
    intro p
    simp [reflection_apply]


lemma body_compact (b : ℝ) : IsCompact (body b) := by
  let l : V := fun _ => -1
  let u : V := fun _ => 1
  apply (isCompact_Icc : IsCompact (Icc l u)).of_isClosed_subset (body_closed b)
  intro p hp
  have hh : p 0^2+p 1^2+p 2^2 ≤ 1 := hp.1
  refine ⟨?_,?_⟩ <;> intro i <;> fin_cases i <;> dsimp [l,u] <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

lemma sq_conv (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have hh : a*x^2+b*y^2-a*b*(x-y)^2 = (a*x+b*y)^2 := by
    linear_combination -(a*x^2+b*y^2)*hs
  nlinarith only [hh, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

lemma body_convex (b : ℝ) : Convex ℝ (body b) := by
  intro p hp q hq a c ha hc hsum
  rcases hp with ⟨hp0,hp1⟩
  rcases hq with ⟨hq0,hq1⟩
  change radialSq (a • p+c • q) ≤ 1 ∧ cylinderSq b (a • p+c • q) ≤ 1
  dsimp [radialSq,cylinderSq] at *
  constructor
  · have H0 := sq_conv a c (p 0) (q 0) ha hc hsum
    have H1 := sq_conv a c (p 1) (q 1) ha hc hsum
    have H2 := sq_conv a c (p 2) (q 2) ha hc hsum
    nlinarith only [H0,H1,H2,mul_le_mul_of_nonneg_left hp0 ha,mul_le_mul_of_nonneg_left hq0 hc, hsum]
  · have H0 := sq_conv a c (p 0) (q 0) ha hc hsum
    have H1 := sq_conv a c (b * p 1) (b * q 1) ha hc hsum
    nlinarith only [H0,H1,mul_le_mul_of_nonneg_left hp1 ha,mul_le_mul_of_nonneg_left hq1 hc, hsum]

lemma body_interior (b : ℝ) : (interior (body b)).Nonempty := by
  let s : Set V := {p | radialSq p < 1} ∩ {p | cylinderSq b p < 1}
  have ho : IsOpen s := by
    change IsOpen ({p : V | radialSq p < 1} ∩ {p : V | cylinderSq b p < 1})
    apply IsOpen.inter
    · apply isOpen_lt
      · unfold radialSq
        fun_prop
      · exact continuous_const
    · apply isOpen_lt
      · unfold cylinderSq
        fun_prop
      · exact continuous_const
  have hs : s ⊆ body b := fun _ h => ⟨h.1.le, h.2.le⟩
  refine ⟨0, interior_maximal hs ho ?_⟩
  simp [s,radialSq,cylinderSq]

lemma mass_pos (b : ℝ) : 0 < mass (body b) := by
  unfold mass
  have hp : 0 < volume (interior (body b)) := isOpen_interior.measure_pos _ (body_interior b)
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono interior_subset)).ne'
    (body_compact b).measure_lt_top.ne

lemma inertia_nonneg (b : ℝ) : 0 ≤ inertiaY (body b) :=
  integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma not_revolution (b : ℝ) (hb : 2 ≤ b) :
    ∃ p ∈ body b, rotateY (Real.pi/2) p ∉ body b := by
  have bpos : 0 < b := by linarith
  have hdiv : 0 ≤ 1/b := by positivity
  have hle : 1/b ≤ (1/2:ℝ) := by
    apply (div_le_iff₀ bpos).mpr
    linarith
  refine ⟨vec 0 (1/b) (1/2), ?_, ?_⟩
  · change radialSq _ ≤ 1 ∧ cylinderSq b _ ≤ 1
    constructor
    · change 0^2 + (1/b)^2 + (1/2)^2 ≤ (1 : ℝ)
      have := mul_le_mul hle hle hdiv (by norm_num : (0 : ℝ) ≤ 1/2)
      nlinarith
    · change 0^2 + (b*(1/b))^2 ≤ (1 : ℝ)
      rw [mul_one_div_cancel bpos.ne']
      norm_num
  · intro h
    have h2 := h.2
    simp [cylinderSq,rotateY,vec,Real.sin_pi_div_two,Real.cos_pi_div_two,
      mul_inv_cancel₀ bpos.ne'] at h2

lemma uniform_roll_dynamics (m J g n : ℝ) (hm : 0 < m) (hJ : 0 ≤ J)
    (hg : 0 < g) (hn : 0 < n) :
    ∃ (A f μ : ℝ), 0 < A ∧ m*A = m*g+f ∧ J*A = -f ∧
      0 ≤ μ ∧ |f| ≤ μ*(m*n) := by
  let A := m*g/(m+J)
  let f := -(J*A)
  let μ := |f| / (m*n)
  have hp : 0 < m+J := by linarith
  have ha : 0 < A := div_pos (mul_pos hm hg) hp
  refine ⟨A,f,μ,ha,?_,by simp [f],?_,?_⟩
  · have H : A*(m+J) = m*g := (div_mul_cancel₀ _ hp.ne')
    dsimp [f]
    linarith only [show A*m + A*J = m*g by simpa [mul_add] using H,
      show A*m = m*A by ring, show A*J = J*A by ring]
  · exact div_nonneg (abs_nonneg f) (mul_nonneg hm.le hn.le)
  · change |f| ≤ |f| / (m*n) * (m*n)
    rw [div_mul_cancel₀ _ (mul_pos hm hn).ne']

lemma moving_cp (x y : ℝ) :
    place x x (cp y) = vec (x - Real.sin (x-y)) 0 (1-Real.cos (x-y)) := by
  funext i
  fin_cases i <;> simp [place,rotateY,cp,vec,Real.sin_sub,Real.cos_sub] <;> ring

lemma no_slip (x : ℝ → ℝ) (t v : ℝ) (hx : HasDerivAt x v t) :
    ∀ i : Fin 3, HasDerivAt (fun s => place (x s) (x s) (cp (x t)) i) 0 t := by
  intro i
  simp_rw [moving_cp]
  fin_cases i
  · have hh := hx.sub (hx.sub_const (x t)).sin
    change HasDerivAt (fun s => x s - Real.sin (x s - x t)) _ t at hh
    simpa [vec] using hh
  · simpa [vec] using (hasDerivAt_const t (0 : ℝ))
  · have hh := (hasDerivAt_const t (1 : ℝ)).sub (hx.sub_const (x t)).cos
    change HasDerivAt (fun s => 1 - Real.cos (x s - x t)) _ t at hh
    simpa [vec] using hh

lemma straight_explicit (b g n : ℝ) (hg : 0 < g) (hn : 0 < n) :
    StraightRoll (body b) g n := by
  obtain ⟨A,f,μ,hA,hforce,htor,hμ,hfric⟩ :=
    uniform_roll_dynamics _ _ g n (mass_pos b) (inertia_nonneg b) hg hn
  let x : ℝ → ℝ := fun t => A * t^2 / 2
  let v : ℝ → ℝ := fun t => A * t
  have xder (t : ℝ) : HasDerivAt x (v t) t := by
    have hh := (((hasDerivAt_id t).pow 2).const_mul A).div_const 2
    change HasDerivAt x _ t at hh
    refine hh.congr_deriv ?_
    dsimp [v]
    ring
  have vder (t : ℝ) : HasDerivAt v A t := by
    simpa [v] using ((hasDerivAt_id t).const_mul A)
  have xmono : StrictMonoOn x (Ici 0) := by
    intro s hs t ht hst
    change 0 ≤ s at hs
    change 0 ≤ t at ht
    have H : s^2 < t^2 := by nlinarith [mul_pos (sub_pos.mpr hst) (show 0 < t+s by linarith)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left H hA) (by norm_num)
  refine ⟨centered b, x, x, v, v, (fun _ => A), (fun _ => A), (fun t => cp (x t)),
    f, μ, by simp [x], by simp [x], by simp [v], by simp [v], xmono,hμ,hfric,?_⟩
  intro t ht
  refine ⟨xder t,xder t,vder t,vder t,hforce,htor,cp_mem b _,rot_cp _,?_,?_, no_slip x t _ (xder t)⟩
  · unfold place
    rw [rot_cp]
    funext i
    fin_cases i <;> simp [vec]
  · intro p hp
    have h := contact_bound b (x t) p hp
    rw [show place (x t) (x t) p 2 = (rotateY (x t) p) 2 + 1 by
      unfold place
      simp [vec, add_comm]]
    exact h


end OMA.S_mo_411941

open OMA.S_mo_411941

theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro b hb
  exact ⟨body_compact b,body_convex b,body_interior b,not_revolution b hb,
    fun g n hg hn => straight_explicit b g n hg hn⟩
