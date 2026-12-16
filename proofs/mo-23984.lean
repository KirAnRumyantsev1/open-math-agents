import OMAStatements.S_mo_23984

/-!
Independent formalization of the explicit discrete-group convolution kernel criterion.
The regular actions commute. The reverse commutant inclusion follows from an absolutely
convergent matrix multiplication, written as an lp basis expansion and reindexed by
z ↦ x z⁻¹ y. The finite-section inequalities give a bounded map on finite-support vectors;
this map extends continuously and uniquely to ℓ²(G).
-/

namespace OMA.S_mo_23984

open scoped ENNReal

section Probe
variable {G : Type} [Group G]

omit [Group G] in
private theorem columnSum (T : Operator G) (f : H G) (x : G) :
    T f x = ∑' z : G, f z * T (delta z) x := by
  classical
  let L := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).comp T
  have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).map L L.continuous
  change HasSum (fun z : G => T (lp.single 2 z (f z)) x) (T f x) at h
  rw [← h.tsum_eq]
  congr 1
  ext z
  have hz : lp.single (2 : ℝ≥0∞) z (f z) = (f z) • delta z := by
    rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hz, map_smul]
  rfl

private theorem kernelComm (T S : Operator G) (a b : G → ℂ)
    (hT : ∀ x y, T (delta y) x = a (x * y⁻¹))
    (hS : ∀ x y, S (delta y) x = b (y⁻¹ * x)) (x y : G) :
    T (S (delta y)) x = S (T (delta y)) x := by
  rw [columnSum T, columnSum S]
  simp only [hT,hS]
  let e : G ≃ G := ((Equiv.inv G).trans (Equiv.mulLeft x)).trans (Equiv.mulRight y)
  have he (z : G) : e z = x * z⁻¹ * y := rfl
  rw [← e.tsum_eq (fun z : G => a (z * y⁻¹) * b (z⁻¹ * x))]
  congr 1
  ext z
  rw [he]
  have h₁ : (x * z⁻¹ * y) * y⁻¹ = x * z⁻¹ := by group
  have h₂ : (x * z⁻¹ * y)⁻¹ * x = y⁻¹ * z := by group
  rw [h₁,h₂,mul_comm]


private theorem byColumns (T S : Operator G)
    (h : ∀ x y, T (delta y) x = S (delta y) x) : T = S := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change T f x = S f x
  rw [columnSum T, columnSum S]
  simp only [h]

private noncomputable def rightRegular (g : G) : Operator G :=
  reindex (Equiv.mulRight g)

private theorem leftDelta (g y : G) : leftRegular g (delta y) = delta (g * y) := by
  classical
  apply lp.ext
  funext x
  change delta y (g⁻¹ * x) = delta (g * y) x
  have he : g⁻¹ * x = y ↔ x = g * y := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (g * ·) h
    · rintro rfl
      simp [← mul_assoc]
  by_cases h : x = g * y
  · unfold delta
    rw [he.mpr h, lp.single_apply_self, h, lp.single_apply_self]
  · unfold delta
    rw [lp.single_apply_ne _ _ _ (mt he.mp h), lp.single_apply_ne _ _ _ h]

private theorem rightDelta (g y : G) : rightRegular g (delta y) = delta (y * g⁻¹) := by
  classical
  apply lp.ext
  funext x
  change delta y (x * g) = delta (y * g⁻¹) x
  have he : x * g = y ↔ x = y * g⁻¹ := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (· * g⁻¹) h
    · rintro rfl
      simp [mul_assoc]
  by_cases h : x = y * g⁻¹
  · unfold delta
    rw [he.mpr h, lp.single_apply_self, h, lp.single_apply_self]
  · unfold delta
    rw [lp.single_apply_ne _ _ _ (mt he.mp h), lp.single_apply_ne _ _ _ h]

private theorem rightMem (g : G) :
    rightRegular g ∈ Set.centralizer (Set.range (leftRegular (G := G))) := by
  rintro _ ⟨u,rfl⟩
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change f ((u⁻¹ * x) * g) = f (u⁻¹ * (x * g))
  rw [mul_assoc]

private theorem VNiff (T : Operator G) :
    T ∈ groupVN G ↔ ∀ x y : G, T (delta y) x = T (delta 1) (x * y⁻¹) := by
  constructor
  · intro h x y
    have hh : rightRegular y⁻¹ * T = T * rightRegular y⁻¹ :=
      h _ (rightMem _)
    have hr := congrArg (fun A : Operator G => A (delta 1) x) hh
    change T (delta 1) (x * y⁻¹) = T (rightRegular y⁻¹ (delta 1)) x at hr
    rw [rightDelta] at hr
    simpa using hr.symm
  · intro h S hS
    have hL (x y : G) : S (delta y) x = S (delta 1) (y⁻¹ * x) := by
      have hh : leftRegular y * S = S * leftRegular y := hS _ ⟨y, rfl⟩
      have hr := congrArg (fun A : Operator G => A (delta 1) x) hh
      change S (delta 1) (y⁻¹ * x) = S (leftRegular y (delta 1)) x at hr
      rw [leftDelta] at hr
      simpa using hr.symm
    apply byColumns
    intro x y
    exact (kernelComm T S (T (delta 1)) (S (delta 1)) h hL x y).symm


private def finS (G : Type) : Submodule ℂ (H G) where
  carrier := {f | (Function.support fun x => f x).Finite}
  zero_mem' := by simp [Function.support]
  add_mem' := by
    intro f g hf hg
    change (Function.support fun x => f x).Finite at hf
    change (Function.support fun x => g x).Finite at hg
    refine (hf.union hg).subset ?_
    intro x hx
    by_contra hn
    have hz : f x = 0 ∧ g x = 0 := by simpa [Function.mem_support] using hn
    change f x + g x ≠ 0 at hx
    simp [hz] at hx
  smul_mem' := by
    intro c f hf
    change (Function.support fun x => f x).Finite at hf
    refine hf.subset ?_
    intro x hx
    change c • f x ≠ 0 at hx
    change f x ≠ 0
    intro hf
    simp [hf] at hx

omit [Group G] in
private theorem single_mem_finS [DecidableEq G] (i : G) (c : ℂ) : (lp.single 2 i c : H G) ∈ finS G := by
  refine (Set.finite_singleton i).subset ?_
  intro j hj
  change (lp.single (2 : ℝ≥0∞) i c : H G) j ≠ 0 at hj
  by_contra hn
  replace hn : j ≠ i := by simpa using hn
  exact hj (lp.single_apply_ne _ _ _ hn)

private theorem denseFinS : DenseRange (finS G).subtypeL := by
  classical
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f) ?_
  exact Filter.Eventually.of_forall fun s =>
    ⟨⟨∑ i ∈ s, lp.single 2 i (f i), Submodule.sum_mem _ (fun i _ => single_mem_finS i (f i))⟩, rfl⟩

omit [Group G] in
private theorem normSquareSum (f : H G) : ‖f‖ ^ 2 = ∑' i : G, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [he, Real.rpow_natCast] using h

private noncomputable def supportFin (f : finS G) : Finset G := by
  classical
  have h : (Function.support fun x => (f.1 : H G) x).Finite := f.2
  exact h.toFinset

omit [Group G] in
private theorem outside_supportFin (f : finS G) {i : G} (hi : i ∉ supportFin f) :
    (f.1 : H G) i = 0 := by
  classical
  have hfin : (Function.support fun x => (f.1 : H G) x).Finite := f.2
  change i ∉ hfin.toFinset at hi
  rw [Set.Finite.mem_toFinset] at hi
  exact not_not.mp hi

private noncomputable def entry (a : G → ℂ) (f : finS G) (x : G) : ℂ :=
  ∑' y : G, (f.1 : H G) y * a (x * y⁻¹)

private theorem entryHasSum (a : G → ℂ) (f : finS G) (x : G) :
    HasSum (fun y : G => (f.1 : H G) y * a (x * y⁻¹))
      (∑ y ∈ supportFin f, (f.1 : H G) y * a (x * y⁻¹)) := by
  classical
  exact hasSum_sum_of_ne_finset_zero fun y hy => by simp [outside_supportFin f hy]

private theorem normFin (f : finS G) :
    ‖(f.1 : H G)‖ ^ 2 = ∑ y ∈ supportFin f, ‖(f.1 : H G) y‖ ^ 2 := by
  classical
  rw [normSquareSum]
  exact (hasSum_sum_of_ne_finset_zero fun y hy => by simp [outside_supportFin f hy]).tsum_eq

private theorem entryBound {a : G → ℂ} {C : ℝ} (h : finiteBound a C)
    (f : finS G) (R : Finset G) :
    (∑ x ∈ R, ‖entry a f x‖ ^ 2) ≤ C ^ 2 * ‖(f.1 : H G)‖ ^ 2 := by
  classical
  rw [normFin]
  simpa only [entry, (entryHasSum a f _).tsum_eq] using h R (supportFin f) (fun y => (f.1 : H G) y)


private noncomputable def coreMap {a : G → ℂ} {C : ℝ} (h : finiteBound a C) :
    finS G →ₗ[ℂ] H G where
  toFun f := ⟨entry a f, memℓp_gen' (by
    have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [he, Real.rpow_natCast] using entryBound h f)⟩
  map_add' f g := by
    classical
    apply lp.ext
    funext x
    change entry a (f + g) x = entry a f x + entry a g x
    simp only [entry, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (entryHasSum a f x).summable.tsum_add (entryHasSum a g x).summable
  map_smul' c f := by
    classical
    apply lp.ext
    funext x
    change entry a (c • f) x = c * entry a f x
    simp only [entry, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      tsum_mul_left]

private theorem coreMapNorm {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : finiteBound a C)
    (f : finS G) : ‖coreMap h f‖ ≤ C * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [normSquareSum, mul_pow]
  exact Real.tsum_le_of_sum_le (fun x => sq_nonneg (‖entry a f x‖)) (entryBound h f)

open scoped Classical in
private theorem deltaVal (x y : G) : delta y x = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst x
    simp [delta]
  · rw [if_neg h]
    unfold delta
    exact lp.single_apply_ne _ _ _ h

private theorem makeOperator {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : finiteBound a C) :
    ∃ T : Operator G, ‖T‖ ≤ C ∧ ∀ x y : G, T (delta y) x = a (x * y⁻¹) := by
  classical
  let F := (coreMap h).mkContinuous C (coreMapNorm hC h)
  let T := F.extend (finS G).subtypeL
  have hd : DenseRange (finS G).subtypeL := denseFinS
  have hi : IsUniformInducing (finS G).subtypeL :=
    (isometry_subtype_coe : Isometry ((↑) : finS G → H G)).isUniformInducing
  have hp : ‖T‖ ≤ ‖F‖ := by
    simpa using F.opNorm_extend_le (N := 1) hd (by intro f; simp)
  have hq : ‖F‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound _ hC (coreMapNorm hC h)
  refine ⟨T, hp.trans hq, ?_⟩
  intro x y
  let f : finS G := ⟨delta y, by
    unfold delta
    exact single_mem_finS y 1⟩
  have hf := F.extend_eq hd hi f
  change T (delta y) = F f at hf
  rw [hf]
  change (∑' z : G, delta y z * a (x * z⁻¹)) = a (x * y⁻¹)
  rw [tsum_eq_single y]
  · simp [deltaVal]
  · intro z hz
    simp [deltaVal, hz]


private theorem finiteOfOperator {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C) (T : Operator G)
    (hN : ‖T‖ ≤ C) (hT : ∀ x y, T (delta y) x = a (x * y⁻¹)) :
    finiteBound a C := by
  classical
  intro R S c
  let f : H G := ∑ y ∈ S, c y • delta y
  have hf (x : G) : f x = if x ∈ S then c x else 0 := by
    simp only [f, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, deltaVal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hfNorm : ‖f‖ ^ 2 = ∑ y ∈ S, ‖c y‖ ^ 2 := by
    rw [normSquareSum]
    calc
      _ = ∑ y ∈ S, ‖f y‖ ^ 2 :=
        (hasSum_sum_of_ne_finset_zero fun y hy => by simp [hf,hy]).tsum_eq
      _ = _ := Finset.sum_congr rfl fun y hy => by simp [hf,hy]
  have hApplied (x : G) : T f x = ∑ y ∈ S, c y * a (x * y⁻¹) := by
    change T (∑ y ∈ S, c y • delta y) x = _
    rw [map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, hT]
  have hs : Summable (fun x : G => ‖T f x‖ ^ 2) := by
    have hr := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T f)
    have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [he, Real.rpow_natCast] using hr.summable
  calc
    _ = ∑ x ∈ R, ‖T f x‖ ^ 2 := by simp only [hApplied]
    _ ≤ ∑' x : G, ‖T f x‖ ^ 2 := hs.sum_le_tsum _ fun x _ => sq_nonneg ‖T f x‖
    _ = ‖T f‖ ^ 2 := (normSquareSum (T f)).symm
    _ ≤ (C * ‖f‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr
      ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)))
    _ = _ := by rw [mul_pow, hfNorm]

private theorem sectionIff (a : G → ℂ) (C : ℝ) (hC : 0 ≤ C) :
    finiteBound a C ↔ ∃! T : Operator G,
      T ∈ groupVN G ∧ ‖T‖ ≤ C ∧ ∀ x y : G, T (delta y) x = a (x * y⁻¹) := by
  constructor
  · intro h
    obtain ⟨T,hN,hmat⟩ := makeOperator hC h
    have hT : T ∈ groupVN G := (VNiff T).mpr fun x y => by
      rw [hmat, hmat, inv_one, mul_one]
    refine ⟨T, ⟨hT,hN,hmat⟩, ?_⟩
    intro S hS
    exact byColumns S T fun x y => (hS.2.2 x y).trans (hmat x y).symm
  · rintro ⟨T, ⟨_,hN,hmat⟩, _⟩
    exact finiteOfOperator hC T hN hmat

end Probe
end OMA.S_mo_23984

theorem OMA.solution : type_of% @OMA.S_mo_23984.main := by
  intro G _
  exact ⟨OMA.S_mo_23984.VNiff, OMA.S_mo_23984.sectionIff⟩

