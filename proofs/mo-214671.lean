import OMAStatements.S_mo_214671
/-!
# Small normalized Mahler measure does not bound the number of real components

Source: https://mathoverflow.net/questions/214671 (a uniform component bound
in dimension two, as specified by the Lean statement).
Credit: @KirAnRumyantsev1

Take the product of linear factors with distinct positive integer roots
starting at two, and multiply by the polynomial Y^(2k) + 2. The latter is
strictly positive on real points and has norm between one and three on the
complex unit circle. It raises the degree without raising the common bound
on the logarithmic integral. No monomial factor is used to pad the degree.
-/
open Set MeasureTheory MvPolynomial
open scoped unitInterval BigOperators
namespace M214
open OMA.S_mo_214671
noncomputable section
abbrev P := MvPolynomial (Fin 2) ℤ
def Q (n k : ℕ) : P :=
  (∏ i : Fin n, (X 0 - C ((i.val : ℤ) + 2))) * (X 1 ^ (2*k) + C 2)
lemma reval (n k : ℕ) (x y : ℝ) :
  eval₂ (Int.castRingHom ℝ) ![x,y] (Q n k) =
  (∏ i : Fin n, (x - (i.val + 2 : ℝ))) * (y ^ (2*k) + 2) := by
  simp [Q]
lemma ceval (n k : ℕ) (x y : ℂ) :
  eval₂ (Int.castRingHom ℂ) ![x,y] (Q n k) =
  (∏ i : Fin n, (x - (i.val + 2 : ℂ))) * (y ^ (2*k) + 2) := by
  simp [Q]
lemma yPos (k : ℕ) (y : ℝ) : 0 < y ^ (2*k) + 2 := by
  rw [pow_mul]
  positivity
lemma rootTag {n k : ℕ} {x y : ℝ} (h : (x,y) ∈ torusZeros (Q n k)) :
  x ∈ range (fun i : Fin n => (i.val + 2 : ℝ)) := by
  have hh := h.2.2
  rw [reval] at hh
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp hh).resolve_right (yPos k y).ne')
  exact ⟨i,sub_eq_zero.mp hi |>.symm⟩
lemma pointMem {n k : ℕ} (i : Fin n) : ((i.val + 2 : ℝ), 1) ∈ torusZeros (Q n k) := by
  refine ⟨by positivity, one_ne_zero, ?_⟩
  rw [reval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]
lemma compInj (n k : ℕ) : Function.Injective
    (fun i : Fin n => connectedComponentIn (torusZeros (Q n k)) ((i.val + 2 : ℝ),1)) := by
  intro i j h
  dsimp only at h
  let T := connectedComponentIn (torusZeros (Q n k)) ((i.val + 2 : ℝ),1)
  have hc : IsPreconnected (Prod.fst '' T) := isPreconnected_connectedComponentIn.image _
    continuous_fst.continuousOn
  have hs : Prod.fst '' T ⊆ range (fun a : Fin n => (a.val + 2 : ℝ)) := by
    rintro z ⟨⟨x,y⟩,hp,rfl⟩
    exact rootTag (connectedComponentIn_subset _ _ hp)
  have hfin := (finite_range (fun a : Fin n => (a.val + 2 : ℝ))).subset hs
  have ha : (i.val + 2 : ℝ) ∈ Prod.fst '' T :=
    ⟨_, mem_connectedComponentIn (pointMem i), rfl⟩
  have hb : (j.val + 2 : ℝ) ∈ Prod.fst '' T := by
    refine ⟨((j.val + 2 : ℝ),1), ?_, rfl⟩
    change _ ∈ connectedComponentIn _ _
    rw [h]
    exact mem_connectedComponentIn (pointMem j)
  by_contra hn
  have hab : (i.val + 2 : ℝ) ≠ j.val + 2 := by
    intro he
    apply hn
    apply Fin.ext
    exact_mod_cast add_right_cancel he
  exact (hc.infinite_of_nontrivial ⟨_,ha,_,hb,hab⟩).not_finite hfin
lemma normTerm (x : ℂ) (hx : ‖x‖ = 1) (a : ℝ) (ha : 2 ≤ a) :
    1 ≤ ‖x - (a : ℂ)‖ ∧ ‖x - (a : ℂ)‖ ≤ 1 + a := by
  have hn : ‖(a : ℂ)‖ = a := by simp [abs_of_nonneg (by linarith : 0 ≤ a)]
  constructor
  · have h := norm_le_insert' (a : ℂ) x
    rw [hn, hx, norm_sub_rev] at h
    linarith
  · have h := norm_sub_le x (a : ℂ)
    rwa [hn,hx] at h
lemma normLast (y : ℂ) (hy : ‖y‖ = 1) (k : ℕ) :
    1 ≤ ‖y ^ (2*k) + 2‖ ∧ ‖y ^ (2*k) + 2‖ ≤ 3 := by
  have h : ‖y ^ (2*k)‖ = 1 := by rw [norm_pow,hy,one_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h3 := norm_le_insert' (2 : ℂ) (-y ^ (2*k))
  rw [h2, norm_neg, h, sub_neg_eq_add, add_comm (2 : ℂ)] at h3
  exact ⟨by linarith, by have hh := norm_add_le (y ^ (2*k)) (2 : ℂ); rw [h,h2] at hh; linarith⟩
lemma circleNorm (t : unitInterval) : ‖circlePoint t‖ = 1 := by
  simp [circlePoint, Complex.norm_exp]
lemma normBound (n k : ℕ) (t : unitInterval × unitInterval) :
    1 ≤ ‖eval₂ (Int.castRingHom ℂ) ![circlePoint t.1,circlePoint t.2] (Q n k)‖ ∧
    ‖eval₂ (Int.castRingHom ℂ) ![circlePoint t.1,circlePoint t.2] (Q n k)‖ ≤ (n + 3 : ℝ)^n * 3 := by
  rw [ceval, norm_mul, norm_prod]
  obtain ⟨hl,hh⟩ := normLast _ (circleNorm t.2) k
  have hi (i : Fin n) : 1 ≤ ‖circlePoint t.1 - (i.val + 2 : ℂ)‖ ∧
      ‖circlePoint t.1 - (i.val + 2 : ℂ)‖ ≤ (n + 3 : ℝ) := by
    have h := normTerm _ (circleNorm t.1) (i.val + 2) (by have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _; linarith)
    push_cast at h
    exact ⟨h.1, h.2.trans (by
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      linarith)⟩
  constructor
  · exact one_le_mul_of_one_le_of_one_le (Finset.one_le_prod fun i _ => (hi i).1) hl
  · apply mul_le_mul _ hh (norm_nonneg _) (by positivity)
    simpa using Finset.prod_le_prod (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => norm_nonneg _)
      (fun i _ => (hi i).2)
lemma degreeBound (n k : ℕ) (hk : 0 < k) : 2*k ≤ (Q n k).totalDegree := by
  let A : P := ∏ i : Fin n, (X 0 - C ((i.val : ℤ) + 2))
  let B : P := X 1 ^ (2*k) + C 2
  have hb : B.totalDegree = 2*k := by
    unfold B
    rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    rw [totalDegree_C, totalDegree_X_pow]
    omega
  have hz : Q n k ≠ 0 := by
    intro he
    have hh := (normBound n k (0,0)).1
    simp [he] at hh
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hh
  change 2*k ≤ (A*B).totalDegree
  have hab : A * B ≠ 0 := hz
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab), hb]
  omega

lemma contLog (n k : ℕ) : Continuous (logValue (Q n k)) := by
  have hc : Continuous circlePoint := by unfold circlePoint; fun_prop
  have hv : Continuous (fun t : unitInterval × unitInterval =>
      eval₂ (Int.castRingHom ℂ) ![circlePoint t.1, circlePoint t.2] (Q n k)) := by
    simp only [ceval]
    fun_prop
  exact hv.norm.log (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (normBound n k t).1))

lemma logIntegral (n k : ℕ) :
    0 ≤ ∫ t, logValue (Q n k) t ∧
    (∫ t, logValue (Q n k) t) ≤ Real.log ((n + 3 : ℝ)^n * 3) := by
  have hi := (contLog n k).integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  constructor
  · apply integral_nonneg
    intro t
    exact Real.log_nonneg (normBound n k t).1
  · have hh := integral_mono hi (integrable_const (Real.log ((n + 3 : ℝ)^n * 3)))
      (fun t => Real.log_le_log (lt_of_lt_of_le zero_lt_one (normBound n k t).1)
        (normBound n k t).2)
    simpa using hh
end
end M214
open M214 OMA.S_mo_214671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214671.main) := by
  rintro ⟨ε,N,hε,h⟩
  let n := N+1
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (Real.log ((n + 3 : ℝ)^n * 3) / ε))
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk0 : 0 < k := by exact_mod_cast zero_lt_one.trans hk1
  have hb := degreeBound n k hk0
  have hd : 0 < (Q n k).totalDegree := by omega
  have hD : 0 < ((Q n k).totalDegree : ℝ) := by exact_mod_cast hd
  have hD' : (2 : ℝ) * k ≤ (Q n k).totalDegree := by exact_mod_cast hb
  have hlog := logIntegral n k
  have ht := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  refine h (Q n k) hd
    ((contLog n k).integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _))
    (div_nonneg hlog.1 hD.le) ?_ (fun i => ((i.val + 2 : ℝ),1))
    (fun i => pointMem i) (compInj n k)
  apply (div_lt_iff₀ hD).mpr
  exact hlog.2.trans_lt (ht.trans_le (by nlinarith))
