import OMAStatements.S_mo_457722

open scoped Quaternion
open MeasureTheory

namespace OMA.S_mo_457722

noncomputable section

def mkU (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=1) : K := by
  let q : ℍ := ⟨a,b,c,d⟩
  refine ⟨q, ?_⟩
  have hq : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_def']; exact h
  exact Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, hq]; rfl,
    by rw [Quaternion.self_mul_star, hq]; rfl⟩

def phase (z : ℂ) (h : Complex.normSq z = 1) : K :=
  mkU z.re z.im 0 0 (by simpa [Complex.normSq_apply, pow_two] using h)

lemma phase_left (q : K) (z : ℂ) (h : Complex.normSq z = 1) :
    α (phase z h * q) = z * α q ∧ β (phase z h * q) = z * β q := by
  constructor <;> apply Complex.ext
  all_goals
    simp only [α, β, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Submonoid.coe_mul]
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [phase, mkU] <;> ring

lemma phase_right (q : K) (z : ℂ) (h : Complex.normSq z = 1) :
    α (q * phase z h) = z * α q ∧ β (q * phase z h) = star z * β q := by
  constructor <;> apply Complex.ext
  all_goals
    simp only [α, β, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Submonoid.coe_mul]
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [phase, mkU] <;> ring

lemma mix_left (q : K) (u v : ℝ) (h : u^2+v^2=1) :
    α (mkU u 0 v 0 (by simpa using h) * q) = (u : ℂ) * α q - (v : ℂ) * star (β q) := by
  apply Complex.ext
  all_goals
    simp only [α, β, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Submonoid.coe_mul]
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul]
    simp [mkU] <;> ring

lemma moment_eq_zero_of_phase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (f : X → ℂ)
    (z : ℂ) (hz : z ≠ 1) (hcov : ∀ x, f (T x) = z * f x) :
    (∫ x, f x ∂μ) = 0 := by
  have heq : (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := hT.integral_comp' f
  simp_rw [hcov] at heq
  rw [integral_const_mul] at heq
  have hm : (z - 1) * (∫ x, f x ∂μ) = 0 := by
    rw [sub_mul, one_mul, heq, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hz)

lemma root_phase_for_difference (A B : ℕ) (h : A ≠ B) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z^A * (star z)^B = -1 := by
  let t : ℝ := Real.pi / ((A:ℝ) - B)
  let w : ℂ := (t : ℂ) * Complex.I
  let z := Complex.exp w
  have hw : w.re = 0 := by simp [w, Complex.mul_re]
  have hstar : star z = Complex.exp (-w) := by
    change starRingEnd ℂ (Complex.exp w) = _
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [hw]
  refine ⟨z, ?_, ?_⟩
  · rw [← Complex.sq_norm, show z = Complex.exp w from rfl, Complex.norm_exp, hw, Real.exp_zero]
    norm_num
  · rw [hstar, show z = Complex.exp w from rfl, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    have ht : ((A:ℂ) - B) * (t : ℂ) = Real.pi := by
      exact_mod_cast (show ((A:ℝ) - B) * t = Real.pi by
        dsimp [t]
        have hr : (A:ℝ) ≠ B := by exact_mod_cast h
        field_simp [sub_ne_zero.mpr hr])
    have he : (A:ℂ) * w + (B:ℂ) * (-w) = (Real.pi : ℂ) * Complex.I := by
      calc
        _ = (((A:ℂ)-B) * (t:ℂ)) * Complex.I := by dsimp [w]; ring
        _ = _ := by rw [ht]
    rw [he, Complex.exp_pi_mul_I]

def raw (a b c d : ℕ) (q : K) : ℂ :=
  α q ^ a * (star (α q)) ^ b * β q ^ c * (star (β q)) ^ d

lemma raw_left (a b c d : ℕ) (q : K) (z : ℂ) (h : Complex.normSq z = 1) :
    raw a b c d (phase z h * q) =
      (z^(a+c) * (star z)^(b+d)) * raw a b c d q := by
  unfold raw
  rw [(phase_left q z h).1, (phase_left q z h).2]
  simp only [star_mul, starRingEnd_apply, mul_pow, pow_add]
  ring

lemma raw_right (a b c d : ℕ) (q : K) (z : ℂ) (h : Complex.normSq z = 1) :
    raw a b c d (q * phase z h) =
      (z^(a+d) * (star z)^(b+c)) * raw a b c d q := by
  unfold raw
  rw [(phase_right q z h).1, (phase_right q z h).2]
  simp only [star_mul, star_star, starRingEnd_apply, mul_pow, pow_add]
  ring

theorem haar_univ : haar Set.univ = 1 := by
  unfold haar
  exact Measure.haarMeasure_self

lemma right_pres (g : K) : MeasurePreserving (MeasurableEquiv.mulRight g) haar haar := by
  letI : haar.IsHaarMeasure := by unfold haar; infer_instance
  let f : K → K := (· * g)
  have hf : Measurable f := measurable_mul_const g
  letI : (Measure.map f haar).IsHaarMeasure := by
    change (Measure.map (· * g) haar).IsHaarMeasure
    infer_instance
  refine ⟨hf, ?_⟩
  change Measure.map f haar = haar
  unfold haar at ⊢
  symm
  apply (Measure.haarMeasure_eq_iff _ _).mpr
  change Measure.map f haar Set.univ = 1
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, haar_univ]

lemma vanishing (a b c d : ℕ) (hn : ¬ (a = b ∧ c = d)) : (∫ q, raw a b c d q ∂haar) = 0 := by
  letI : haar.IsHaarMeasure := by unfold haar; infer_instance
  by_cases h : a+c = b+d
  · have hh : a+d ≠ b+c := by
      intro hh
      apply hn
      omega
    obtain ⟨z,hz,he⟩ := root_phase_for_difference (a+d) (b+c) hh
    let T := MeasurableEquiv.mulRight (phase z hz)
    have hT : MeasurePreserving T haar haar := right_pres _
    apply moment_eq_zero_of_phase T hT (raw a b c d) (-1) (by norm_num)
    intro q
    change raw a b c d (q * phase z hz) = _
    rw [raw_right, he]
  · obtain ⟨z,hz,he⟩ := root_phase_for_difference (a+c) (b+d) h
    let T := MeasurableEquiv.mulLeft (phase z hz)
    have hT : MeasurePreserving T haar haar := measurePreserving_mul_left _ _
    apply moment_eq_zero_of_phase T hT (raw a b c d) (-1) (by norm_num)
    intro q
    change raw a b c d (phase z hz * q) = _
    rw [raw_left, he]

local instance : haar.IsHaarMeasure := by unfold haar; infer_instance

lemma contα : Continuous α := by
  have he : α = fun q : K => ((q : ℍ).re : ℂ) + ((q : ℍ).imI : ℂ) * Complex.I := by
    funext q
    exact (Complex.re_add_im (α q)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp continuous_subtype_val)).mul continuous_const)

lemma contβ : Continuous β := by
  have he : β = fun q : K => ((q : ℍ).imJ : ℂ) + ((q : ℍ).imK : ℂ) * Complex.I := by
    funext q
    exact (Complex.re_add_im (β q)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp continuous_subtype_val)).mul continuous_const)

lemma raw_integrable (a b c d : ℕ) : Integrable (raw a b c d) haar := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((contα.pow a).mul ((continuous_star.comp contα).pow b)).mul (contβ.pow c)).mul
      ((continuous_star.comp contβ).pow d)
  · exact HasCompactSupport.of_compactSpace _

lemma normSum (q : K) :
    α q * star (α q) + β q * star (β q) = 1 := by
  have hq : Quaternion.normSq (q : ℍ) = 1 := congrArg (fun x : ℍ => x.re) <|
    (Quaternion.self_mul_star (q : ℍ)).symm.trans (Unitary.mem_iff.mp q.property).2
  rw [Quaternion.normSq_def'] at hq
  apply Complex.ext
  · simp [α, β, Complex.mul_re, pow_two] at *
    nlinarith
  · simp [α, β, Complex.mul_im]
    ring

def rotMon (n : ℕ) (t : ℝ) (q : K) : ℂ :=
  let w := α q + (t : ℂ) * star (β q)
  w^n * (star w)^n

lemma scaled_rot (n : ℕ) (t : ℝ) :
    (∫ q, rotMon n t q ∂haar) = ((1 : ℂ) + (t : ℂ)^2)^n * ∫ q, raw n n 0 0 q ∂haar := by
  let d := Real.sqrt (1 + t^2)
  have dp : 0 < d := Real.sqrt_pos.2 (by positivity)
  have de : d^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  let u := d⁻¹
  let v := -(t / d)
  have huv : u^2+v^2 = 1 := by
    dsimp [u,v]
    field_simp [dp.ne']
    linarith
  let g := mkU u 0 v 0 (by simpa using huv)
  let T := MeasurableEquiv.mulLeft g
  have hT : MeasurePreserving T haar haar := measurePreserving_mul_left _ _
  have hx : ∀ q : K, rotMon n t q = ((1 : ℂ) + (t : ℂ)^2)^n * raw n n 0 0 (T q) := by
    intro q
    have hm : (d : ℂ) * α (T q) = α q + (t : ℂ) * star (β q) := by
      change (d : ℂ) * α (g*q) = _
      rw [mix_left q u v huv]
      dsimp [u,v]
      push_cast
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
      field_simp [hd] <;> ring
    unfold rotMon raw
    dsimp only
    rw [← hm]
    simp only [star_mul, Complex.star_def, map_pow, pow_zero, mul_one, Complex.conj_ofReal, mul_pow]
    rw [show (1 : ℂ) + (t : ℂ)^2 = (d : ℂ)^2 by exact_mod_cast de.symm, show ((d : ℂ)^2)^n = (d : ℂ)^n * (d : ℂ)^n by rw [pow_two, mul_pow]]
    ring
  simp_rw [hx]
  rw [integral_const_mul, hT.integral_comp' (raw n n 0 0)]


def coeffTerm (n a b : ℕ) (t : ℝ) : ℂ :=
  (n.choose a : ℂ) * (n.choose b : ℂ) * (t : ℂ)^(a+b)

lemma rot_expand (n : ℕ) (t : ℝ) (q : K) :
    rotMon n t q = ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
        coeffTerm n a b t * raw (n-a) (n-b) b a q := by
  unfold rotMon
  dsimp only
  simp only [star_add, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm (α q), add_pow, add_comm ((starRingEnd ℂ) (α q)), add_pow,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [coeffTerm, raw, mul_pow, pow_add, Complex.star_def]
  rw [show (starRingEnd ℂ) ((starRingEnd ℂ) (β q)) = β q from star_star _]
  ring

def mnt (n a : ℕ) : ℂ := ∫ q, raw (n-a) (n-a) a a q ∂haar

lemma rot_int (n : ℕ) (t : ℝ) :
    (∫ q, rotMon n t q ∂haar) =
      ∑ a ∈ Finset.range (n+1), (n.choose a : ℂ)^2 * mnt n a * (t : ℂ)^(2*a) := by
  simp_rw [rot_expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single a]
      · simp only [coeffTerm, mnt, two_mul, pow_two]
        ring
      · intro b hb hba
        rw [vanishing, mul_zero]
        exact fun h => hba h.2
      · exact fun h => False.elim (h ha)
    · intro b hb
      exact (raw_integrable _ _ _ _).const_mul _
  · intro a ha
    exact integrable_finsetSum _ (fun b hb => (raw_integrable _ _ _ _).const_mul _)


open scoped BigOperators
open Polynomial
lemma even_power_coeffs (n : ℕ) (f g : ℕ → ℂ)
    (h : ∀ t : ℝ, (∑ a ∈ Finset.range (n+1), f a * (t : ℂ)^(2*a)) =
      ∑ a ∈ Finset.range (n+1), g a * (t : ℂ)^(2*a)) :
    ∀ a ≤ n, f a = g a := by
  let P (F : ℕ → ℂ) : ℂ[X] := ∑ a ∈ Finset.range (n+1), monomial (2*a) (F a)
  have he : P f = P g := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective : (Set.range ((↑) : ℝ → ℂ)).Infinite).mono ?_
    rintro z ⟨t,rfl⟩
    simpa [P, eval_finset_sum, eval_monomial] using h t
  have hc (F : ℕ → ℂ) (a : ℕ) (ha : a ≤ n) : (P F).coeff (2*a) = F a := by
    simp only [P, finset_sum_coeff]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      rw [coeff_monomial]
      simp [show 2*b ≠ 2*a by omega]
    · intro hh
      exact False.elim (hh (Finset.mem_range.mpr (by omega)))
  intro a ha
  rw [← hc f a ha, ← hc g a ha, he]

lemma normalized_balanced_moment (n : ℕ) (m : ℕ → ℂ) (c : ℂ)
    (inv : ∀ a ≤ n, (n.choose a : ℂ) * m a = c)
    (norm : ∑ a ∈ Finset.range (n+1), (n.choose a : ℂ) * m a = 1) :
    c = 1 / (n+1 : ℂ) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  apply (eq_div_iff hn).mpr
  calc
    _ = ∑ _ ∈ Finset.range (n+1), c := by simp [mul_comm]
    _ = ∑ a ∈ Finset.range (n+1), (n.choose a : ℂ) * m a :=
       Finset.sum_congr rfl fun a ha =>
         (inv a (by have := Finset.mem_range.mp ha; omega)).symm
    _ = 1 := norm

lemma mnt_inv (n a : ℕ) (ha : a ≤ n) : (n.choose a : ℂ) * mnt n a = mnt n 0 := by
  have H := even_power_coeffs n (fun j => (n.choose j : ℂ)^2 * mnt n j)
      (fun j => (n.choose j : ℂ) * mnt n 0) ?_ a ha
  · have hn : (n.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_ne_zero ha)
    apply mul_left_cancel₀ hn
    calc
      _ = (n.choose a : ℂ)^2 * mnt n a := by ring
      _ = _ := H
  · intro t
    rw [← rot_int, scaled_rot, ← show mnt n 0 = ∫ q, raw n n 0 0 q ∂haar by simp [mnt]]
    rw [add_comm (1 : ℂ), add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [one_pow, mul_one]
    rw [← pow_mul]
    ring

lemma mnt_norm (n : ℕ) : ∑ a ∈ Finset.range (n+1), (n.choose a : ℂ) * mnt n a = 1 := by
  simp only [mnt, ← integral_const_mul]
  rw [← integral_finsetSum]
  · have hp (q : K) :
        (∑ a ∈ Finset.range (n+1), (n.choose a : ℂ) * raw (n-a) (n-a) a a q) = 1 := by
      calc
        _ = (β q * star (β q) + α q * star (α q))^n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro a ha
          simp only [mul_pow, raw]
          ring
        _ = 1 := by rw [add_comm, normSum, one_pow]
    simp_rw [hp]
    rw [integral_const, Measure.real, haar_univ, ENNReal.toReal_one, one_smul]
  · intro a ha
    exact (raw_integrable _ _ _ _).const_mul _

lemma balanced (a b : ℕ) :
    (∫ q, raw a a b b q ∂haar) = (a.factorial : ℂ) * b.factorial / (a+b+1).factorial := by
  let n := a+b
  have hb : b ≤ n := by omega
  have he : mnt n b = ∫ q, raw a a b b q ∂haar := by simp [mnt,n]
  have h := mnt_inv n b hb
  rw [normalized_balanced_moment n (mnt n) (mnt n 0) (mnt_inv n) (mnt_norm n), he] at h
  have hn : (n.choose b : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_ne_zero hb)
  have hc : (n.choose b : ℂ) * b.factorial * a.factorial = n.factorial := by
    exact_mod_cast (show n.choose b * b.factorial * a.factorial = n.factorial by
      simpa [n] using Nat.choose_mul_factorial_mul_factorial hb)
  apply mul_left_cancel₀ hn
  rw [h]
  rw [show (a+b+1).factorial = (n+1)*n.factorial by exact Nat.factorial_succ n]
  push_cast
  have nf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have nn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hc' : (n.choose b : ℂ) * a.factorial * b.factorial = n.factorial := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hc
  rw [← mul_div_assoc, ← mul_assoc, hc']
  field_simp [nf, nn]


def coords (q : K) (j : Fin 4) : ℂ :=
  ![α q, star (α q), β q, star (β q)] j

lemma coeff_eval_phi {n : ℕ} (i j : Fin (n+1)) (q : K) :
    MvPolynomial.eval (coords q) (formalPhi i j) = phi i j q := by
  let f := MvPolynomial.eval (coords q)
  unfold formalPhi phi
  rw [← Polynomial.coeff_map]
  simp [f, coords]

lemma eval_support (p : MvPolynomial (Fin 4) ℂ) (q : K) :
    MvPolynomial.eval (coords q) p =
      ∑ e ∈ p.support, p.coeff e * raw (e 0) (e 1) (e 2) (e 3) q := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, coords, raw, mul_assoc]

lemma integral_weight (e : Fin 4 →₀ ℕ) :
    (∫ q, raw (e 0) (e 1) (e 2) (e 3) q ∂haar) = weight e := by
  unfold weight
  split_ifs with h
  · rw [← h.1, ← h.2]
    exact balanced _ _
  · exact vanishing _ _ _ _ h

end
end OMA.S_mo_457722

open OMA.S_mo_457722

theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  intro n₀ n₁ n₂ i₀ j₀ i₁ j₁ i₂ j₂
  let p := formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂
  have he (q : K) : phi i₀ j₀ q * phi i₁ j₁ q * phi i₂ j₂ q = MvPolynomial.eval (coords q) p := by
    simp [p, coeff_eval_phi]
  simp_rw [he, eval_support]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_weight]
    rfl
  · intro e he
    exact (raw_integrable _ _ _ _).const_mul _
