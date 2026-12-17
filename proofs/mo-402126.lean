import OMAStatements.S_mo_402126
import Mathlib

/-! A geometric schedule with a finitely controlled ramp and an exactly repaired decreasing tail.
The rotating reference trajectories bound every average speed. Two constant velocities
on each arc give the required exact speed, and the integral contact recurrence
and continuity yield the final reunion. -/

section Guardian2200LowerSection
open MeasureTheory
open scoped BigOperators Interval
open OMA.S_mo_402126

namespace Guardian2200Lower

noncomputable def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

theorem dotCLM_nonexp (u v : Plane) (s : ℝ) (hs : 0 ≤ s)
    (hu : u.1^2 + u.2^2 = 1) (hv : v.1^2 + v.2^2 = s^2) :
    -s ≤ dot u v := by
  have hp : (dot u v)^2 + (u.1*v.2-u.2*v.1)^2 = (u.1^2+u.2^2)*(v.1^2+v.2^2) := by
    unfold dot
    ring
  rw [hu,hv,one_mul] at hp
  have hsq : (dot u v)^2 ≤ s^2 := by
    nlinarith only [hp, sq_nonneg (u.1*v.2-u.2*v.1)]
  have habs : |dot u v| ≤ s := (sq_le_sq₀ (abs_nonneg _) hs).mp (by simpa using hsq)
  exact (abs_le.mp habs).1

theorem rootDirections {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, (outwardDirection i).1) = 0 ∧
    (∑ i : Fin n, (outwardDirection i).2) = 0 := by
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)
  have hn0 : n ≠ 0 := by omega
  have hzn : z ≠ 1 := by
    intro hz
    have hx := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) hn0).mp (by simpa [z] using hz)
    have := Nat.dvd_one.mp hx
    omega
  have hzpow (k : ℕ) :
      z^k = Complex.exp (↑(2 * Real.pi * (k:ℝ) / (n:ℝ)) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp [Nat.cast_ne_zero.mpr hn0]
    <;> ring
  have hzN : z^n = 1 := by
    rw [hzpow n]
    have hne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [mul_div_cancel_right₀ _ hne]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hs0 : (∑ i : Fin n, z ^ (i:ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hzn)
    rw [geom_sum_mul, hzN, sub_self]
  constructor
  · have heq (i : Fin n) : (outwardDirection i).1 = (z^(i:ℕ)).re := by
      rw [hzpow, Complex.exp_ofReal_mul_I_re]
      rfl
    simpa only [← heq, map_sum, Complex.reCLM_apply, Complex.zero_re] using
      congrArg Complex.reCLM hs0
  · have heq (i : Fin n) : (outwardDirection i).2 = (z^(i:ℕ)).im := by
      rw [hzpow, Complex.exp_ofReal_mul_I_im]
      rfl
    simpa only [← heq, map_sum, Complex.imCLM_apply, Complex.zero_im] using
      congrArg Complex.imCLM hs0

theorem directionUnit {n : ℕ} (i : Fin n) :
    (outwardDirection i).1^2+(outwardDirection i).2^2=1 := by
  simp only [outwardDirection]
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

noncomputable def dotMap (u : Plane) : Plane →L[ℝ] ℝ :=
  u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem dotMap_apply (u v : Plane) : dotMap u v = dot u v := by
  simp [dotMap, dot, smul_eq_mul]

theorem sumDotVelocity {n : ℕ} (u : Fin n → Plane) (v : Plane) (r : Option (Fin n)) (s : ℝ)
    (hs : 0 ≤ s) (hu : ∀ i, (u i).1^2+(u i).2^2=1) (hv : v.1^2+v.2^2=s^2) :
    (n:ℝ)-1-s ≤ ∑ i : Fin n, dot (u i) (if r=some i then v else u i) := by
  classical
  have hself (i) : dot (u i) (u i) = 1 := by simpa [dot, pow_two] using hu i
  cases r with
  | none =>
    simp only [reduceCtorEq, if_false, hself, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  | some j =>
    have hdot := dotCLM_nonexp (u j) v s hs (hu j) hv
    have heq : (∑ i : Fin n, dot (u i) (if some j=some i then v else u i)) =
        (n:ℝ)-1 + dot (u j) v := by
      have hrs (i : Fin n) :
          dot (u i) (if some j=some i then v else u i) =
            1 + if i=j then dot (u j) v - 1 else 0 := by
        by_cases hij : i=j
        · subst i; simp
        · simp [hij, Ne.symm hij, hself]
      simp_rw [hrs]
      rw [Finset.sum_add_distrib]
      simp
      ring
    rw [heq]
    linarith

theorem sharpLower {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (h : canReunite n s) :
    (n:ℝ)-1 < s := by
  classical
  obtain ⟨hs, T, v, carry, hT, _, hInt, hspeed, _, meet, hmeet⟩ := h
  have hsumm := rootDirections hn
  have hmeets : (∑ i : Fin n, dot (outwardDirection i) meet) = 0 := by
    simp only [dot, Finset.sum_add_distrib, ← Finset.sum_mul, hsumm.1, hsumm.2, zero_mul, add_zero]
  let f (i : Fin n) (t : ℝ) := dot (outwardDirection i) (starVelocity v carry i t)
  have hfInt (i) : IntervalIntegrable (f i) volume 0 T := by
    constructor
    · simpa only [f, MeasureTheory.IntegrableOn, Function.comp_apply, dotMap_apply] using (dotMap (outwardDirection i)).integrable_comp (hInt i).1
    · simpa only [f, MeasureTheory.IntegrableOn, Function.comp_apply, dotMap_apply] using (dotMap (outwardDirection i)).integrable_comp (hInt i).2
  have hvInt : IntervalIntegrable (fun t => ∑ i : Fin n, f i t) volume 0 T :=
    by
      have heq : (fun t => ∑ i : Fin n, f i t) = ∑ i : Fin n, f i := by
        funext t
        simp only [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ (fun i _ => hfInt i)
  have hm : (∫ t in 0..T, (n:ℝ) - 1 - s) ≤ ∫ t in 0..T, ∑ i : Fin n, f i t := by
    apply intervalIntegral.integral_mono_ae_restrict hT.le intervalIntegrable_const hvInt
    filter_upwards [hspeed] with t ht
    exact sumDotVelocity outwardDirection (v t) (carry t) s hs directionUnit ht
  have hEqInt (i : Fin n) : (∫ t in 0..T, f i t) = dot (outwardDirection i) meet - 1 := by
    have hC := (dotMap (outwardDirection i)).intervalIntegral_comp_comm (hInt i)
    change (∫ t in 0..T, dot (outwardDirection i) (starVelocity v carry i t)) = _
    simp only [dotMap_apply] at hC
    rw [hC]
    have hMi := hmeet i
    unfold starPosition at hMi
    rw [← hMi]
    simp only [dot, Prod.fst_add, Prod.snd_add, mul_add]
    have hu := directionUnit i
    nlinarith only [hu]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hfInt i)] at hm
  simp only [hEqInt, Finset.sum_sub_distrib, hmeets, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, zero_sub, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hm
  by_contra! hbad
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbad' : 0 ≤ (n:ℝ) - 1 - s := by linarith
  nlinarith only [hm, mul_nonneg hT.le hbad', hnpos]


end Guardian2200Lower
end Guardian2200LowerSection

section Guardian2200ExpandedSection
namespace Guardian2200Pilot

noncomputable def tnorm (q : ℝ) : ℝ := (1 - q) / (1 + q)

theorem tnorm_mul_le (a b : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    tnorm (a*b) ≤ tnorm a + tnorm b := by
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1+b := by linarith
  have h₃ : 0 < 1+a*b := by positivity
  have h₄ : 0 < (1+a)*(1+b) := mul_pos h₁ h₂
  have hab : a*b ≤ 1 := by
    calc a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha₁ hb₀
         _ ≤ 1 := by simpa using hb₁
  have h₅ : 0 ≤ (1-a)*(1-b)*(1-a*b) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁)) (sub_nonneg.mpr hab)
  unfold tnorm
  rw [div_add_div _ _ (ne_of_gt h₁) (ne_of_gt h₂), div_le_div_iff₀ h₃ h₄]
  nlinarith only [h₅]

theorem tnorm_pow_le (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (m : ℕ) :
    tnorm (a^m) ≤ (m : ℝ) * tnorm a := by
  induction m with
  | zero => simp [tnorm]
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (tnorm_mul_le _ _ (pow_nonneg ha₀ _) (pow_le_one₀ ha₀ ha₁) ha₀ ha₁).trans
      (add_le_add_left ih _)

theorem ratio_mono (x X c : ℝ) (hx : 0 < x) (hX : x ≤ X)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    X/(X+c) * ((x+c)/x) ≤ X/(X+1) * ((x+1)/x) := by
  have hXp : 0 < X := hx.trans_le hX
  have h₁ : 0 < X+c := by linarith
  have h₂ : 0 < X+1 := by positivity
  have hp : 0 ≤ (1-c)*(X-x) := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hX)
  have h₃ : (x+c)/(X+c) ≤ (x+1)/(X+1) := by
    rw [div_le_div_iff₀ h₁ h₂]
    nlinarith only [hp]
  calc
    X/(X+c) * ((x+c)/x) = (X/x) * ((x+c)/(X+c)) := by
      field_simp [ne_of_gt hx, ne_of_gt h₁]
    _ ≤ (X/x) * ((x+1)/(X+1)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = X/(X+1) * ((x+1)/x) := by
      field_simp [ne_of_gt hx, ne_of_gt h₂]

noncomputable def spread (q : ℝ) : ℝ := (1-q)^2/(4*q)

theorem spread_monotone (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    spread a ≤ spread b := by
  have hpa : 0 < a := hb.trans_le hba
  have hsq : (1-a)^2 ≤ (1-b)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ 2-a-b by linarith)]
  unfold spread
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (1-a)^2 * (4*b) ≤ (1-b)^2 * (4*b) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ ≤ (1-b)^2 * (4*a) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem spread_frac (a : ℝ) (ha : 0 < a) :
    spread a / (spread a + 1) = tnorm a ^ 2 := by
  unfold spread tnorm
  have h1 : 1+a ≠ 0 := by linarith
  have h2 : 4*a ≠ 0 := by positivity
  have h3 : (1-a)^2 + 4*a ≠ 0 := by nlinarith [sq_nonneg (1-a)]
  field_simp [h1, h2, h3]
  ring

theorem geometricSpeed_sq_bound (m : ℕ) (hm : 1 ≤ m) (q c : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    spread (q^m)/(spread (q^m)+c) * ((spread q+c)/spread q) ≤ (m : ℝ)^2 := by
  have hx : 0 < spread q := by
    unfold spread
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hq₁)) (by positivity)
  have hqp : 0 < q^m := pow_pos hq₀ _
  have hqq : q^m ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀.le hq₁.le) hq₀.le).trans_eq (one_mul q)
  have hX := spread_monotone q (q^m) hqp hqq hq₁.le
  have hp : 0 < tnorm q := by unfold tnorm; exact div_pos (sub_pos.mpr hq₁) (by positivity)
  have hp' : 0 ≤ tnorm (q^m) := by
    unfold tnorm
    exact div_nonneg (sub_nonneg.mpr (hqq.trans hq₁.le)) (by positivity)
  have hbound : tnorm (q^m)^2 ≤ ((m:ℝ)*tnorm q)^2 := by
    have hh := tnorm_pow_le q hq₀.le hq₁.le m
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (m:ℝ)*tnorm q+tnorm (q^m) by positivity)]
  have hf : (spread q+1)/spread q = 1/(tnorm q)^2 := by
    rw [← spread_frac q hq₀]
    field_simp [ne_of_gt hx, (show spread q+1 ≠ 0 by linarith)]
  apply (ratio_mono _ _ _ hx hX hc₀ hc₁).trans
  rw [spread_frac _ hqp, hf, mul_one_div, div_le_iff₀ (by positivity)]
  simpa [mul_pow] using hbound

abbrev P := ℝ × ℝ

def det (u v : P) : ℝ := u.1*v.2 - u.2*v.1

theorem phaseControls (u v z : P) (h : det u v ≠ 0) :
    ∃ a b : ℝ, a * u.1 + b * v.1 = z.1 ∧ a * u.2 + b * v.2 = z.2 := by
  refine ⟨(z.1*v.2-z.2*v.1)/(det u v), (u.1*z.2-u.2*z.1)/(det u v), ?_, ?_⟩
  all_goals
    field_simp [h]
    unfold det
    ring

theorem localTimingImpulse (e_old e_next e_old' e_next' s_old s_next s_old' s_next'
    u v δ : ℝ)
    (heq_old : e_old' = e_old + u*(s_old' - s_old))
    (heq_next : e_next' = e_next + v*(s_next' - s_next))
    (h0 : e_old = 0) (h1 : e_next = e_old')
    (h2 : s_old' - s_old = δ) (h3 : s_next' - s_next = -δ) :
    e_next' = (u-v)*δ := by
  rw [heq_next, h1, heq_old, h0, h2, h3]
  ring

theorem phaseErrorRemains (m : ℕ) (e : ℕ → ℝ) (j : ℕ)
    (h : ∀ i ≥ j, e (i+m) = e i) (r : ℕ) :
    e (j+r*m) = e j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (h _ (Nat.le_add_right _ _)).trans ih

theorem oneStepExactContact (Pj Pjm uj tj tjm qj qjm : ℝ)
    (h : Pjm = Pj + uj*(qjm-qj)) (ht : tjm = qjm) :
    Pj + uj*(tj-qj) + uj*(tjm-tj) = Pjm := by
  rw [h, ht]
  ring

def rot (c s : ℝ) (v : P) : P := (c*v.1 - s*v.2, s*v.1 + c*v.2)

theorem determinant_rotation (c s : ℝ) (v : P) :
    det v (rot c s v) = s*(v.1^2+v.2^2) := by
  unfold det rot
  dsimp
  ring

theorem controlForRotatedPhases (c s : ℝ) (v z : P)
    (hs : s ≠ 0) (hv : 0 < v.1^2+v.2^2) :
    ∃ a b : ℝ, a * v.1 + b * (rot c s v).1 = z.1 ∧
       a * v.2 + b * (rot c s v).2 = z.2 := by
  apply phaseControls
  rw [determinant_rotation]
  exact mul_ne_zero hs (ne_of_gt hv)

theorem twoVelocityConstantSpeed (a b s : ℝ) (h : a^2+b^2 ≤ s^2) :
    ∃ x y : ℝ,
      (a+x)^2+(b+y)^2=s^2 ∧ (a-x)^2+(b-y)^2=s^2 := by
  by_cases hr : a^2+b^2 = 0
  · have ha : a = 0 := by nlinarith only [hr, sq_nonneg b, sq_nonneg (a-1), sq_nonneg (a+1)]
    have hb : b = 0 := by nlinarith only [hr, sq_nonneg a, sq_nonneg (b-1), sq_nonneg (b+1)]
    exact ⟨s,0,by simp [ha,hb],by simp [ha,hb]⟩
  · have hrp : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let r := Real.sqrt ((s^2-(a^2+b^2))/(a^2+b^2))
    have hq : 0 ≤ (s^2-(a^2+b^2))/(a^2+b^2) :=
      div_nonneg (sub_nonneg.mpr h) hrp.le
    have hrsq : r^2*(a^2+b^2) = s^2-(a^2+b^2) := by
      dsimp [r]
      rw [Real.sq_sqrt hq, div_mul_cancel₀ _ hr]
    refine ⟨-r*b,r*a,?_,?_⟩ <;> nlinarith only [hrsq]

theorem marginForTimingRepair {E : Type*} [NormedAddCommGroup E]
    (P Q P' Q' : E) (m s τ τ' a b ρ : ℝ)
    (hs : 0 ≤ s) (hbase : ‖Q-P‖ ≤ m*τ) (ha : ‖P'-P‖ ≤ a) (hb : ‖Q'-Q‖ ≤ b)
    (ht : τ-ρ ≤ τ') (hbudget : a+b+s*ρ ≤ (s-m)*τ) :
    ‖Q'-P'‖ ≤ s*τ' := by
  have hsplit : Q'-P' = ((Q'-Q) + (Q-P)) + (P-P') := by abel
  have hflip : ‖P-P'‖ ≤ a := by simpa only [norm_sub_rev] using ha
  have hbound : ‖Q'-P'‖ ≤ b+m*τ+a := by
    rw [hsplit]
    calc
      ‖(Q'-Q)+(Q-P)+(P-P')‖ ≤ ‖(Q'-Q)+(Q-P)‖+‖P-P'‖ := norm_add_le _ _
      _ ≤ (‖Q'-Q‖+‖Q-P‖)+‖P-P'‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ b+m*τ+a := by linarith
  have ht' := mul_le_mul_of_nonneg_left ht hs
  nlinarith only [hbound, hbudget, ht']

def oneImpulse (k : ℕ) (δ : ℝ) (i : ℕ) : ℝ := if i = k then δ else 0

theorem lastingTimingImpulse (m k : ℕ) (hm : 0 < m) (hk : m ≤ k)
    (e v : ℕ → ℝ) (δ : ℝ) (h₀ : e (k-m) = 0)
    (h : ∀ j, e (j+m) =
      e j + v j * (oneImpulse k δ (j+m) - oneImpulse k δ j))
    (r : ℕ) : e (k+m+r*m) = (v (k-m) - v k)*δ := by
  have hfirst := h (k-m)
  rw [Nat.sub_add_cancel hk, h₀] at hfirst
  simp only [oneImpulse, if_true, if_neg (show k-m ≠ k by omega),
    sub_zero, zero_add] at hfirst
  have hnext := h k
  rw [hfirst] at hnext
  simp only [oneImpulse, if_true, if_neg (show k+m ≠ k by omega), zero_sub] at hnext
  have hbase : e (k+m) = (v (k-m) - v k)*δ := by
    rw [hnext]
    ring
  rw [← hbase]
  apply phaseErrorRemains
  intro j hj
  rw [h j]
  have hj₁ : j ≠ k := by omega
  have hj₂ : j+m ≠ k := by omega
  simp [oneImpulse, hj₁, hj₂]


end Guardian2200Pilot
end Guardian2200ExpandedSection

section Guardian2222PhasesSection
namespace Guardian2222Phases

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timePulse (k : ℕ) (δ : ℝ) (i : ℕ) : ℝ := if i = k then δ else 0

noncomputable def shiftPulse (u : ℕ → E) (m k : ℕ) (δ : ℝ) (i : ℕ) : E :=
  if i = k then δ • u (k-m)
  else if k+m ≤ i ∧ i % m = k % m then δ • (u (k-m) - u k)
  else 0

theorem shiftPulse_recurrence (u : ℕ → E) {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (δ : ℝ) (i : ℕ) :
    shiftPulse u m k δ (i+m) =
      shiftPulse u m k δ i + (timePulse k δ (i+m) - timePulse k δ i) • u i := by
  have hmod : (i+m) % m = i % m := by simp
  by_cases h1 : i + m = k
  · have hi : i ≠ k := by omega
    have hbefore : ¬ k + m ≤ i := by omega
    have hc : k - m = i := by omega
    simp [shiftPulse, timePulse, h1, hi, hbefore, hc]
  · by_cases h2 : i = k
    · subst i
      simp [shiftPulse, timePulse, Nat.ne_of_gt hm, hmod, neg_smul, sub_eq_add_neg]
    · have hafter : (k + m ≤ i + m ∧ (i+m) % m = k % m) ↔
        (k+m ≤ i ∧ i % m = k % m) := by
          rw [hmod]
          constructor
          · rintro ⟨hle, heq⟩
            have hki : k ≤ i := by omega
            have hd' : m ∣ i-k := (Nat.modEq_iff_dvd' hki).mp heq.symm
            obtain ⟨r,hr⟩ := hd'
            have hrpos : 0 < r := by
              by_contra h
              have hz : r = 0 := by omega
              simp [hz] at hr
              omega
            have hmul : m ≤ m*r := by simpa using Nat.mul_le_mul_left m (show 1 ≤ r by omega)
            constructor <;> omega
          · rintro ⟨hle, heq⟩
            exact ⟨by omega, heq⟩
      simp only [shiftPulse, timePulse, if_neg h1, if_neg h2, hafter, sub_zero, zero_smul, add_zero]

theorem norm_shiftPulse (u : ℕ → E) (hu : ∀ i, ‖u i‖ ≤ 1) (m k : ℕ)
    (δ : ℝ) (i : ℕ) : ‖shiftPulse u m k δ i‖ ≤ 2 * |δ| := by
  unfold shiftPulse
  split
  · rw [norm_smul, Real.norm_eq_abs]
    calc |δ| * ‖u (k-m)‖ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)
         _ ≤ 2 * |δ| := by nlinarith only [abs_nonneg δ]
  · split
    · rw [norm_smul, Real.norm_eq_abs]
      have hb : ‖u (k-m)-u k‖ ≤ 2 := (norm_sub_le _ _).trans (by nlinarith [hu (k-m), hu k])
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _)
    · simp [abs_nonneg]

noncomputable def timeRepairs (m base : ℕ) (a b : Fin m → ℝ) (i : ℕ) : ℝ :=
  ∑ r : Fin m, (timePulse (base+r.val) (a r) i + timePulse (base+r.val+m) (b r) i)

noncomputable def phaseRepairs (u : ℕ → E) (m base : ℕ) (a b : Fin m → ℝ) (i : ℕ) : E :=
  ∑ r : Fin m, (shiftPulse u m (base+r.val) (a r) i + shiftPulse u m (base+r.val+m) (b r) i)

theorem phaseRepairs_recurrence (u : ℕ → E) {m base : ℕ} (hm : 0 < m) (hb : m ≤ base)
    (a b : Fin m → ℝ) (i : ℕ) :
    phaseRepairs u m base a b (i+m) =
      phaseRepairs u m base a b i + (timeRepairs m base a b (i+m) - timeRepairs m base a b i) • u i := by
  classical
  unfold phaseRepairs timeRepairs
  rw [← Finset.sum_sub_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [shiftPulse_recurrence u hm (show m ≤ base+r.val by omega),
      shiftPulse_recurrence u hm (show m ≤ base+r.val+m by omega)]
  rw [show (timePulse (base + ↑r) (a r) (i+m) + timePulse (base+↑r+m) (b r) (i+m)) -
      (timePulse (base + ↑r) (a r) i + timePulse (base+↑r+m) (b r) i) =
      (timePulse (base + ↑r) (a r) (i+m) - timePulse (base+↑r) (a r) i) +
      (timePulse (base+↑r+m) (b r) (i+m) - timePulse (base+↑r+m) (b r) i) by ring, add_smul]
  abel

theorem norm_phaseRepairs (u : ℕ → E) (hu : ∀ i, ‖u i‖ ≤ 1)
    (m base : ℕ) (a b : Fin m → ℝ) {D : ℝ}
    (ha : ∀ r, |a r| ≤ D) (hb : ∀ r, |b r| ≤ D) (i : ℕ) :
    ‖phaseRepairs u m base a b i‖ ≤ (m:ℝ) * (4*D) := by
  unfold phaseRepairs
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (4*D) := by
      apply Finset.sum_le_sum
      intro r hr
      have h1 := norm_shiftPulse u hu m (base+r.val) (a r) i
      have h2 := norm_shiftPulse u hu m (base+r.val+m) (b r) i
      exact (norm_add_le _ _).trans (by nlinarith only [h1, h2, ha r, hb r])
    _ = (m:ℝ) * (4*D) := by simp

theorem timeRepairs_outside (m base : ℕ) (a b : Fin m → ℝ) (i : ℕ)
    (hi : i < base ∨ base+2*m ≤ i) : timeRepairs m base a b i = 0 := by
  unfold timeRepairs
  apply Finset.sum_eq_zero
  intro r hr
  have h1 : i ≠ base + r.val := by have := r.isLt; omega
  have h2 : i ≠ base + r.val + m := by have := r.isLt; omega
  simp [timePulse,h1,h2]

theorem norm_timeRepairs (m base : ℕ) (a b : Fin m → ℝ) {D : ℝ}
    (ha : ∀ r, |a r| ≤ D) (hb : ∀ r, |b r| ≤ D) (i : ℕ) :
    |timeRepairs m base a b i| ≤ (m:ℝ) * (2*D) := by
  unfold timeRepairs
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (2*D) := by
      apply Finset.sum_le_sum
      intro r hr
      have h1 : |timePulse (base+r.val) (a r) i| ≤ D := by
        unfold timePulse
        split
        · exact ha r
        · simpa using (abs_nonneg (a r)).trans (ha r)
      have h2 : |timePulse (base+r.val+m) (b r) i| ≤ D := by
        unfold timePulse
        split
        · exact hb r
        · simpa using (abs_nonneg (b r)).trans (hb r)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    _ = (m:ℝ) * (2*D) := by simp

theorem phaseRepairs_final (u : ℕ → E) {m base : ℕ} (hbase : base % m = 0)
    (a b : Fin m → ℝ) (r : Fin m) {i : ℕ} (hi : base+3*m ≤ i)
    (hri : i % m = r.val) :
    phaseRepairs u m base a b i =
      a r • (u (base + r.val - m) - u (base + r.val)) +
      b r • (u (base + r.val) - u (base + r.val + m)) := by
  classical
  have hslot (p : Fin m) : (base + p.val) % m = p.val := by
    rw [Nat.add_mod, hbase, zero_add, Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt p.isLt]
  have hfirst (p : Fin m) : i ≠ base + p.val := by
    have := p.isLt
    omega
  have hsecond (p : Fin m) : i ≠ base + p.val + m := by
    have := p.isLt
    omega
  have hafter (p : Fin m) : base + p.val + m ≤ i := by
    have := p.isLt
    omega
  have hafter2 (p : Fin m) : base + p.val + m + m ≤ i := by
    have := p.isLt
    omega
  unfold phaseRepairs
  rw [Finset.sum_eq_single r]
  · simp [shiftPulse,hfirst,hsecond,hafter,hafter2,hslot,hri]
  · intro p hp hpr
    have hn : r.val ≠ p.val := by intro h; exact hpr (Fin.ext h.symm)
    simp [shiftPulse,hfirst,hsecond,hslot,hri,hn]
  · simp

theorem simultaneousRepair (u : ℕ → E) {m base : ℕ} (hm : 0 < m) (hb : m ≤ base)
    (hbase : base % m = 0) (target : Fin m → E)
    (hspan : ∀ r : Fin m, ∃ a b : ℝ,
      a • (u (base+r.val-m)-u (base+r.val)) +
      b • (u (base+r.val)-u (base+r.val+m)) = target r) :
    ∃ dt : ℕ → ℝ, ∃ dp : ℕ → E,
      (∀ i, dp (i+m) = dp i + (dt (i+m)-dt i) • u i) ∧
      (∀ i, i < base ∨ base+2*m ≤ i → dt i = 0) ∧
      (∀ (r : Fin m) (i : ℕ), base+3*m ≤ i → i % m = r.val → dp i = target r) := by
  choose a b h using hspan
  refine ⟨timeRepairs m base a b, phaseRepairs u m base a b, ?_, ?_, ?_⟩
  · exact phaseRepairs_recurrence u hm hb a b
  · exact timeRepairs_outside m base a b
  · intro r i hi hr
    exact (phaseRepairs_final u hbase a b r hi hr).trans (h r)

theorem phaseRepairs_before (u : ℕ → E) (m base : ℕ) (a b : Fin m → ℝ) (i : ℕ)
    (hi : i < base) : phaseRepairs u m base a b i = 0 := by
  unfold phaseRepairs
  apply Finset.sum_eq_zero
  intro r hr
  simp [shiftPulse, show i ≠ base+r.val by omega, show i ≠ base+r.val+m by omega,
    show ¬base+r.val+m ≤ i by omega, show ¬base+r.val+m+m ≤ i by omega]

theorem repair_preservesContacts (m : ℕ) (u p dp : ℕ → E) (t dt : ℕ → ℝ)
    (h : ∀ i ≥ 1, p (i+m) = p i + (t (i+m)-t i) • u i)
    (hshift : ∀ i, dp (i+m) = dp i + (dt (i+m)-dt i) • u i) :
    ∀ i ≥ 1, p (i+m)+dp (i+m) =
      p i+dp i + ((t (i+m)+dt (i+m))-(t i+dt i)) • u i := by
  intro i hi
  rw [h i hi, hshift i]
  rw [show t (i+m)+dt (i+m)-(t i+dt i) = (t (i+m)-t i)+(dt (i+m)-dt i) by ring, add_smul]
  abel

def splice {α : Type*} (k : ℕ) (left right : ℕ → α) (i : ℕ) : α :=
  if i ≤ k then left i else right i

theorem tailSplice (m k : ℕ) (u p q : ℕ → E) (t s : ℕ → ℝ)
    (hl : ∀ i ≥ 1, p (i+m) = p i + (t (i+m)-t i) • u i)
    (hr : ∀ i ≥ 1, q (i+m) = q i + (s (i+m)-s i) • u i)
    (hmatch : ∀ i, i ≤ k → k < i+m → p i = q i + (t i-s i) • u i) :
    ∀ i ≥ 1, splice k p q (i+m) =
      splice k p q i + (splice k t s (i+m)-splice k t s i) • u i := by
  intro i hi
  by_cases hleft : i+m ≤ k
  · have hj : i ≤ k := by omega
    simpa [splice,hleft,hj] using hl i hi
  · by_cases hj : i ≤ k
    · simp only [splice, if_neg hleft, if_pos hj]
      rw [hr i hi, hmatch i hj (by omega), add_assoc, ← add_smul]
      congr 2
      ring
    · simpa [splice,hleft,hj] using hr i hi

theorem repairAndSplice (u p q : ℕ → E) (t s : ℕ → ℝ) {m base : ℕ}
    (hm : 0 < m) (hb : m ≤ base) (hbase : base % m = 0)
    (hcontact : ∀ i ≥ 1, p (i+m) = p i + (t (i+m)-t i) • u i)
    (href : ∀ i ≥ 1, q (i+m) = q i + (s (i+m)-s i) • u i)
    (ht : t (base+4*m-1) = s (base+4*m-1))
    (a b : Fin m → ℝ)
    (hcoeff : ∀ r : Fin m,
      a r • (u (base+r.val-m)-u (base+r.val)) +
      b r • (u (base+r.val)-u (base+r.val+m)) =
        q (base+3*m+r.val) +
          (t (base+3*m+r.val)-s (base+3*m+r.val)) • u (base+3*m+r.val) -
          p (base+3*m+r.val)) :
    ∃ P : ℕ → E, ∃ T : ℕ → ℝ,
      (∀ i, i < base → P i = p i ∧ T i = t i) ∧
      (∀ i, base+4*m-1 ≤ i → P i = q i ∧ T i = s i) ∧
      (∀ i ≥ 1, P (i+m) = P i + (T (i+m)-T i) • u i) := by
  let k := base+4*m-1
  let dp := phaseRepairs u m base a b
  let dt := timeRepairs m base a b
  let P := splice k (fun i => p i+dp i) q
  let T := splice k (fun i => t i+dt i) s
  have hadd (i : ℕ) (hi : base+3*m ≤ i) (hik : i ≤ k) :
      p i+dp i = q i + (t i-s i) • u i := by
    have hgap : i-(base+3*m) < m := by dsimp [k] at hik; omega
    let r : Fin m := ⟨i-(base+3*m),hgap⟩
    have hidx : base+3*m+r.val = i := by dsimp [r]; omega
    have h0 : (base+3*m) % m = 0 := by
      rw [Nat.add_mod, hbase, show (3*m) % m = 0 by simp]
      simp
    have hri : i % m = r.val := by
      rw [← hidx, Nat.add_mod, h0, zero_add,
        Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
    have hfinal : dp i = _ := (phaseRepairs_final u hbase a b r hi hri).trans (hcoeff r)
    rw [hidx] at hfinal
    rw [hfinal]
    abel
  have hdt (i : ℕ) (hi : base+3*m ≤ i) : dt i = 0 :=
    timeRepairs_outside m base a b i (Or.inr (by omega))
  refine ⟨P,T,?_,?_,?_⟩
  · intro i hi
    have hk : i ≤ k := by dsimp [k]; omega
    have hp : dp i = 0 := phaseRepairs_before u m base a b i hi
    have htime : dt i = 0 := timeRepairs_outside m base a b i (Or.inl hi)
    simp [P,T,splice,hk,hp,htime]
  · intro i hi
    change k ≤ i at hi
    by_cases hik : i ≤ k
    · have heq : i = k := by omega
      subst i
      have hlarge : base+3*m ≤ k := by dsimp [k]; omega
      have htime : t k = s k := ht
      have hp := hadd k hlarge le_rfl
      simpa [P,T,splice,hdt k hlarge,htime] using hp
    · simp [P,T,splice,hik]
  · apply tailSplice m k u (fun i => p i+dp i) q (fun i => t i+dt i) s
    · exact repair_preservesContacts m u p dp t dt hcontact (phaseRepairs_recurrence u hm hb a b)
    · exact href
    · intro i hik hip
      have hi : base+3*m ≤ i := by dsimp [k] at hip; omega
      simpa [hdt i hi] using hadd i hi hik


end Guardian2222Phases
end Guardian2222PhasesSection

section Guardian2230RampSection
namespace Guardian2230Ramp
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def displacement (P : ℕ → E) (i : ℕ) : E := P (i+1) - P i

def HasContacts (m : ℕ) (u P : ℕ → E) (t : ℕ → ℝ) : Prop :=
  ∀ i ≥ 1, P (i+m) = P i + (t (i+m) - t i) • u i

noncomputable def contactPositions (m : ℕ) (hm : 0 < m) (u : ℕ → E)
    (t : ℕ → ℝ) (init : ℕ → E) (i : ℕ) : E :=
  if _h : i ≤ m then init i else
    contactPositions m hm u t init (i-m) + (t i - t (i-m)) • u (i-m)
termination_by i
decreasing_by omega

theorem contactPositions_init (m : ℕ) (hm : 0 < m) (u : ℕ → E)
    (t : ℕ → ℝ) (init : ℕ → E) (i : ℕ) (hi : i ≤ m) :
    contactPositions m hm u t init i = init i := by
  rw [contactPositions, dif_pos hi]

theorem contactPositions_hasContacts (m : ℕ) (hm : 0 < m) (u : ℕ → E)
    (t : ℕ → ℝ) (init : ℕ → E) : HasContacts m u (contactPositions m hm u t init) t := by
  intro i hi
  rw [contactPositions, dif_neg (show ¬ i+m ≤ m by omega), Nat.add_sub_cancel]

theorem contactPositions_agree (m : ℕ) (hm : 0 < m) (u : ℕ → E)
    (t s : ℕ → ℝ) (p q : ℕ → E) (K : ℕ)
    (hT : ∀ i ≤ K, t i = s i) (hP : ∀ i ≤ K, p i = q i) :
    ∀ i ≤ K, contactPositions m hm u t p i = contactPositions m hm u s q i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i ≤ m
    · rw [contactPositions_init _ _ _ _ _ _ h, contactPositions_init _ _ _ _ _ _ h]
      exact hP i hi
    · conv_lhs => rw [contactPositions]
      conv_rhs => rw [contactPositions]
      rw [dif_neg h, dif_neg h, hT i hi, hT (i-m) (by omega), ih (i-m) (by omega) (by omega)]

theorem displacement_recurrence (m : ℕ) (u P : ℕ → E) (t : ℕ → ℝ)
    (h : HasContacts m u P t) (i : ℕ) (hi : 1 ≤ i) :
    displacement P (i+m) =
      displacement P i + (t (i+m+1)-t (i+1)) • u (i+1) - (t (i+m)-t i) • u i := by
  unfold displacement
  rw [show i+m+1 = (i+1)+m by omega, h (i+1) (by omega), h i hi]
  abel

theorem errors_repeat (m : ℕ) (u P Q : ℕ → E) (t q : ℕ → ℝ) (k : ℕ)
    (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hk : 1 ≤ k) (hTime : ∀ j ≥ k, t j = q j) :
    ∀ i ≥ k, displacement P (i+m) - displacement Q (i+m) =
      displacement P i - displacement Q i := by
  intro i hi
  rw [displacement_recurrence _ _ _ _ hP i (by omega),
      displacement_recurrence _ _ _ _ hQ i (by omega)]
  rw [hTime (i+m+1) (by omega), hTime (i+1) (by omega), hTime (i+m) (by omega), hTime i hi]
  abel

theorem periodic_reduce {α : Type*} (f : ℕ → α) {m k : ℕ} (_hm : 0 < m)
    (h : ∀ i ≥ k, f (i+m) = f i) (i : ℕ) (hi : k ≤ i) :
    f i = f (k + (i-k)%m) := by
  have hrepeat (r : ℕ) (j : ℕ) (hj : k ≤ j) : f (j+r*m) = f j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, h (j+r*m) (by omega)]
      exact ih
  have hidx : k + (i-k)%m + ((i-k)/m)*m = i := by
    have ht := Nat.mod_add_div (i-k) m
    rw [Nat.mul_comm m ((i-k)/m)] at ht
    omega
  rw [← hrepeat ((i-k)/m) (k+(i-k)%m) (by omega), hidx]

theorem oneSwitchStart (m : ℕ) (u P Q R : ℕ → E) (t q : ℕ → ℝ) (k : ℕ)
    (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hTime : ∀ j ≥ k, t j = q j) (hu : ∀ i, ‖u i‖ ≤ 1)
    (i : ℕ) (hi : 1 ≤ i) (hcross : k ≤ i+m) :
    ‖displacement P (i+m) - displacement Q (i+m)‖ ≤
      ‖displacement P i - displacement R i‖ +
      ‖displacement R i - displacement Q i‖ +
      |t (i+1) - q (i+1)| + |t i - q i| := by
  have hid : displacement P (i+m) - displacement Q (i+m) =
      ((displacement P i-displacement R i) + (displacement R i-displacement Q i)) -
      (t (i+1)-q (i+1)) • u (i+1) + (t i-q i) • u i := by
    rw [displacement_recurrence _ _ _ _ hP i hi, displacement_recurrence _ _ _ _ hQ i hi]
    rw [hTime (i+m+1) (by omega), hTime (i+m) hcross]
    simp only [sub_smul]
    abel
  have hnorm (a : ℝ) (j : ℕ) : ‖a • u j‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (hnorm _ _))) (hnorm _ _))

theorem plateau_speed (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (u P Q : ℕ → E) (t q : ℕ → ℝ)
    (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hTime : ∀ j ≥ k, t j = q j) (hMono : Monotone fun j => t (j+1)-t j)
    (M δ : ℝ) (hδ : 0 ≤ δ)
    (hQSpeed : ∀ j ≥ k, ‖displacement Q j‖ ≤ M * (t (j+1)-t j))
    (hInit : ∀ i, k ≤ i → i < k+m →
      ‖displacement P i-displacement Q i‖ ≤ δ * (t (i+1)-t i)) :
    ∀ i ≥ k, ‖displacement P i‖ ≤ (M+δ) * (t (i+1)-t i) := by
  intro i hi
  let j := k+(i-k)%m
  have hj₁ : k ≤ j := by dsimp [j]; omega
  have hj₂ : j < k+m := by dsimp [j]; exact Nat.add_lt_add_left (Nat.mod_lt _ hm) _
  have hji : j ≤ i := by dsimp [j]; have := Nat.mod_le (i-k) m; omega
  have hE := periodic_reduce (fun i => displacement P i-displacement Q i) hm
    (errors_repeat m u P Q t q k hP hQ hk hTime) i hi
  have he : ‖displacement P i-displacement Q i‖ ≤ δ * (t (i+1)-t i) := by
    change displacement P i-displacement Q i = displacement P j-displacement Q j at hE
    rw [hE]
    exact (hInit j hj₁ hj₂).trans (mul_le_mul_of_nonneg_left (hMono hji) hδ)
  rw [show (M+δ)*(t (i+1)-t i) = δ*(t (i+1)-t i)+M*(t (i+1)-t i) by ring,
    show displacement P i = (displacement P i-displacement Q i)+displacement Q i by abel]
  exact (norm_add_le _ _).trans (add_le_add he (hQSpeed i hi))

theorem plateau_wait (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (u P Q : ℕ → E) (t q : ℕ → ℝ)
    (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hTime : ∀ j ≥ k, t j = q j) (A rate : ℝ) (hA : 0 < A) (hrate : 1 < rate)
    (hDuration : ∀ i ≥ k, t (i+1)-t i = A*rate^(i-k)) :
    ∀ δ > (0:ℝ), ∃ J ≥ k, ∀ i ≥ J,
      ‖displacement P i-displacement Q i‖ ≤ δ * (t (i+1)-t i) := by
  intro δ hδ
  classical
  let e (i : ℕ) := displacement P i - displacement Q i
  let B := ∑ r : Fin m, ‖e (k+r.val)‖
  have hb (i : ℕ) (hi : k ≤ i) : ‖e i‖ ≤ B := by
    have hr := periodic_reduce e hm (errors_repeat m u P Q t q k hP hQ hk hTime) i hi
    rw [hr]
    let r : Fin m := ⟨(i-k)%m,Nat.mod_lt _ hm⟩
    exact Finset.single_le_sum (fun a _ => norm_nonneg (e (k+a.val))) (Finset.mem_univ r)
  have hlim : Tendsto (fun j : ℕ => rate^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hrate
  have hev : ∀ᶠ j : ℕ in atTop, B/(δ*A) ≤ rate^j := (tendsto_atTop.1 hlim) _
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  refine ⟨k+J, by omega, ?_⟩
  intro i hi
  have h0 : k ≤ i := by omega
  rw [hDuration i h0]
  have hdiv := (div_le_iff₀ (mul_pos hδ hA)).1 (hJ (i-k) (by omega))
  exact (hb i h0).trans (by linarith only [hdiv, show rate^(i-k)*(δ*A) = δ*(A*rate^(i-k)) by ring])

theorem controlledSwitch (m k : ℕ) (hm : 0 < m) (hk : m+1 ≤ k)
    (u P Q R : ℕ → E) (t q : ℕ → ℝ)
    (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hTime : ∀ j ≥ k, t j = q j) (hMono : Monotone fun j => t (j+1)-t j)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (M δ : ℝ) (hδ : 0 ≤ δ)
    (hQSpeed : ∀ j ≥ k, ‖displacement Q j‖ ≤ M * (t (j+1)-t j))
    (hWindow : ∀ i, k-m ≤ i → i < k →
      ‖displacement P i - displacement R i‖ +
      ‖displacement R i - displacement Q i‖ +
      |t (i+1) - q (i+1)| + |t i - q i| ≤ δ * (t (i+m+1)-t (i+m))) :
    ∀ i ≥ k, ‖displacement P i‖ ≤ (M+δ) * (t (i+1)-t i) := by
  apply plateau_speed m k hm (by omega) u P Q t q hP hQ hTime hMono M δ hδ hQSpeed
  intro j hj hj'
  let i := j-m
  have hsum : i+m = j := Nat.sub_add_cancel (by omega)
  have hb := (oneSwitchStart m u P Q R t q k hP hQ hTime hu i (by dsimp [i]; omega)
    (by rwa [hsum])).trans (hWindow i (by dsimp [i]; omega) (by dsimp [i]; omega))
  simpa only [hsum] using hb

theorem uniformFiniteWindow {F : Type*} [PseudoMetricSpace F] {ι : Type*} [Fintype ι]
    (a b : ℝ) (W : ℝ → ι → F)
    (hW : ∀ r, ContinuousOn (fun t => W t r) (Set.Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x-y| < d →
      ∀ r, dist (W x r) (W y r) < ε := by
  have hc : ContinuousOn W (Set.Icc a b) := continuousOn_pi.mpr hW
  have h := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨d,hd,hall⟩ := Metric.uniformContinuousOn_iff.mp h ε hε
  refine ⟨d,hd,?_⟩
  intro x hx y hy hxy r
  apply (dist_le_pi_dist (W x) (W y) r).trans_lt
  exact hall x hx y hy (by simpa only [Real.dist_eq] using hxy)


end Guardian2230Ramp
end Guardian2230RampSection

section Guardian2240GeometrySection
open scoped BigOperators
open Guardian2200Pilot Guardian2230Ramp

namespace Guardian2240Geometry

noncomputable def geomSum (r : ℝ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, r^j

theorem geomSum_rel (r : ℝ) (m : ℕ) : geomSum r m * (r-1) = r^m-1 := by
  induction m with
  | zero => simp [geomSum]
  | succ m ih =>
    simp only [geomSum, Finset.sum_range_succ] at ih ⊢
    rw [add_mul, ih, pow_succ]
    ring

theorem geomSum_add (r : ℝ) (i j : ℕ) :
    geomSum r (i+j) - geomSum r i = r^i * geomSum r j := by
  unfold geomSum
  rw [Finset.sum_range_add, Finset.mul_sum, add_sub_cancel_left]
  simp_rw [pow_add]

noncomputable def amplitude (ρ : ℂ) (r : ℝ) (m : ℕ) : ℂ :=
  (geomSum r m : ℂ) / ((r:ℂ)^m - ρ)

noncomputable def stepProfile (ρ : ℂ) (r : ℝ) (m : ℕ) : ℂ :=
  ((r:ℂ)*ρ-1) * amplitude ρ r m

noncomputable def steadyTime (r A t₀ : ℝ) (j : ℕ) : ℝ := t₀+A*geomSum r j

noncomputable def steadyPosition (ρ : ℂ) (r A : ℝ) (m : ℕ) (C : ℂ) (j : ℕ) : ℂ :=
  C + (A:ℂ)*(r:ℂ)^j*ρ^j*amplitude ρ r m

theorem unit_re_bounds (ρ : ℂ) (h : ‖ρ‖ = 1) : -1 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  have hr := Complex.abs_re_le_norm ρ
  rw [h] at hr
  exact abs_le.mp hr

theorem unit_re_lt (ρ : ℂ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1) : ρ.re < 1 := by
  refine lt_of_le_of_ne (unit_re_bounds ρ h).2 ?_
  intro hre
  have hsq := Complex.sq_norm ρ
  rw [h, Complex.normSq_apply, hre] at hsq
  have him : ρ.im = 0 := by nlinarith [sq_nonneg ρ.im]
  apply hne
  apply Complex.ext <;> simpa

theorem normSq_real_sub_unit (ρ : ℂ) (r : ℝ) (h : ‖ρ‖ = 1) :
    Complex.normSq ((r:ℂ)-ρ) = (r-1)^2+2*r*(1-ρ.re) := by
  have hsq := Complex.sq_norm ρ
  rw [h, Complex.normSq_apply] at hsq
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith only [hsq]

theorem normSq_real_mul_unit_sub (ρ : ℂ) (r : ℝ) (h : ‖ρ‖ = 1) :
    Complex.normSq ((r:ℂ)*ρ-1) = (r-1)^2+2*r*(1-ρ.re) := by
  have hsq := Complex.sq_norm ρ
  rw [h, Complex.normSq_apply] at hsq
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  nlinarith only [congrArg (fun x : ℝ => r^2*x) hsq]

theorem denom_ne (ρ : ℂ) (r : ℝ) (m : ℕ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1)
    (hr : 0 < r) : (r:ℂ)^m-ρ ≠ 0 := by
  have hnorm : Complex.normSq ((r:ℂ)^m-ρ) > 0 := by
    rw [← Complex.ofReal_pow, normSq_real_sub_unit _ _ h]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity [unit_re_lt ρ h hne])
  exact fun hz => (ne_of_gt hnorm) ((Complex.normSq_eq_zero).2 hz)

theorem steady_contacts (ρ : ℂ) (r A t₀ : ℝ) (m : ℕ) (C : ℂ)
    (hpow : ρ^(m+1) = 1) (hd : (r:ℂ)^m-ρ ≠ 0) :
    HasContacts m (fun j => ρ^(j-1)) (steadyPosition ρ r A m C) (steadyTime r A t₀) := by
  intro i hi
  have hp₁ : ρ^(i+m) = ρ^(i-1) := by
    rw [show i+m = (i-1)+(m+1) by omega, pow_add, hpow, mul_one]
  have hp₂ : ρ^i = ρ^(i-1)*ρ := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  have ht : steadyTime r A t₀ (i+m) - steadyTime r A t₀ i = A*r^i*geomSum r m := by
    unfold steadyTime
    rw [show t₀+A*geomSum r (i+m)-(t₀+A*geomSum r i) =
      A*(geomSum r (i+m)-geomSum r i) by ring, geomSum_add]
    ring
  have hv : ((r:ℂ)^m-ρ)*amplitude ρ r m = (geomSum r m:ℂ) := by
    unfold amplitude
    exact mul_div_cancel₀ _ hd
  rw [ht, Algebra.smul_def]
  unfold steadyPosition
  rw [hp₁, hp₂, pow_add (r:ℂ) i m]
  rw [show (algebraMap ℝ ℂ) (A*r^i*geomSum r m) = ((A*r^i*geomSum r m:ℝ):ℂ) by rfl]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  calc
    _ = C + (A:ℂ)*(r:ℂ)^i*ρ^(i-1)*ρ*amplitude ρ r m +
        (A:ℂ)*(r:ℂ)^i*ρ^(i-1)*(((r:ℂ)^m-ρ)*amplitude ρ r m) := by ring
    _ = _ := by rw [hv]; ring

theorem steady_displacement (ρ : ℂ) (r A : ℝ) (m : ℕ) (C : ℂ) (j : ℕ) :
    displacement (steadyPosition ρ r A m C) j =
      ((A*r^j:ℝ):ℂ)*ρ^j*stepProfile ρ r m := by
  simp only [displacement, steadyPosition, stepProfile, Complex.ofReal_mul, Complex.ofReal_pow, pow_succ]
  ring

theorem steady_duration (r A t₀ : ℝ) (j : ℕ) :
    steadyTime r A t₀ (j+1)-steadyTime r A t₀ j = A*r^j := by
  unfold steadyTime geomSum
  rw [Finset.sum_range_succ]
  ring

theorem spread_inv (x : ℝ) (hx : 0 < x) : spread x⁻¹ = spread x := by
  unfold spread
  field_simp
  ring

theorem spread_pos_of_ne_one (x : ℝ) (hx : 0 < x) (hn : x ≠ 1) : 0 < spread x := by
  unfold spread
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))) (by positivity)

theorem ratio_switch (m : ℕ) (hm : 1 ≤ m) (r c : ℝ) (hr : 0 < r) (hrn : r ≠ 1)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    spread (r^m)/(spread (r^m)+c) * ((spread r+c)/spread r) ≤ (m:ℝ)^2 := by
  rcases lt_or_gt_of_ne hrn with hsmall | hlarge
  · exact geometricSpeed_sq_bound m hm r c hr hsmall hc₀ hc₁
  · have h := geometricSpeed_sq_bound m hm r⁻¹ c (inv_pos.mpr hr)
      (inv_lt_one_of_one_lt₀ hlarge) hc₀ hc₁
    rw [inv_pow, spread_inv (r^m) (pow_pos hr _), spread_inv r hr] at h
    exact h

theorem normalized_ratio (ρ : ℂ) (r : ℝ) (m : ℕ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1)
    (hr : 0 < r) (hrn : r ≠ 1) :
    ‖stepProfile ρ r m‖^2 =
      spread (r^m)/(spread (r^m)+(1-ρ.re)/2) *
      ((spread r+(1-ρ.re)/2)/spread r) := by
  have hd := denom_ne ρ r m h hne hr
  rw [Complex.sq_norm]
  unfold stepProfile amplitude
  rw [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_ofReal,
    normSq_real_mul_unit_sub _ _ h, ← Complex.ofReal_pow, normSq_real_sub_unit _ _ h]
  have hnr : r-1 ≠ 0 := sub_ne_zero.mpr hrn
  have hs : geomSum r m * geomSum r m = (r^m-1)^2 / (r-1)^2 := by
    apply (eq_div_iff (pow_ne_zero _ hnr)).2
    calc
      geomSum r m * geomSum r m * (r-1)^2 = (geomSum r m*(r-1))^2 := by ring
      _ = _ := by rw [geomSum_rel]
  rw [hs]
  set R := r^m with hR
  set c := (1-ρ.re)/2 with hc
  have hRpos : 0 < R := pow_pos hr _
  have hR0 : R ≠ 0 := ne_of_gt hRpos
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hx : spread r ≠ 0 := ne_of_gt (spread_pos_of_ne_one r hr hrn)
  have hX : spread R+c ≠ 0 := by
    unfold spread
    exact ne_of_gt (add_pos_of_nonneg_of_pos (by positivity) (by positivity [unit_re_lt ρ h hne]))
  have h₁ : (r-1)^2 = (4*r)*spread r := by unfold spread; field_simp; ring
  have h₂ : (R-1)^2 = (4*R)*spread R := by unfold spread; field_simp; ring
  have h₃ : (r-1)^2+2*r*(1-ρ.re) = (4*r)*(spread r+c) := by rw [h₁,hc]; ring
  have h₄ : (R-1)^2+2*R*(1-ρ.re) = (4*R)*(spread R+c) := by rw [h₂,hc]; ring
  rw [h₃,h₄,h₁,h₂]
  field_simp [hR0,hr0,hx,hX]

theorem normalized_speed (ρ : ℂ) (r : ℝ) (m : ℕ) (hm : 1 ≤ m) (h : ‖ρ‖ = 1)
    (hne : ρ ≠ 1) (hr : 0 < r) : ‖stepProfile ρ r m‖ ≤ (m:ℝ) := by
  by_cases hrn : r = 1
  · subst r
    have hden : 1-(ρ:ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hg : geomSum 1 m = (m:ℝ) := by simp [geomSum]
    have hz : stepProfile ρ 1 m = -(m:ℂ) := by
      unfold stepProfile amplitude
      simp only [Complex.ofReal_one, one_mul, one_pow, hg, Complex.ofReal_natCast]
      field_simp [hden]
      ring
    simp [hz]
  · have hbounds := unit_re_bounds ρ h
    have hh := ratio_switch m hm r ((1-ρ.re)/2) hr hrn (by linarith [hbounds.2]) (by linarith [hbounds.1])
    rw [← normalized_ratio ρ r m h hne hr hrn] at hh
    nlinarith only [hh, norm_nonneg (stepProfile ρ r m), Nat.cast_nonneg (α := ℝ) m]

theorem allRateSteady (ρ : ℂ) (r A t₀ : ℝ) (m : ℕ) (C : ℂ)
    (hm : 1 ≤ m) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1) (hpow : ρ^(m+1) = 1)
    (hr : 0 < r) (hA : 0 ≤ A) :
    HasContacts m (fun j => ρ^(j-1)) (steadyPosition ρ r A m C) (steadyTime r A t₀) ∧
    (∀ j, ‖displacement (steadyPosition ρ r A m C) j‖ ≤
      (m:ℝ)*(steadyTime r A t₀ (j+1)-steadyTime r A t₀ j)) := by
  refine ⟨steady_contacts ρ r A t₀ m C hpow (denom_ne ρ r m h hne hr), ?_⟩
  intro j
  rw [steady_displacement, steady_duration, norm_mul, norm_mul, norm_pow, h, one_pow,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (normalized_speed ρ r m hm h hne hr)
    (by positivity)).trans_eq (mul_comm _ _)

theorem continuousStepProfile (ρ : ℂ) (m : ℕ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1) :
    ContinuousOn (fun r => stepProfile ρ r m) (Set.Ioi 0) := by
  unfold stepProfile amplitude
  have hg : Continuous (fun r : ℝ => (geomSum r m : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    unfold geomSum
    exact continuous_finsetSum _ fun j _ => continuous_id.pow j
  apply (((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).continuousOn).mul
  apply hg.continuousOn.div
  · exact ((Complex.continuous_ofReal.pow m).sub continuous_const).continuousOn
  · intro r hr
    exact denom_ne ρ r m h hne hr

noncomputable def centeredTime (r τ center : ℝ) (k : ℕ) (j : ℕ) : ℝ :=
  steadyTime r (τ/r^k) (center-(τ/r^k)*geomSum r k) j

noncomputable def centeredPosition (ρ : ℂ) (r τ : ℝ) (m k : ℕ) (C : ℂ) (j : ℕ) : ℂ :=
  steadyPosition ρ r (τ/r^k) m C j

theorem centeredTime_start (r τ center : ℝ) (k : ℕ) : centeredTime r τ center k k = center := by
  unfold centeredTime steadyTime
  ring

theorem centeredAmplitude_forward (r τ : ℝ) (hr : 0 < r) (k d : ℕ) :
    (τ/r^k)*r^(k+d) = τ*r^d := by
  rw [pow_add]
  field_simp

theorem centeredAmplitude_backward (r τ : ℝ) (hr : 0 < r) (k d : ℕ)
    (hd : d ≤ k) : (τ/r^k)*r^(k-d) = τ/r^d := by
  have he : r^(k-d)*r^d = r^k := by rw [← pow_add, Nat.sub_add_cancel hd]
  field_simp
  rw [mul_assoc, he]

theorem centeredTime_forward (r τ center : ℝ) (hr : 0 < r) (k d : ℕ) :
    centeredTime r τ center k (k+d) = center + τ*geomSum r d := by
  unfold centeredTime steadyTime
  rw [show center-(τ/r^k)*geomSum r k+(τ/r^k)*geomSum r (k+d) =
    center+(τ/r^k)*(geomSum r (k+d)-geomSum r k) by ring, geomSum_add, ← mul_assoc]
  rw [show (τ/r^k)*r^k = τ by exact div_mul_cancel₀ _ (ne_of_gt (pow_pos hr _))]

theorem centeredTime_backward (r τ center : ℝ) (hr : 0 < r) (k d : ℕ) (hd : d ≤ k) :
    centeredTime r τ center k (k-d) = center - τ*(geomSum r d/r^d) := by
  unfold centeredTime steadyTime
  rw [show center-(τ/r^k)*geomSum r k+(τ/r^k)*geomSum r (k-d) =
    center-(τ/r^k)*(geomSum r k-geomSum r (k-d)) by ring]
  have hg := geomSum_add r (k-d) d
  rw [Nat.sub_add_cancel hd] at hg
  rw [hg, ← mul_assoc, centeredAmplitude_backward r τ hr k d hd]
  ring

theorem centered_displacement_backward (ρ : ℂ) (r τ : ℝ) (hr : 0 < r)
    (m k d : ℕ) (hd : d ≤ k) (C : ℂ) :
    displacement (centeredPosition ρ r τ m k C) (k-d) =
      (τ:ℂ)*ρ^(k-d)*(stepProfile ρ r m/(r:ℂ)^d) := by
  unfold centeredPosition
  rw [steady_displacement, centeredAmplitude_backward r τ hr k d hd]
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  ring

theorem centered_duration_forward (r τ center : ℝ) (hr : 0 < r) (k d : ℕ) :
    centeredTime r τ center k (k+d+1) - centeredTime r τ center k (k+d) = τ*r^d := by
  exact (steady_duration r (τ/r^k) (center-(τ/r^k)*geomSum r k) (k+d)).trans
    (centeredAmplitude_forward r τ hr k d)

theorem concreteUniformSwitchWindows (ρ : ℂ) (m : ℕ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1)
    (upper ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Set.Icc (1:ℝ) upper, ∀ y ∈ Set.Icc (1:ℝ) upper, |x-y| < η →
    ∀ (k d : ℕ) (τ center : ℝ) (C D : ℂ), 0 < τ → d ≤ m → d ≤ k →
      |centeredTime x τ center k (k-d) - centeredTime y τ center k (k-d)| < τ*ε ∧
      ‖displacement (centeredPosition ρ x τ m k C) (k-d) -
        displacement (centeredPosition ρ y τ m k D) (k-d)‖ < τ*ε := by
  let W (r : ℝ) (d : Fin (m+1)) : ℝ × ℂ :=
    (geomSum r d.val/r^d.val, stepProfile ρ r m/(r:ℂ)^d.val)
  have hSet : Set.Icc (1:ℝ) upper ⊆ Set.Ioi 0 := fun r h => zero_lt_one.trans_le h.1
  have hW (d : Fin (m+1)) : ContinuousOn (fun r => W r d) (Set.Icc 1 upper) := by
    apply ContinuousOn.prodMk
    · have hg : Continuous (fun r : ℝ => geomSum r d.val) := by
        unfold geomSum
        exact continuous_finsetSum _ fun _ _ => continuous_id.pow _
      exact hg.continuousOn.div (continuous_id.pow _).continuousOn
        (fun r hr => pow_ne_zero _ (ne_of_gt (hSet hr)))
    · exact ((continuousStepProfile ρ m h hne).mono hSet).div
        (Complex.continuous_ofReal.pow _).continuousOn
        (fun r hr => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hSet hr))))
  obtain ⟨η,hη,huniform⟩ := uniformFiniteWindow 1 upper W hW ε hε
  refine ⟨η,hη,?_⟩
  intro x hx y hy hxy k d τ center C D hτ hdm hdk
  let r : Fin (m+1) := ⟨d,by omega⟩
  have hboth := huniform x hx y hy hxy r
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hboth
  change |geomSum x d/x^d-geomSum y d/y^d| < ε ∧
      ‖stepProfile ρ x m/(x:ℂ)^d-stepProfile ρ y m/(y:ℂ)^d‖ < ε at hboth
  have hxpos := hSet hx
  have hypos := hSet hy
  constructor
  · rw [centeredTime_backward x τ center hxpos k d hdk,
        centeredTime_backward y τ center hypos k d hdk]
    rw [show center-τ*(geomSum x d/x^d)-(center-τ*(geomSum y d/y^d)) =
      -(τ*(geomSum x d/x^d-geomSum y d/y^d)) by ring, abs_neg, abs_mul, abs_of_pos hτ]
    exact mul_lt_mul_of_pos_left hboth.1 hτ
  · rw [centered_displacement_backward ρ x τ hxpos m k d hdk C,
        centered_displacement_backward ρ y τ hypos m k d hdk D, ← mul_sub, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_pow, h, one_pow, mul_one]
    exact mul_lt_mul_of_pos_left hboth.2 hτ


end Guardian2240Geometry
end Guardian2240GeometrySection

section Guardian2245LadderSection
open Guardian2230Ramp Guardian2240Geometry

namespace Guardian2245Ladder

def duration (t : ℕ → ℝ) (i : ℕ) : ℝ := t (i+1)-t i

noncomputable def motion (m : ℕ) (hm : 0 < m) (ρ : ℂ) (init : ℕ → ℂ) (t : ℕ → ℝ) : ℕ → ℂ :=
  contactPositions m hm (fun i => ρ^(i-1)) t init

structure Stage (m : ℕ) (hm : 0 < m) (ρ : ℂ) (init : ℕ → ℂ)
    (cap r : ℝ) (t : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < duration t i
  monotone : Monotone (duration t)
  speed : ∀ i, ‖displacement (motion m hm ρ init t) i‖ ≤ cap * duration t i
  tail : ∃ k : ℕ, ∃ A t₀ : ℝ, 0 < A ∧ ∀ i ≥ k, t i = steadyTime r A t₀ i

def GoodWindow (ρ : ℂ) (m : ℕ) (x y ε : ℝ) : Prop :=
  ∀ (k d : ℕ) (τ center : ℝ) (C D : ℂ), 0 < τ → d ≤ m → d ≤ k →
    |centeredTime x τ center k (k-d) - centeredTime y τ center k (k-d)| < τ*ε ∧
    ‖displacement (centeredPosition ρ x τ m k C) (k-d) -
      displacement (centeredPosition ρ y τ m k D) (k-d)‖ < τ*ε

theorem steadyTime_recenter (r A t₀ : ℝ) (hr : 0 < r) (k : ℕ) :
    centeredTime r (A*r^k) (steadyTime r A t₀ k) k = steadyTime r A t₀ := by
  funext j
  unfold centeredTime steadyTime
  rw [mul_div_cancel_right₀ _ (ne_of_gt (pow_pos hr _))]
  ring

theorem steadyPosition_recenter (ρ : ℂ) (r A : ℝ) (hr : 0 < r) (m k : ℕ) (C : ℂ) :
    centeredPosition ρ r (A*r^k) m k C = steadyPosition ρ r A m C := by
  unfold centeredPosition
  rw [mul_div_cancel_right₀ _ (ne_of_gt (pow_pos hr _))]

theorem switchStage {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (init : ℕ → ℂ)
    {x y δ : ℝ} (hx : 1 < x) (hy : 1 ≤ y) (hδ : 0 < δ)
    (hWindow : GoodWindow ρ m x y (δ/4)) {t : ℕ → ℝ}
    (hOld : Stage m hm ρ init ((m:ℝ)+δ) x t) :
    ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) y q ∧ ∀ j ≤ m, q j = t j := by
  obtain ⟨k₀,A,B,hA,hTail⟩ := hOld.tail
  let u := fun i : ℕ => ρ^(i-1)
  let oldP := motion m hm ρ init t
  let oldRef := steadyPosition ρ x A m 0
  let oldTime := steadyTime x A B
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hOldContacts : HasContacts m u oldP t := contactPositions_hasContacts m hm u t init
  have hRefContacts : HasContacts m u oldRef oldTime :=
    (allRateSteady ρ x A B m 0 (by omega) hρ hρne hpow hx₀ hA.le).1
  have hDur (i : ℕ) (hi : k₀ ≤ i) : duration t i = A*x^i := by
    unfold duration
    rw [hTail (i+1) (by omega), hTail i hi, steady_duration]
  let k₁ := k₀+1
  have hDur₁ (i : ℕ) (hi : k₁ ≤ i) : t (i+1)-t i = (A*x^k₁)*x^(i-k₁) := by
    change duration t i = _
    rw [hDur i (by dsimp [k₁] at hi; omega)]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  obtain ⟨J,hJ,hWait⟩ := plateau_wait m k₁ hm (by dsimp [k₁]; omega)
    u oldP oldRef t oldTime hOldContacts hRefContacts
    (fun j hj => hTail j (by dsimp [k₁] at hj; omega))
    (A*x^k₁) x (by positivity) hx hDur₁ (δ/4) (by positivity)
  let K := J+m+1
  have hK₀ : k₀ ≤ K := by dsimp [K,k₁] at *; omega
  have hKm : m+1 ≤ K := by dsimp [K]; omega
  let τ := duration t K
  have hτ : 0 < τ := hOld.positive K
  have hτold : τ = A*x^K := hDur K hK₀
  let newTime := centeredTime y τ (t K) K
  let newRef := centeredPosition ρ y τ m K 0
  let q (j : ℕ) := if j ≤ K then t j else newTime j
  let newP := motion m hm ρ init q
  have hleft (i : ℕ) (hi : i ≤ K) : q i = t i := if_pos hi
  have hright (i : ℕ) (hi : K ≤ i) : q i = newTime i := by
    by_cases hh : i ≤ K
    · have he : i = K := by omega
      subst i
      rw [hleft K le_rfl]
      exact (centeredTime_start y τ (t K) K).symm
    · exact if_neg hh
  have hFore (j : ℕ) (hj : K ≤ j) : duration q j = τ*y^(j-K) := by
    unfold duration
    rw [hright j hj, hright (j+1) (by omega)]
    have hF := centered_duration_forward y τ (t K) hy₀ K (j-K)
    rwa [Nat.add_sub_of_le hj] at hF
  have hBack (j : ℕ) (hj : j < K) : duration q j = duration t j := by
    unfold duration
    rw [hleft j (by omega), hleft (j+1) (by omega)]
  have hForeLower (j : ℕ) (hj : K ≤ j) : τ ≤ duration q j := by
    rw [hFore j hj]
    exact le_mul_of_one_le_right hτ.le (one_le_pow₀ hy)
  have hMono : Monotone (duration q) := by
    intro i j hij
    by_cases hj : j < K
    · rw [hBack i (lt_of_le_of_lt hij hj), hBack j hj]
      exact hOld.monotone hij
    · by_cases hi : i < K
      · exact (hBack i hi).le.trans ((hOld.monotone hi.le).trans (hForeLower j (by omega)))
      · rw [hFore i (by omega), hFore j (by omega)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) hτ.le
  have hPrefixP (i : ℕ) (hi : i ≤ K) : newP i = oldP i :=
    contactPositions_agree m hm u q t init init K hleft (fun _ _ => rfl) i hi
  have hPrefixD (i : ℕ) (hi : i < K) :
      displacement newP i = displacement oldP i := by
    unfold displacement
    rw [hPrefixP i hi.le, hPrefixP (i+1) (by omega)]
  have hNewContacts : HasContacts m u newP q := contactPositions_hasContacts m hm u q init
  have hNewRefGeom := allRateSteady ρ y (τ/y^K) (t K- (τ/y^K)*geomSum y K) m 0
    (by omega) hρ hρne hpow hy₀ (by positivity)
  have hNewRefContacts : HasContacts m u newRef newTime := hNewRefGeom.1
  have hNewRefSpeed (j : ℕ) (hj : K ≤ j) :
      ‖displacement newRef j‖ ≤ (m:ℝ)*(q (j+1)-q j) := by
    rw [hright j hj, hright (j+1) (by omega)]
    exact hNewRefGeom.2 j
  have hOU (j : ℕ) : ‖u j‖ ≤ 1 := by simp [u,norm_pow,hρ]
  have hRecenterP : centeredPosition ρ x τ m K 0 = oldRef := by
    rw [hτold]; exact steadyPosition_recenter ρ x A hx₀ m K 0
  have hRecenterT (j : ℕ) (hj : k₀ ≤ j) :
      centeredTime x τ (t K) K j = t j := by
    rw [hτold, hTail K hK₀, steadyTime_recenter x A B hx₀ K]
    exact (hTail j hj).symm
  have hNewWindows (i : ℕ) (hi : K-m ≤ i) (hi' : i < K) :
      ‖displacement newP i - displacement oldRef i‖ +
      ‖displacement oldRef i - displacement newRef i‖ +
      |q (i+1) - newTime (i+1)| + |q i - newTime i| ≤
        δ * (q (i+m+1)-q (i+m)) := by
    have hiJ : J ≤ i := by dsimp [K] at hi; omega
    have hik₀ : k₀ ≤ i := by dsimp [k₁] at hJ; omega
    have hIdx : K-(K-i) = i := by omega
    have hIdx' : K-(K-(i+1)) = i+1 := by omega
    obtain ⟨ht₀,hD⟩ := hWindow K (K-i) τ (t K) 0 0 hτ (by omega) (by omega)
    obtain ⟨ht₁,_⟩ := hWindow K (K-(i+1)) τ (t K) 0 0 hτ (by omega) (by omega)
    rw [hIdx, hRecenterT i hik₀, ← hleft i hi'.le] at ht₀
    rw [hIdx', hRecenterT (i+1) (by omega), ← hleft (i+1) (by omega)] at ht₁
    rw [hIdx,hRecenterP] at hD
    rw [hPrefixD i hi']
    have hWaiti := hWait i hiJ
    have hWaitB : ‖displacement oldP i - displacement oldRef i‖ ≤ τ*(δ/4) := by
      have hh := hOld.monotone hi'.le
      have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ δ/4 by positivity)
      exact hWaiti.trans (hp.trans_eq (mul_comm _ _))
    have hτle := hForeLower (i+m) (by omega)
    have hτd := mul_le_mul_of_nonneg_left hτle hδ.le
    change _ ≤ δ * duration q (i+m)
    change ‖displacement oldRef i-displacement newRef i‖ < τ*(δ/4) at hD
    change |q i-newTime i| < τ*(δ/4) at ht₀
    change |q (i+1)-newTime (i+1)| < τ*(δ/4) at ht₁
    nlinarith only [hWaitB,hD,ht₀,ht₁,hτd]
  have hSpeed := controlledSwitch m K hm hKm u newP newRef oldRef q newTime
    hNewContacts hNewRefContacts hright hMono hOU (m:ℝ) δ hδ.le hNewRefSpeed hNewWindows
  refine ⟨q, ⟨?_, hMono, ?_, ?_⟩, fun j hj => hleft j (by omega)⟩
  · intro i
    by_cases hi : i < K
    · rw [hBack i hi]
      exact hOld.positive i
    · exact hτ.trans_le (hForeLower i (by omega))
  · intro i
    by_cases hi : i < K
    · change ‖displacement newP i‖ ≤ _
      rw [hPrefixD i hi,hBack i hi]
      exact hOld.speed i
    · exact hSpeed i (by omega)
  · exact ⟨K,τ/y^K,t K-(τ/y^K)*geomSum y K,by positivity,hright⟩

theorem finiteLadder {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (init : ℕ → ℂ)
    {upper δ : ℝ} (hUpper : 1 < upper) (hδ : 0 < δ)
    {t : ℕ → ℝ} (hOld : Stage m hm ρ init ((m:ℝ)+δ) upper t) :
    ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) 1 q ∧ ∀ j ≤ m, q j = t j := by
  obtain ⟨η,hη,hUniform⟩ := concreteUniformSwitchWindows ρ m hρ hρne upper (δ/4) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((upper-1)/η)
  have hNpos : 0 < (N:ℝ) := (by positivity [sub_pos.mpr hUpper] :
    0 < (upper-1)/η).trans hN
  let rate (j : ℕ) : ℝ := upper-(upper-1)*(j:ℝ)/(N:ℝ)
  have hRateStart : rate 0 = upper := by simp [rate]
  have hRateEnd : rate N = 1 := by
    unfold rate
    field_simp
    ring
  have hRateBounds (j : ℕ) (hj : j ≤ N) : rate j ∈ Set.Icc (1:ℝ) upper := by
    have hc : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
    have h₁ : 0 ≤ (upper-1)*(j:ℝ)/(N:ℝ) := by positivity [sub_pos.mpr hUpper]
    have h₂ : (upper-1)*(j:ℝ)/(N:ℝ) ≤ upper-1 :=
      (div_le_iff₀ hNpos).2 (mul_le_mul_of_nonneg_left hc (by linarith))
    exact ⟨by dsimp [rate]; linarith, by dsimp [rate]; linarith⟩
  have hRateStrict (j : ℕ) (hj : j < N) : 1 < rate j := by
    have hc : (j:ℝ) < (N:ℝ) := by exact_mod_cast hj
    have h₂ : (upper-1)*(j:ℝ)/(N:ℝ) < upper-1 :=
      (div_lt_iff₀ hNpos).2 (mul_lt_mul_of_pos_left hc (by linarith))
    dsimp [rate]
    linarith
  have hStep (j : ℕ) : |rate j-rate (j+1)| < η := by
    have he : rate j-rate (j+1) = (upper-1)/(N:ℝ) := by
      unfold rate
      rw [Nat.cast_succ]
      ring
    rw [he,abs_of_pos (by positivity [sub_pos.mpr hUpper])]
    apply (div_lt_iff₀ hNpos).2
    have hh := (div_lt_iff₀ hη).1 hN
    simpa only [mul_comm η (N:ℝ)] using hh
  have hChain (j : ℕ) (hj : j ≤ N) :
      ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) (rate j) q ∧ ∀ i ≤ m, q i = t i := by
    induction j with
    | zero => exact ⟨t,by simpa only [hRateStart] using hOld,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨p,hp,hpt⟩ := ih (by omega)
      have hj' : j+1 ≤ N := by simpa only [Nat.succ_eq_add_one] using hj
      have hw : GoodWindow ρ m (rate j) (rate (j+1)) (δ/4) :=
        hUniform (rate j) (hRateBounds j (by omega)) (rate (j+1)) (hRateBounds (j+1) hj') (hStep j)
      obtain ⟨q,hq,hqp⟩ := switchStage hm ρ hρ hρne hpow init (hRateStrict j (by omega))
        (hRateBounds (j+1) hj').1 hδ hw hp
      exact ⟨q,hq,fun i hi => (hqp i hi).trans (hpt i hi)⟩
  simpa only [hRateEnd] using hChain N le_rfl


end Guardian2245Ladder
end Guardian2245LadderSection

section Guardian2250StartupSection
open Guardian2230Ramp Guardian2240Geometry Guardian2245Ladder

namespace Guardian2250Startup

noncomputable def firstPickups (ρ : ℂ) (t : ℕ → ℝ) (i : ℕ) : ℂ := ((1+t i:ℝ):ℂ)*ρ^i

theorem startup_pickups {m : ℕ} (hm : 0 < m) (ρ : ℂ) (t : ℕ → ℝ) :
    ∀ i ≤ m, motion m hm ρ (firstPickups ρ t) t i = ((1+t i:ℝ):ℂ)*ρ^i := by
  intro i hi
  exact contactPositions_init _ _ _ _ _ _ hi

theorem norm_startupPositions {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (t : ℕ → ℝ) (ht : Monotone t) (ht₀ : 0 ≤ t 0) :
    ∀ i, ‖motion m hm ρ (firstPickups ρ t) t i‖ ≤ 1+t i := by
  let P := motion m hm ρ (firstPickups ρ t) t
  have hC : HasContacts m (fun j => ρ^(j-1)) P t :=
    contactPositions_hasContacts m hm _ _ _
  have hNonneg (i : ℕ) : 0 ≤ t i := ht₀.trans (ht (Nat.zero_le i))
  intro i
  change ‖P i‖ ≤ _
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i ≤ m
    · have hpi : P i = ((1+t i:ℝ):ℂ)*ρ^i := startup_pickups hm ρ t i hi
      rw [hpi, norm_mul, norm_pow, hρ, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity [hNonneg i])]
    · let j := i-m
      have hj : 1 ≤ j := by dsimp [j]; omega
      have hadd : j+m=i := by dsimp [j]; omega
      have hp := hC j hj
      rw [hadd] at hp
      rw [hp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht (by omega))),
        norm_pow, hρ, one_pow, mul_one]
      have hb := ih j (by dsimp [j]; omega)
      linarith only [hb]

theorem growingStart {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    {cap velocity : ℝ} (hcap : 1 < cap) (hv : 1 < velocity) :
    ∃ (r : ℝ) (t : ℕ → ℝ) (init : ℕ → ℂ),
      1 < r ∧ Stage m hm ρ init cap r t ∧
      0 < t 0 ∧ velocity*t 0 = 1+t 0 ∧
      ∀ i ≤ m, motion m hm ρ init t i = ((1+t i:ℝ):ℂ)*ρ^i := by
  let e := (cap-1)/4
  have he : 0 < e := by dsimp [e]; linarith
  let r := 1+1/e
  have hr : 1 < r := by dsimp [r]; have := one_div_pos.mpr he; linarith
  let t₀ := 1/(velocity-1)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  let A := (1+t₀)/e
  have hA : 0 < A := by dsimp [A]; positivity
  let t := steadyTime r A t₀
  let init := firstPickups ρ t
  let P := motion m hm ρ init t
  have hAt (i : ℕ) : duration t i = A*r^i := steady_duration r A t₀ i
  have hPos (i : ℕ) : 0 < duration t i := by rw [hAt]; exact mul_pos hA (pow_pos (zero_lt_one.trans hr) _)
  have hMono : Monotone (duration t) := by
    intro i j hij
    rw [hAt,hAt]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hij) hA.le
  have htMono : Monotone t := monotone_nat_of_le_succ (fun i => sub_nonneg.mp (hPos i).le)
  have hT0 : t 0 = t₀ := by simp [t,steadyTime,geomSum]
  have hPnorm := norm_startupPositions hm ρ hρ t htMono (hT0 ▸ ht₀.le)
  change ∀ i, ‖P i‖ ≤ 1+t i at hPnorm
  have hE1 : e*A = 1+t₀ := by dsimp [A]; field_simp
  have hE2 : e*(r-1) = 1 := by dsimp [r]; field_simp; ring
  have hSmall (i : ℕ) : 1+t i ≤ (2*e)*duration t i := by
    have hrpow : 1 ≤ r^i := one_le_pow₀ hr.le
    have hG := geomSum_rel r i
    have hE : geomSum r i = e*(r^i-1) := by
      calc
        geomSum r i = geomSum r i * (e*(r-1)) := by rw [hE2,mul_one]
        _ = e*(geomSum r i*(r-1)) := by ring
        _ = _ := by rw [hG]
    rw [hAt]
    dsimp [t,steadyTime]
    rw [hE, ← add_assoc, ← hE1]
    nlinarith only [mul_nonneg (mul_nonneg he.le hA.le) (sub_nonneg.mpr hrpow), mul_nonneg he.le hA.le]
  have hSpeed (i : ℕ) : ‖displacement P i‖ ≤ cap*duration t i := by
    unfold displacement
    refine (norm_sub_le _ _).trans ?_
    have h₀ := hPnorm i
    have h₁ := hPnorm (i+1)
    have hd : t (i+1) = t i+duration t i := by unfold duration; ring
    have hCap : cap = 1+4*e := by dsimp [e]; ring
    rw [hd] at h₁
    have hs := hSmall i
    rw [hCap]
    nlinarith only [h₀,h₁,hs]
  refine ⟨r,t,init,hr,⟨hPos,hMono,hSpeed,⟨0,A,t₀,hA,fun _ _ => rfl⟩⟩,
    by rwa [hT0], ?_, startup_pickups hm ρ t⟩
  rw [hT0]
  dsimp [t₀]
  field_simp [ne_of_gt (sub_pos.mpr hv)]
  ring

theorem genuineStartAndPlateau {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) {δ velocity : ℝ} (hδ : 0 < δ) (hv : 1 < velocity) :
    ∃ (t : ℕ → ℝ) (init : ℕ → ℂ),
      Stage m hm ρ init ((m:ℝ)+δ) 1 t ∧
      0 < t 0 ∧ velocity*t 0 = 1+t 0 ∧
      ∀ i ≤ m, motion m hm ρ init t i = ((1+t i:ℝ):ℂ)*ρ^i := by
  have hcap : 1 < (m:ℝ)+δ := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  obtain ⟨r,p,init,hr,hP,hP0,hChase,hInit⟩ := growingStart hm ρ hρ hcap hv
  obtain ⟨q,hQ,hPrefix⟩ := finiteLadder hm ρ hρ hρne hpow init hr hδ hP
  have h0 : q 0 = p 0 := hPrefix 0 (Nat.zero_le m)
  refine ⟨q,init,hQ,by rwa [h0],by rwa [h0],?_⟩
  intro i hi
  have hz : motion m hm ρ init q i = motion m hm ρ init p i :=
    contactPositions_agree m hm _ q p init init m hPrefix (fun _ _ => rfl) i hi
  rw [hz,hInit i hi,hPrefix i hi]


end Guardian2250Startup
end Guardian2250StartupSection

section Guardian2250CloseSection
open Guardian2230Ramp Guardian2240Geometry Guardian2245Ladder

namespace Guardian2250Close

def TailClose (m : ℕ) (hm : 0 < m) (ρ : ℂ) (init : ℕ → ℂ)
    (δ rate : ℝ) (q : ℕ → ℝ) : Prop :=
  ∃ (k : ℕ) (A t₀ : ℝ) (C : ℂ), 0 < A ∧ ∀ j ≥ k,
    q j = steadyTime rate A t₀ j ∧
      ‖displacement (motion m hm ρ init q) j -
        displacement (steadyPosition ρ rate A m C) j‖ ≤ δ*duration q j

theorem switchStageClose {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (init : ℕ → ℂ)
    {x y δ : ℝ} (hx : 1 < x) (hy : 1 ≤ y) (hδ : 0 < δ)
    (hWindow : GoodWindow ρ m x y (δ/4)) {t : ℕ → ℝ}
    (hOld : Stage m hm ρ init ((m:ℝ)+δ) x t) :
    ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) y q ∧ TailClose m hm ρ init δ y q ∧ ∀ j ≤ m, q j = t j := by
  obtain ⟨k₀,A,B,hA,hTail⟩ := hOld.tail
  let u := fun i : ℕ => ρ^(i-1)
  let oldP := motion m hm ρ init t
  let oldRef := steadyPosition ρ x A m 0
  let oldTime := steadyTime x A B
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hOldContacts : HasContacts m u oldP t := contactPositions_hasContacts m hm u t init
  have hRefContacts : HasContacts m u oldRef oldTime :=
    (allRateSteady ρ x A B m 0 (by omega) hρ hρne hpow hx₀ hA.le).1
  have hDur (i : ℕ) (hi : k₀ ≤ i) : duration t i = A*x^i := by
    unfold duration
    rw [hTail (i+1) (by omega), hTail i hi, steady_duration]
  let k₁ := k₀+1
  have hDur₁ (i : ℕ) (hi : k₁ ≤ i) : t (i+1)-t i = (A*x^k₁)*x^(i-k₁) := by
    change duration t i = _
    rw [hDur i (by dsimp [k₁] at hi; omega)]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  obtain ⟨J,hJ,hWait⟩ := plateau_wait m k₁ hm (by dsimp [k₁]; omega)
    u oldP oldRef t oldTime hOldContacts hRefContacts
    (fun j hj => hTail j (by dsimp [k₁] at hj; omega))
    (A*x^k₁) x (by positivity) hx hDur₁ (δ/4) (by positivity)
  let K := J+m+1
  have hK₀ : k₀ ≤ K := by dsimp [K,k₁] at *; omega
  have hKm : m+1 ≤ K := by dsimp [K]; omega
  let τ := duration t K
  have hτ : 0 < τ := hOld.positive K
  have hτold : τ = A*x^K := hDur K hK₀
  let newTime := centeredTime y τ (t K) K
  let newRef := centeredPosition ρ y τ m K 0
  let q (j : ℕ) := if j ≤ K then t j else newTime j
  let newP := motion m hm ρ init q
  have hleft (i : ℕ) (hi : i ≤ K) : q i = t i := if_pos hi
  have hright (i : ℕ) (hi : K ≤ i) : q i = newTime i := by
    by_cases hh : i ≤ K
    · have he : i = K := by omega
      subst i
      rw [hleft K le_rfl]
      exact (centeredTime_start y τ (t K) K).symm
    · exact if_neg hh
  have hFore (j : ℕ) (hj : K ≤ j) : duration q j = τ*y^(j-K) := by
    unfold duration
    rw [hright j hj, hright (j+1) (by omega)]
    have hF := centered_duration_forward y τ (t K) hy₀ K (j-K)
    rwa [Nat.add_sub_of_le hj] at hF
  have hBack (j : ℕ) (hj : j < K) : duration q j = duration t j := by
    unfold duration
    rw [hleft j (by omega), hleft (j+1) (by omega)]
  have hForeLower (j : ℕ) (hj : K ≤ j) : τ ≤ duration q j := by
    rw [hFore j hj]
    exact le_mul_of_one_le_right hτ.le (one_le_pow₀ hy)
  have hMono : Monotone (duration q) := by
    intro i j hij
    by_cases hj : j < K
    · rw [hBack i (lt_of_le_of_lt hij hj), hBack j hj]
      exact hOld.monotone hij
    · by_cases hi : i < K
      · exact (hBack i hi).le.trans ((hOld.monotone hi.le).trans (hForeLower j (by omega)))
      · rw [hFore i (by omega), hFore j (by omega)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) hτ.le
  have hPrefixP (i : ℕ) (hi : i ≤ K) : newP i = oldP i :=
    contactPositions_agree m hm u q t init init K hleft (fun _ _ => rfl) i hi
  have hPrefixD (i : ℕ) (hi : i < K) :
      displacement newP i = displacement oldP i := by
    unfold displacement
    rw [hPrefixP i hi.le, hPrefixP (i+1) (by omega)]
  have hNewContacts : HasContacts m u newP q := contactPositions_hasContacts m hm u q init
  have hNewRefGeom := allRateSteady ρ y (τ/y^K) (t K- (τ/y^K)*geomSum y K) m 0
    (by omega) hρ hρne hpow hy₀ (by positivity)
  have hNewRefContacts : HasContacts m u newRef newTime := hNewRefGeom.1
  have hNewRefSpeed (j : ℕ) (hj : K ≤ j) :
      ‖displacement newRef j‖ ≤ (m:ℝ)*(q (j+1)-q j) := by
    rw [hright j hj, hright (j+1) (by omega)]
    exact hNewRefGeom.2 j
  have hOU (j : ℕ) : ‖u j‖ ≤ 1 := by simp [u,norm_pow,hρ]
  have hRecenterP : centeredPosition ρ x τ m K 0 = oldRef := by
    rw [hτold]; exact steadyPosition_recenter ρ x A hx₀ m K 0
  have hRecenterT (j : ℕ) (hj : k₀ ≤ j) :
      centeredTime x τ (t K) K j = t j := by
    rw [hτold, hTail K hK₀, steadyTime_recenter x A B hx₀ K]
    exact (hTail j hj).symm
  have hNewWindows (i : ℕ) (hi : K-m ≤ i) (hi' : i < K) :
      ‖displacement newP i - displacement oldRef i‖ +
      ‖displacement oldRef i - displacement newRef i‖ +
      |q (i+1) - newTime (i+1)| + |q i - newTime i| ≤
        δ * (q (i+m+1)-q (i+m)) := by
    have hiJ : J ≤ i := by dsimp [K] at hi; omega
    have hik₀ : k₀ ≤ i := by dsimp [k₁] at hJ; omega
    have hIdx : K-(K-i) = i := by omega
    have hIdx' : K-(K-(i+1)) = i+1 := by omega
    obtain ⟨ht₀,hD⟩ := hWindow K (K-i) τ (t K) 0 0 hτ (by omega) (by omega)
    obtain ⟨ht₁,_⟩ := hWindow K (K-(i+1)) τ (t K) 0 0 hτ (by omega) (by omega)
    rw [hIdx, hRecenterT i hik₀, ← hleft i hi'.le] at ht₀
    rw [hIdx', hRecenterT (i+1) (by omega), ← hleft (i+1) (by omega)] at ht₁
    rw [hIdx,hRecenterP] at hD
    rw [hPrefixD i hi']
    have hWaiti := hWait i hiJ
    have hWaitB : ‖displacement oldP i - displacement oldRef i‖ ≤ τ*(δ/4) := by
      have hh := hOld.monotone hi'.le
      have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ δ/4 by positivity)
      exact hWaiti.trans (hp.trans_eq (mul_comm _ _))
    have hτle := hForeLower (i+m) (by omega)
    have hτd := mul_le_mul_of_nonneg_left hτle hδ.le
    change _ ≤ δ * duration q (i+m)
    change ‖displacement oldRef i-displacement newRef i‖ < τ*(δ/4) at hD
    change |q i-newTime i| < τ*(δ/4) at ht₀
    change |q (i+1)-newTime (i+1)| < τ*(δ/4) at ht₁
    nlinarith only [hWaitB,hD,ht₀,ht₁,hτd]
  have hSpeed := controlledSwitch m K hm hKm u newP newRef oldRef q newTime
    hNewContacts hNewRefContacts hright hMono hOU (m:ℝ) δ hδ.le hNewRefSpeed hNewWindows
  have hClose (j : ℕ) (hj : K ≤ j) :
      ‖displacement newP j-displacement newRef j‖ ≤ δ*duration q j := by
    let i := K+(j-K)%m
    let k := i-m
    have hi₀ : K ≤ i := by dsimp [i]; omega
    have hi₁ : i < K+m := by dsimp [i]; exact Nat.add_lt_add_left (Nat.mod_lt _ hm) _
    have hij : i ≤ j := by dsimp [i]; have := Nat.mod_le (j-K) m; omega
    have hks : k+m=i := by dsimp [k]; omega
    have hki : 1 ≤ k := by dsimp [k]; omega
    have hkw : K-m ≤ k := by dsimp [k]; omega
    have hkK : k < K := by dsimp [k]; omega
    have hb := (oneSwitchStart m u newP newRef oldRef q newTime K
      hNewContacts hNewRefContacts hright hOU k hki (by rwa [hks])).trans (hNewWindows k hkw hkK)
    have hError := periodic_reduce (fun z => displacement newP z-displacement newRef z) hm
      (errors_repeat m u newP newRef q newTime K hNewContacts hNewRefContacts (by omega) hright) j hj
    change displacement newP j-displacement newRef j = displacement newP i-displacement newRef i at hError
    rw [hError]
    rw [hks] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hMono hij) hδ.le)
  refine ⟨q, ⟨?_, hMono, ?_, ?_⟩, ?_, fun j hj => hleft j (by omega)⟩
  · intro i
    by_cases hi : i < K
    · rw [hBack i hi]
      exact hOld.positive i
    · exact hτ.trans_le (hForeLower i (by omega))
  · intro i
    by_cases hi : i < K
    · change ‖displacement newP i‖ ≤ _
      rw [hPrefixD i hi,hBack i hi]
      exact hOld.speed i
    · exact hSpeed i (by omega)
  · exact ⟨K,τ/y^K,t K-(τ/y^K)*geomSum y K,by positivity,hright⟩
  · exact ⟨K,τ/y^K,t K-(τ/y^K)*geomSum y K,0,by positivity,
      fun j hj => ⟨hright j hj,hClose j hj⟩⟩

theorem finiteLadderClose {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (init : ℕ → ℂ)
    {upper δ : ℝ} (hUpper : 1 < upper) (hδ : 0 < δ)
    {t : ℕ → ℝ} (hOld : Stage m hm ρ init ((m:ℝ)+δ) upper t) :
    ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) 1 q ∧ TailClose m hm ρ init δ 1 q ∧ ∀ j ≤ m, q j = t j := by
  obtain ⟨η,hη,hUniform⟩ := concreteUniformSwitchWindows ρ m hρ hρne upper (δ/4) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((upper-1)/η)
  have hNpos : 0 < (N:ℝ) := (by positivity [sub_pos.mpr hUpper] :
    0 < (upper-1)/η).trans hN
  let rate (j : ℕ) : ℝ := upper-(upper-1)*(j:ℝ)/(N:ℝ)
  have hRateStart : rate 0 = upper := by simp [rate]
  have hRateEnd : rate N = 1 := by
    unfold rate
    field_simp
    ring
  have hRateBounds (j : ℕ) (hj : j ≤ N) : rate j ∈ Set.Icc (1:ℝ) upper := by
    have hc : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
    have h₁ : 0 ≤ (upper-1)*(j:ℝ)/(N:ℝ) := by positivity [sub_pos.mpr hUpper]
    have h₂ : (upper-1)*(j:ℝ)/(N:ℝ) ≤ upper-1 :=
      (div_le_iff₀ hNpos).2 (mul_le_mul_of_nonneg_left hc (by linarith))
    exact ⟨by dsimp [rate]; linarith, by dsimp [rate]; linarith⟩
  have hRateStrict (j : ℕ) (hj : j < N) : 1 < rate j := by
    have hc : (j:ℝ) < (N:ℝ) := by exact_mod_cast hj
    have h₂ : (upper-1)*(j:ℝ)/(N:ℝ) < upper-1 :=
      (div_lt_iff₀ hNpos).2 (mul_lt_mul_of_pos_left hc (by linarith))
    dsimp [rate]
    linarith
  have hStep (j : ℕ) : |rate j-rate (j+1)| < η := by
    have he : rate j-rate (j+1) = (upper-1)/(N:ℝ) := by
      unfold rate
      rw [Nat.cast_succ]
      ring
    rw [he,abs_of_pos (by positivity [sub_pos.mpr hUpper])]
    apply (div_lt_iff₀ hNpos).2
    have hh := (div_lt_iff₀ hη).1 hN
    simpa only [mul_comm η (N:ℝ)] using hh
  have hChain (j : ℕ) (hj : j ≤ N) :
      ∃ q : ℕ → ℝ, Stage m hm ρ init ((m:ℝ)+δ) (rate j) q ∧
        (0 < j → TailClose m hm ρ init δ (rate j) q) ∧ ∀ i ≤ m, q i = t i := by
    induction j with
    | zero => exact ⟨t,by simpa only [hRateStart] using hOld, by intro hh; omega,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨p,hp,_,hpt⟩ := ih (by omega)
      have hj' : j+1 ≤ N := by simpa only [Nat.succ_eq_add_one] using hj
      have hw : GoodWindow ρ m (rate j) (rate (j+1)) (δ/4) :=
        hUniform (rate j) (hRateBounds j (by omega)) (rate (j+1)) (hRateBounds (j+1) hj') (hStep j)
      obtain ⟨q,hq,hclose,hqp⟩ := switchStageClose hm ρ hρ hρne hpow init (hRateStrict j (by omega))
        (hRateBounds (j+1) hj').1 hδ hw hp
      exact ⟨q,hq,fun _ => hclose,fun i hi => (hqp i hi).trans (hpt i hi)⟩
  obtain ⟨q,hq,hclose,hprefix⟩ := hChain N le_rfl
  have hn : 0 < N := by exact_mod_cast hNpos
  exact ⟨q,by simpa only [hRateEnd] using hq,by simpa only [hRateEnd] using hclose hn,hprefix⟩



end Guardian2250Close
end Guardian2250CloseSection

section Guardian2251PlateauSection
open Guardian2230Ramp Guardian2240Geometry Guardian2245Ladder Guardian2250Startup Guardian2250Close

namespace Guardian2251Plateau

theorem positionError_of_plateau {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (u P Q : ℕ → ℂ) (t q : ℕ → ℝ) (hP : HasContacts m u P t) (hQ : HasContacts m u Q q)
    (hTime : ∀ i ≥ k, t i = q i) (hMatch : P k = Q k)
    (B : ℝ) (hB : 0 ≤ B)
    (hClose : ∀ j ≥ k, ‖displacement P j-displacement Q j‖ ≤ B) :
    ∀ i ≥ k, ‖P i-Q i‖ ≤ (m:ℝ)*B := by
  let e (i : ℕ) := P i-Q i
  have hRep (i : ℕ) (hi : k ≤ i) : e (i+m) = e i := by
    dsimp [e]
    rw [hP i (by omega),hQ i (by omega),hTime i hi,hTime (i+m) (by omega)]
    abel_nf
  have hstep (j : ℕ) (hj : k ≤ j) : ‖e (j+1)-e j‖ ≤ B := by
    convert hClose j hj using 1
    unfold e displacement
    abel_nf
  have hBound (d : ℕ) : ‖e (k+d)‖ ≤ (d:ℝ)*B := by
    induction d with
    | zero => simp [e,hMatch]
    | succ d ih =>
      rw [Nat.cast_succ, show k+d.succ = k+d+1 by omega,
        show e (k+d+1) = (e (k+d+1)-e (k+d))+e (k+d) by abel]
      have hd := hstep (k+d) (by omega)
      exact (norm_add_le _ _).trans ((add_le_add hd ih).trans_eq (by ring))
  intro i hi
  change ‖e i‖ ≤ (m:ℝ)*B
  rw [periodic_reduce e hm hRep i hi]
  exact (hBound ((i-k)%m)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (i-k) hm).le) hB)

theorem exactPlateauCloseness {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (init : ℕ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) {t : ℕ → ℝ} (hT : TailClose m hm ρ init δ 1 t) :
    ∃ (k : ℕ) (A t₀ : ℝ) (C : ℂ), 1 ≤ k ∧ 0 < A ∧
      (∀ i ≥ k, t i = steadyTime 1 A t₀ i) ∧
      motion m hm ρ init t k = steadyPosition ρ 1 A m C k ∧
      ∀ i ≥ k, duration t i = A ∧
        ‖motion m hm ρ init t i-steadyPosition ρ 1 A m C i‖ ≤ (m:ℝ)*(δ*A) := by
  obtain ⟨J,A,t₀,C,hA,hClose⟩ := hT
  let k := J+1
  let P := motion m hm ρ init t
  let R := steadyPosition ρ 1 A m C
  let C' := C+(P k-R k)
  let Q := steadyPosition ρ 1 A m C'
  let q := steadyTime 1 A t₀
  have hEq (i : ℕ) : Q i = R i+(P k-R k) := by simp only [Q,C',R,steadyPosition]; abel_nf
  have hm0 : P k = Q k := by rw [hEq]; abel
  have hDisp (i : ℕ) : displacement Q i = displacement R i := by
    unfold displacement
    rw [hEq,hEq]
    abel_nf
  have ht (i : ℕ) (hi : i ≥ k) : t i = q i := (hClose i (by dsimp [k] at hi; omega)).1
  have hDur (i : ℕ) (hi : k ≤ i) : duration t i = A := by
    unfold duration
    rw [ht i hi, ht (i+1) (by omega)]
    simpa [q] using steady_duration 1 A t₀ i
  have hE (i : ℕ) (hi : k ≤ i) : ‖displacement P i-displacement Q i‖ ≤ δ*A := by
    rw [hDisp,← hDur i hi]
    exact (hClose i (by dsimp [k] at hi; omega)).2
  have hP : HasContacts m (fun i => ρ^(i-1)) P t := contactPositions_hasContacts m hm _ _ _
  have hQ : HasContacts m (fun i => ρ^(i-1)) Q q :=
    (allRateSteady ρ 1 A t₀ m C' (by omega) hρ hρne hpow one_pos hA.le).1
  exact ⟨k,A,t₀,C',by dsimp [k]; omega,hA,ht,hm0, fun i hi =>
    ⟨hDur i hi, positionError_of_plateau hm (by dsimp [k]; omega) _ P Q t q
      hP hQ ht hm0 (δ*A) (by positivity) hE i hi⟩⟩

theorem genuineStartAndClosePlateau {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) {δ velocity : ℝ} (hδ : 0 < δ) (hv : 1 < velocity) :
    ∃ (t : ℕ → ℝ) (init : ℕ → ℂ),
      Stage m hm ρ init ((m:ℝ)+δ) 1 t ∧
      0 < t 0 ∧ velocity*t 0 = 1+t 0 ∧
      (∀ i ≤ m, motion m hm ρ init t i = ((1+t i:ℝ):ℂ)*ρ^i) ∧
      ∃ (k : ℕ) (A t₀ : ℝ) (C : ℂ), 1 ≤ k ∧ 0 < A ∧
        (∀ i ≥ k, t i = steadyTime 1 A t₀ i) ∧
        motion m hm ρ init t k = steadyPosition ρ 1 A m C k ∧
        ∀ i ≥ k, duration t i = A ∧
          ‖motion m hm ρ init t i-steadyPosition ρ 1 A m C i‖ ≤ (m:ℝ)*(δ*A) := by
  have hcap : 1 < (m:ℝ)+δ := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  obtain ⟨r,p,init,hr,hP,hP0,hChase,hInit⟩ := growingStart hm ρ hρ hcap hv
  obtain ⟨q,hQ,hNear,hPrefix⟩ := finiteLadderClose hm ρ hρ hρne hpow init hr hδ hP
  have h0 : q 0 = p 0 := hPrefix 0 (Nat.zero_le m)
  refine ⟨q,init,hQ,by rwa [h0],by rwa [h0],?_,
    exactPlateauCloseness hm ρ hρ hρne hpow init hδ.le hNear⟩
  intro i hi
  have hz : motion m hm ρ init q i = motion m hm ρ init p i :=
    contactPositions_agree m hm _ q p init init m hPrefix (fun _ _ => rfl) i hi
  rw [hz,hInit i hi,hPrefix i hi]


end Guardian2251Plateau
end Guardian2251PlateauSection

section Guardian2255BoundedSection
namespace Guardian2255Bounded

noncomputable def coefficientBound (v : ℝ) (z : ℂ) : ℝ := (1 + |z.im|⁻¹) / v

theorem coefficientBound_pos {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < coefficientBound v z := div_pos (add_pos_of_pos_of_nonneg one_pos (by positivity)) hv

theorem twoColumnsBounded (v z w : ℂ) (hv : v ≠ 0) (hz : z.im ≠ 0) (hZ : ‖z‖ ≤ 1) :
    ∃ a b : ℝ, a • v + b • (v*z) = w ∧
      |a| ≤ coefficientBound ‖v‖ z * ‖w‖ ∧ |b| ≤ coefficientBound ‖v‖ z * ‖w‖ := by
  let x := w/v
  let b := x.im/z.im
  let a := x.re-b*z.re
  have hbz : b*z.im = x.im := div_mul_cancel₀ _ hz
  have hab : (a:ℂ)+(b:ℂ)*z = x := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp [a]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
        add_zero,zero_add]
      exact hbz
  have hprod : a • v + b • (v*z) = w := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change (a:ℂ)*v+(b:ℂ)*(v*z) = w
    calc
      _ = ((a:ℂ)+(b:ℂ)*z)*v := by ring
      _ = w := by rw [hab, div_mul_cancel₀ _ hv]
  have hBn : |b| ≤ |z.im|⁻¹ * ‖x‖ := by
    unfold b
    rw [abs_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm x) (by positivity)
  have hzre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hZ
  have hAn : |a| ≤ (1+|z.im|⁻¹)*‖x‖ := by
    unfold a
    calc
      _ ≤ |x.re|+|b*z.re| := abs_sub _ _
      _ = |x.re| + |b| * |z.re| := by rw [abs_mul]
      _ ≤ ‖x‖ + |z.im|⁻¹*‖x‖ :=
        add_le_add (Complex.abs_re_le_norm x)
          ((mul_le_of_le_one_right (abs_nonneg _) hzre).trans hBn)
      _ = _ := by ring
  have hB' : |b| ≤ (1+|z.im|⁻¹)*‖x‖ := by
    exact hBn.trans (by nlinarith only [norm_nonneg x])
  refine ⟨a,b,hprod,?_⟩
  unfold coefficientBound
  have hId : (1+|z.im|⁻¹)*‖x‖ = ((1+|z.im|⁻¹)/‖v‖)*‖w‖ := by
    dsimp [x]
    rw [norm_div]
    ring
  exact ⟨hId ▸ hAn,hId ▸ hB'⟩

theorem cyclicColumnsBounded (ρ : ℂ) {m l : ℕ} (hl : m+1 ≤ l) (hρ : ‖ρ‖ = 1)
    (hZ : (ρ^m).im ≠ 0) (w : ℂ) :
    ∃ a b : ℝ,
      a • (ρ^(l-m-1)-ρ^(l-1)) + b • (ρ^(l-1)-ρ^(l+m-1)) = w ∧
      |a| ≤ coefficientBound ‖1-ρ^m‖ (ρ^m)*‖w‖ ∧
      |b| ≤ coefficientBound ‖1-ρ^m‖ (ρ^m)*‖w‖ := by
  let z := ρ^m
  let v := ρ^(l-m-1)*(1-z)
  have hZn : ‖z‖ = 1 := by simp [z,norm_pow,hρ]
  have h0 : v ≠ 0 := by
    apply mul_ne_zero
    · have h : ρ ≠ 0 := by intro h; simp [h] at hρ
      exact pow_ne_zero _ h
    · intro h
      have hh : 1 = z := sub_eq_zero.mp h
      change z.im ≠ 0 at hZ
      rw [← hh, Complex.one_im] at hZ
      exact hZ rfl
  have hNorm : ‖v‖ = ‖1-ρ^m‖ := by simp [v,z,norm_pow,hρ]
  have hPow1 : ρ^(l-1) = ρ^(l-m-1)*z := by
    dsimp [z]
    rw [← pow_add]
    congr 1
    omega
  have hPow2 : ρ^(l+m-1) = ρ^(l-1)*z := by
    dsimp [z]
    rw [← pow_add]
    congr 1
    omega
  have h1 : ρ^(l-m-1)-ρ^(l-1) = v := by rw [hPow1]; dsimp [v]; ring
  have h2 : ρ^(l-1)-ρ^(l+m-1) = v*z := by rw [hPow2,hPow1]; dsimp [v]; ring
  obtain ⟨a,b,hab,ha,hb⟩ := twoColumnsBounded v z w h0 hZ hZn.le
  rw [hNorm] at ha hb
  exact ⟨a,b,by rwa [h1,h2],ha,hb⟩


end Guardian2255Bounded
end Guardian2255BoundedSection

section Guardian2255TailSection
open Guardian2222Phases Guardian2255Bounded

namespace Guardian2255Tail
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gap (t : ℕ → ℝ) (i : ℕ) : ℝ := t (i+1)-t i

theorem explicitContactSplice (u p q : ℕ → E) (t s : ℕ → ℝ) {m base : ℕ}
    (hm : 0 < m) (hb : m ≤ base) (hbase : base % m = 0)
    (hcontact : ∀ i ≥ 1, p (i+m) = p i + (t (i+m)-t i) • u i)
    (href : ∀ i ≥ 1, q (i+m) = q i + (s (i+m)-s i) • u i)
    (ht : t (base+4*m-1) = s (base+4*m-1))
    (a b : Fin m → ℝ)
    (hcoeff : ∀ r : Fin m,
      a r • (u (base+r.val-m)-u (base+r.val)) +
      b r • (u (base+r.val)-u (base+r.val+m)) =
        q (base+3*m+r.val) +
          (t (base+3*m+r.val)-s (base+3*m+r.val)) • u (base+3*m+r.val) -
          p (base+3*m+r.val)) :
    let K := base+4*m-1
    let P := splice K (fun i => p i+phaseRepairs u m base a b i) q
    let T := splice K (fun i => t i+timeRepairs m base a b i) s
    (∀ i, i < base → P i = p i ∧ T i = t i) ∧
    (∀ i, K ≤ i → P i = q i ∧ T i = s i) ∧
    (∀ i ≥ 1, P (i+m) = P i + (T (i+m)-T i) • u i) := by
  let k := base+4*m-1
  let dp := phaseRepairs u m base a b
  let dt := timeRepairs m base a b
  let P := splice k (fun i => p i+dp i) q
  let T := splice k (fun i => t i+dt i) s
  have hadd (i : ℕ) (hi : base+3*m ≤ i) (hik : i ≤ k) :
      p i+dp i = q i + (t i-s i) • u i := by
    have hgap : i-(base+3*m) < m := by dsimp [k] at hik; omega
    let r : Fin m := ⟨i-(base+3*m),hgap⟩
    have hidx : base+3*m+r.val = i := by dsimp [r]; omega
    have h0 : (base+3*m) % m = 0 := by
      rw [Nat.add_mod, hbase, show (3*m) % m = 0 by simp]
      simp
    have hri : i % m = r.val := by
      rw [← hidx, Nat.add_mod, h0, zero_add,
        Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
    have hfinal : dp i = _ := (phaseRepairs_final u hbase a b r hi hri).trans (hcoeff r)
    rw [hidx] at hfinal
    rw [hfinal]
    abel
  have hdt (i : ℕ) (hi : base+3*m ≤ i) : dt i = 0 :=
    timeRepairs_outside m base a b i (Or.inr (by omega))
  change (∀ i, i < base → P i = p i ∧ T i = t i) ∧
    (∀ i, k ≤ i → P i = q i ∧ T i = s i) ∧
    (∀ i ≥ 1, P (i+m) = P i + (T (i+m)-T i) • u i)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hk : i ≤ k := by dsimp [k]; omega
    have hp : dp i = 0 := phaseRepairs_before u m base a b i hi
    have htime : dt i = 0 := timeRepairs_outside m base a b i (Or.inl hi)
    simp [P,T,splice,hk,hp,htime]
  · intro i hi
    change k ≤ i at hi
    by_cases hik : i ≤ k
    · have heq : i = k := by omega
      subst i
      have hlarge : base+3*m ≤ k := by dsimp [k]; omega
      have htime : t k = s k := ht
      have hp := hadd k hlarge le_rfl
      simpa [P,T,splice,hdt k hlarge,htime] using hp
    · simp [P,T,splice,hik]
  · apply tailSplice m k u (fun i => p i+dp i) q (fun i => t i+dt i) s
    · exact repair_preservesContacts m u p dp t dt hcontact (phaseRepairs_recurrence u hm hb a b)
    · exact href
    · intro i hik hip
      have hi : base+3*m ≤ i := by dsimp [k] at hip; omega
      simpa [hdt i hi] using hadd i hi hik

theorem speedAndContactsSplice (u p q : ℕ → E) (t s : ℕ → ℝ) {m base : ℕ}
    (hm : 0 < m) (hb : m ≤ base) (hbase : base % m = 0)
    (hcontact : ∀ i ≥ 1, p (i+m) = p i + (t (i+m)-t i) • u i)
    (href : ∀ i ≥ 1, q (i+m) = q i + (s (i+m)-s i) • u i)
    (ht : t (base+4*m-1) = s (base+4*m-1))
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (a b : Fin m → ℝ)
    (hcoeff : ∀ r : Fin m,
      a r • (u (base+r.val-m)-u (base+r.val)) +
      b r • (u (base+r.val)-u (base+r.val+m)) =
        q (base+3*m+r.val) +
          (t (base+3*m+r.val)-s (base+3*m+r.val)) • u (base+3*m+r.val) -
          p (base+3*m+r.val))
    {cap velocity A D : ℝ} (hv₀ : 0 ≤ velocity) (hcap : cap ≤ velocity)
    (hpos : ∀ i, 0 < gap t i) (hqpos : ∀ i, 0 < gap s i)
    (hpSpeed : ∀ i, ‖p (i+1)-p i‖ ≤ cap*gap t i)
    (hqSpeed : ∀ i, ‖q (i+1)-q i‖ ≤ velocity*gap s i)
    (hflat : ∀ i, base ≤ i+1 → i < base+4*m-1 → gap t i = A)
    (ha : ∀ r, |a r| ≤ D) (hB : ∀ r, |b r| ≤ D)
    (hshort : (4*(m:ℝ))*D < A)
    (hMargin : (8*(m:ℝ)+velocity*(4*(m:ℝ)))*D ≤ (velocity-cap)*A) :
    ∃ P : ℕ → E, ∃ T : ℕ → ℝ,
      (∀ i, i < base → P i = p i ∧ T i = t i) ∧
      (∀ i, base+4*m-1 ≤ i → P i = q i ∧ T i = s i) ∧
      (∀ i ≥ 1, P (i+m) = P i + (T (i+m)-T i) • u i) ∧
      (∀ i, 0 < gap T i ∧ ‖P (i+1)-P i‖ ≤ velocity*gap T i) := by
  let K := base+4*m-1
  let dp := phaseRepairs u m base a b
  let dt := timeRepairs m base a b
  let P := splice K (fun i => p i+dp i) q
  let T := splice K (fun i => t i+dt i) s
  obtain ⟨hbefore,hafter,hC⟩ := explicitContactSplice u p q t s hm hb hbase hcontact href ht a b hcoeff
  refine ⟨P,T,hbefore,hafter,hC,?_⟩
  intro i
  by_cases hi : K ≤ i
  · have hi' : K ≤ i+1 := by omega
    have hP₀ : P i = q i := (hafter i hi).1
    have hP₁ : P (i+1) = q (i+1) := (hafter (i+1) hi').1
    have hT₀ : T i = s i := (hafter i hi).2
    have hT₁ : T (i+1) = s (i+1) := (hafter (i+1) hi').2
    have hgap : gap T i = gap s i := by unfold gap; rw [hT₀,hT₁]
    exact ⟨by rw [hgap]; exact hqpos i, by rw [hgap,hP₀,hP₁]; exact hqSpeed i⟩
  · by_cases hpre : i+1 < base
    · have hP₀ : P i = p i := (hbefore i (by omega)).1
      have hP₁ : P (i+1) = p (i+1) := (hbefore (i+1) hpre).1
      have hT₀ : T i = t i := (hbefore i (by omega)).2
      have hT₁ : T (i+1) = t (i+1) := (hbefore (i+1) hpre).2
      have hh : gap T i = gap t i := by unfold gap; rw [hT₀,hT₁]
      rw [hP₀,hP₁,hh]
      exact ⟨hpos i, (hpSpeed i).trans (mul_le_mul_of_nonneg_right hcap (hpos i).le)⟩
    · have hiK : i ≤ K := by omega
      have hiK' : i+1 ≤ K := by omega
      have hgap : gap T i = A + (dt (i+1)-dt i) := by
        have hA := hflat i (by omega) (lt_of_not_ge hi)
        unfold gap at hA ⊢
        simp only [T,splice,if_pos hiK,if_pos hiK']
        rw [← hA]
        ring
      have hdabs : |dt (i+1)-dt i| ≤ (4*(m:ℝ))*D :=
        (abs_sub _ _).trans (by
          have h0 := norm_timeRepairs m base a b ha hB i
          have h1 := norm_timeRepairs m base a b ha hB (i+1)
          change |dt i| ≤ _ at h0
          change |dt (i+1)| ≤ _ at h1
          nlinarith only [h0,h1])
      have ht' : A-(4*(m:ℝ))*D ≤ gap T i := by rw [hgap]; linarith only [(abs_le.mp hdabs).1]
      have hDelta (j : ℕ) : ‖dp j‖ ≤ (m:ℝ)*(4*D) := norm_phaseRepairs u hu m base a b ha hB j
      have hs' : ‖P (i+1)-P i‖ ≤ cap*A+(8*(m:ℝ))*D := by
        have hs₀ := hpSpeed i
        rw [hflat i (by omega) (lt_of_not_ge hi)] at hs₀
        simp only [P,splice,if_pos hiK,if_pos hiK']
        rw [show p (i+1)+dp (i+1)-(p i+dp i) =
          (p (i+1)-p i)+(dp (i+1)-dp i) by abel]
        refine (norm_add_le _ _).trans ?_
        exact (add_le_add hs₀ (norm_sub_le _ _)).trans (by nlinarith only [hDelta i,hDelta (i+1)])
      refine ⟨lt_of_lt_of_le (sub_pos.mpr hshort) ht',?_⟩
      have hA := mul_le_mul_of_nonneg_left ht' hv₀
      exact hs'.trans (by nlinarith only [hA,hMargin])


end Guardian2255Tail
end Guardian2255TailSection

section Guardian2256ShrinkSection
open Guardian2230Ramp Guardian2240Geometry Guardian2245Ladder Guardian2255Tail Guardian2255Bounded Guardian2251Plateau
open Filter
open scoped Topology

namespace Guardian2256Shrink

theorem concretePositiveWindows (ρ : ℂ) (m : ℕ) (h : ‖ρ‖ = 1) (hne : ρ ≠ 1)
    (lower upper ε : ℝ) (hlow : 0 < lower) (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Set.Icc lower upper, ∀ y ∈ Set.Icc lower upper, |x-y| < η →
    ∀ (k d : ℕ) (τ center : ℝ) (C D : ℂ), 0 < τ → d ≤ m → d ≤ k →
      |centeredTime x τ center k (k-d) - centeredTime y τ center k (k-d)| < τ*ε ∧
      ‖displacement (centeredPosition ρ x τ m k C) (k-d) -
        displacement (centeredPosition ρ y τ m k D) (k-d)‖ < τ*ε := by
  let W (r : ℝ) (d : Fin (m+1)) : ℝ × ℂ :=
    (geomSum r d.val/r^d.val, stepProfile ρ r m/(r:ℂ)^d.val)
  have hSet : Set.Icc lower upper ⊆ Set.Ioi 0 := fun r h => hlow.trans_le h.1
  have hW (d : Fin (m+1)) : ContinuousOn (fun r => W r d) (Set.Icc lower upper) := by
    apply ContinuousOn.prodMk
    · have hg : Continuous (fun r : ℝ => geomSum r d.val) := by
        unfold geomSum
        exact continuous_finsetSum _ fun _ _ => continuous_id.pow _
      exact hg.continuousOn.div (continuous_id.pow _).continuousOn
        (fun r hr => pow_ne_zero _ (ne_of_gt (hSet hr)))
    · exact ((continuousStepProfile ρ m h hne).mono hSet).div
        (Complex.continuous_ofReal.pow _).continuousOn
        (fun r hr => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hSet hr))))
  obtain ⟨η,hη,huniform⟩ := uniformFiniteWindow lower upper W hW ε hε
  refine ⟨η,hη,?_⟩
  intro x hx y hy hxy k d τ center C D hτ hdm hdk
  let r : Fin (m+1) := ⟨d,by omega⟩
  have hboth := huniform x hx y hy hxy r
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hboth
  change |geomSum x d/x^d-geomSum y d/y^d| < ε ∧
      ‖stepProfile ρ x m/(x:ℂ)^d-stepProfile ρ y m/(y:ℂ)^d‖ < ε at hboth
  have hxpos := hSet hx
  have hypos := hSet hy
  constructor
  · rw [centeredTime_backward x τ center hxpos k d hdk,
        centeredTime_backward y τ center hypos k d hdk]
    rw [show center-τ*(geomSum x d/x^d)-(center-τ*(geomSum y d/y^d)) =
      -(τ*(geomSum x d/x^d-geomSum y d/y^d)) by ring, abs_neg, abs_mul, abs_of_pos hτ]
    exact mul_lt_mul_of_pos_left hboth.1 hτ
  · rw [centered_displacement_backward ρ x τ hxpos m k d hdk C,
        centered_displacement_backward ρ y τ hypos m k d hdk D, ← mul_sub, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_pow, h, one_pow, mul_one]
    exact mul_lt_mul_of_pos_left hboth.2 hτ

theorem targetTailClose (ρ : ℂ) (m k : ℕ) (hk : m ≤ k) (hρ : ‖ρ‖ = 1) (hρne : ρ ≠ 1)
    (A t₀ ε : ℝ) (C : ℂ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ r : ℝ, ∃ D : ℂ, 0 < r ∧ r < 1 ∧
      centeredPosition ρ r A m k D k = steadyPosition ρ 1 A m C k ∧
      ∀ i, k-m ≤ i → i ≤ k →
        |steadyTime 1 A t₀ i - centeredTime r A (steadyTime 1 A t₀ k) k i| < A*ε ∧
        ‖steadyPosition ρ 1 A m C i - centeredPosition ρ r A m k D i‖ ≤ (m:ℝ)*(A*ε) := by
  obtain ⟨η,hη,hW⟩ := concretePositiveWindows ρ m hρ hρne (1/2) 1 ε (by norm_num) hε
  let r := 1-min (η/2) (1/4)
  have hdist : 0 < min (η/2) (1/4) := lt_min (by positivity) (by norm_num)
  have hr0 : 0 < r := by dsimp [r]; linarith [min_le_right (η/2) (1/4:ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrmem : r ∈ Set.Icc (1/2:ℝ) 1 := by
    exact ⟨by dsimp [r]; linarith [min_le_right (η/2) (1/4:ℝ)],hr1.le⟩
  have hdist' : |(1:ℝ)-r| < η := by
    rw [abs_of_pos (sub_pos.mpr hr1)]
    dsimp [r]
    linarith [min_le_left (η/2) (1/4:ℝ)]
  let oldP := steadyPosition ρ 1 A m C
  let oldT := steadyTime 1 A t₀
  let D := oldP k-centeredPosition ρ r A m k 0 k
  let newP := centeredPosition ρ r A m k D
  let newT := centeredTime r A (oldT k) k
  have hmatch : newP k = oldP k := by
    simp only [newP,D,centeredPosition,steadyPosition,zero_add]
    abel_nf
  have hOldP : centeredPosition ρ 1 A m k C = oldP := by
    simpa only [one_pow,mul_one] using steadyPosition_recenter ρ 1 A one_pos m k C
  have hOldT : centeredTime 1 A (oldT k) k = oldT := by
    simpa only [one_pow,mul_one] using steadyTime_recenter 1 A t₀ one_pos k
  have hb (d : ℕ) (hd : d ≤ m) :
      |oldT (k-d)-newT (k-d)| < A*ε ∧
      ‖displacement oldP (k-d)-displacement newP (k-d)‖ < A*ε := by
    have h := hW 1 (by norm_num) r hrmem hdist' k d A (oldT k) C D hA hd (by omega)
    rwa [hOldP,hOldT] at h
  let e (i : ℕ) := oldP i-newP i
  have hE (d : ℕ) (hd : d ≤ m) : ‖e (k-d)‖ ≤ (d:ℝ)*(A*ε) := by
    induction d with
    | zero => simp [e,hmatch]
    | succ d ih =>
      have hj : k-(d+1)+1 = k-d := by omega
      have he : e (k-(d+1)) = e (k-d) -
          (displacement oldP (k-(d+1))-displacement newP (k-(d+1))) := by
        simp only [displacement,hj,e]
        abel_nf
      rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (ih (by omega)) (hb (d+1) hd).2.le)
  refine ⟨r,D,hr0,hr1,hmatch,?_⟩
  intro i hi hki
  have hidx : k-(k-i)=i := by omega
  have hd : k-i ≤ m := by omega
  refine ⟨?_,?_⟩
  · have h := (hb (k-i) hd).1
    rwa [hidx] at h
  · have hh := hE (k-i) hd
    rw [hidx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))

theorem exactDiscreteJourney {m : ℕ} (hm : 0 < m) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (hρne : ρ ≠ 1) (hpow : ρ^(m+1) = 1) (hz : (ρ^m).im ≠ 0)
    {v : ℝ} (hv : (m:ℝ) < v) :
    ∃ (P : ℕ → ℂ) (T : ℕ → ℝ),
      0 < T 0 ∧ v*T 0 = 1+T 0 ∧
      (∀ i ≤ m, P i = ((1+T i:ℝ):ℂ)*ρ^i) ∧
      HasContacts m (fun i => ρ^(i-1)) P T ∧
      (∀ i, 0 < gap T i ∧ ‖P (i+1)-P i‖ ≤ v*gap T i) ∧
      ∃ (K : ℕ) (r A B : ℝ) (C : ℂ), 0 < r ∧ r < 1 ∧ 0 < A ∧
        ∀ i ≥ K, P i = steadyPosition ρ r A m C i ∧ T i = steadyTime r A B i := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hv₁ : 1 < v := hm₁.trans_lt hv
  have hv₀ : 0 < v := by linarith
  let u (i : ℕ) := ρ^(i-1)
  have hu (i : ℕ) : ‖u i‖ = 1 := by simp [u,norm_pow,hρ]
  let L := coefficientBound ‖1-ρ^m‖ (ρ^m)
  have hL : 0 < L := by
    apply coefficientBound_pos
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.one_im] at he
    exact hz he.symm
  let W := 8*(m:ℝ)+v*(4*(m:ℝ))
  have hW : 0 < W := by dsimp [W]; positivity
  let d := min (1/(8*(m:ℝ))) ((v-(m:ℝ))/(2*W))
  have hd : 0 < d := lt_min (by positivity) (by positivity [sub_pos.mpr hv])
  let ε := d/(4*L*((m:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ := min ε ((v-(m:ℝ))/2)
  have hδ : 0 < δ := lt_min hε (by positivity [sub_pos.mpr hv])
  have hδε : δ ≤ ε := min_le_left _ _
  have hδv : δ ≤ (v-(m:ℝ))/2 := min_le_right _ _
  obtain ⟨t,init,hStage,ht₀,hChase,hInit,j,A,t₀,C,hj,hA,hOldTime,hOldAnchor,hNear⟩ :=
    genuineStartAndClosePlateau hm ρ hρ hρne hpow hδ hv₁
  let p := motion m hm ρ init t
  let oldP := steadyPosition ρ 1 A m C
  let oldT := steadyTime 1 A t₀
  let base := m*(j+2)
  have hb₁ : j+1 ≤ base := by
    have hh := Nat.mul_le_mul_right (j+2) (show 1 ≤ m by omega)
    dsimp [base]
    omega
  have hb₂ : m+1 ≤ base := by
    have hh := Nat.mul_le_mul_left m (show 2 ≤ j+2 by omega)
    dsimp [base]
    omega
  have hbase : base % m = 0 := by simp [base]
  let K := base+4*m-1
  have hK : m ≤ K := by dsimp [K]; omega
  have hJK : j ≤ K := by dsimp [K]; omega
  obtain ⟨r,C',hr,hr₁,_,hWindow⟩ := targetTailClose ρ m K hK hρ hρne A t₀ ε C hA hε
  let q := centeredPosition ρ r A m K C'
  let s := centeredTime r A (oldT K) K
  have hAlign : t K = s K := (hOldTime K hJK).trans (centeredTime_start r A (oldT K) K).symm
  let B := A/r^K
  have hB : 0 < B := by dsimp [B]; positivity
  let S₀ := oldT K-B*geomSum r K
  have hTail := allRateSteady ρ r B S₀ m C' (by omega) hρ hρne hpow hr hB.le
  have hOldC : HasContacts m u p t := contactPositions_hasContacts m hm u t init
  have hNewC : HasContacts m u q s := hTail.1
  have hTpos (i : ℕ) : 0 < gap s i := by
    change 0 < steadyTime r B S₀ (i+1)-steadyTime r B S₀ i
    rw [steady_duration]
    positivity
  have hShort : (4*(m:ℝ))*(A*d) < A := by
    have hh := (le_div_iff₀ (show 0 < 8*(m:ℝ) by positivity)).mp (min_le_left
      (1/(8*(m:ℝ))) ((v-(m:ℝ))/(2*W)))
    change d*(8*(m:ℝ)) ≤ 1 at hh
    have hh' := mul_le_mul_of_nonneg_left hh hA.le
    nlinarith only [hh',hA]
  have hMargin : W*(A*d) ≤ (v-((m:ℝ)+δ))*A := by
    have hh := (le_div_iff₀ (show 0 < 2*W by positivity)).mp (min_le_right
      (1/(8*(m:ℝ))) ((v-(m:ℝ))/(2*W)))
    change d*(2*W) ≤ v-(m:ℝ) at hh
    have hh' := mul_le_mul_of_nonneg_left hh hA.le
    have hh'' := mul_le_mul_of_nonneg_left hδv hA.le
    nlinarith only [hh',hh'']
  have hQSpeed (i : ℕ) : ‖q (i+1)-q i‖ ≤ v*gap s i := by
    exact (hTail.2 i).trans (mul_le_mul_of_nonneg_right hv.le (hTpos i).le)
  let target (i : ℕ) := q i+(t i-s i) • u i-p i
  have hCoeff (aPhase : Fin m) : ∃ a b : ℝ,
      a • (u (base+aPhase.val-m)-u (base+aPhase.val)) +
      b • (u (base+aPhase.val)-u (base+aPhase.val+m)) =
      target (base+3*m+aPhase.val) ∧ |a| ≤ A*d ∧ |b| ≤ A*d := by
    let i := base+3*m+aPhase.val
    have hLow : K-m ≤ i := by dsimp [K,i]; omega
    have hHigh : i ≤ K := by dsimp [K,i]; have := aPhase.isLt; omega
    have hOldLow : j ≤ i := by dsimp [i]; omega
    obtain ⟨hTime,hPos⟩ := hWindow i hLow hHigh
    have hOldShift := (hNear i hOldLow).2
    have hRaw : ‖target i‖ ≤ (m:ℝ)*(A*ε)+A*ε+(m:ℝ)*(δ*A) := by
      have ht' : |t i-s i| < A*ε := by simpa only [hOldTime i hOldLow] using hTime
      have hp' : ‖q i-oldP i‖ ≤ (m:ℝ)*(A*ε) := by simpa only [norm_sub_rev] using hPos
      have hp'' : ‖oldP i-p i‖ ≤ (m:ℝ)*(δ*A) := by simpa only [norm_sub_rev] using hOldShift
      have hsc : ‖(t i-s i) • u i‖ ≤ A*ε := by
        rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
        exact ht'.le
      unfold target
      rw [show q i+(t i-s i) • u i-p i =
        ((q i-oldP i)+(t i-s i) • u i)+(oldP i-p i) by abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hp' hsc)) hp'')
    have hRaw' : L*‖target i‖ ≤ A*d := by
      have hLittle := mul_le_mul_of_nonneg_left hδε (show 0 ≤ (m:ℝ)*A by positivity)
      have hXX : (m:ℝ)*(A*ε)+A*ε+(m:ℝ)*(δ*A) ≤ 2*((m:ℝ)+1)*A*ε := by
        nlinarith only [hLittle, mul_pos hA hε]
      have hEq : L*(2*((m:ℝ)+1)*A*ε) = A*d/2 := by
        dsimp [ε]
        field_simp; norm_num
      refine (mul_le_mul_of_nonneg_left (hRaw.trans hXX) hL.le).trans ?_
      rw [hEq]
      linarith only [mul_pos hA hd]
    obtain ⟨a,b,hEq,ha,hb⟩ := cyclicColumnsBounded ρ
      (show m+1 ≤ base+aPhase.val by omega) hρ hz (target i)
    refine ⟨a,b,?_,ha.trans hRaw',hb.trans hRaw'⟩
    dsimp [u]
    exact hEq
  choose a b hcoeff using hCoeff
  have hCoeffEq (r : Fin m) := (hcoeff r).1
  have hca (r : Fin m) := (hcoeff r).2.1
  have hcb (r : Fin m) := (hcoeff r).2.2
  obtain ⟨P,T,hBefore,hAfter,hContacts,hSpeed⟩ := speedAndContactsSplice u p q t s hm
    (by omega) hbase hOldC hNewC hAlign (fun i => (hu i).le) a b hCoeffEq hv₀.le
    (by linarith) hStage.positive hTpos hStage.speed hQSpeed
    (fun i hi _ => (hNear i (by omega)).1) hca hcb hShort hMargin
  have hFirst := hBefore 0 (by omega)
  refine ⟨P,T,by rwa [hFirst.2],by rwa [hFirst.2],?_,hContacts,hSpeed, K,r,B,S₀,C',hr,hr₁,hB,hAfter⟩
  intro i hi
  obtain ⟨hiP,hiT⟩ := hBefore i (by omega)
  rw [hiP,hiT]
  exact hInit i hi

theorem terminalLimits (ρ : ℂ) (m : ℕ) (r A B : ℝ) (C : ℂ)
    (hρ : ‖ρ‖ = 1) (h₀ : 0 < r) (h₁ : r < 1) :
    Tendsto (steadyPosition ρ r A m C) atTop (𝓝 C) ∧
    Tendsto (steadyTime r A B) atTop (𝓝 (B+A/(1-r))) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he (j : ℕ) : ‖steadyPosition ρ r A m C j-C‖ =
        (|A| *‖amplitude ρ r m‖)*r^j := by
      rw [show steadyPosition ρ r A m C j-C =
          (A:ℂ)*(r:ℂ)^j*ρ^j*amplitude ρ r m by unfold steadyPosition; abel_nf]
      simp only [norm_mul,norm_pow,hρ,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀]
      ring
    simp_rw [he]
    simpa using hpow.const_mul (|A| *‖amplitude ρ r m‖)
  · have hg (j : ℕ) : geomSum r j = (1-r^j)/(1-r) := by
      apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm (ne_of_lt h₁)))).2
      linarith only [geomSum_rel r j]
    change Tendsto (fun j : ℕ => B+A*geomSum r j) atTop (𝓝 (B+A/(1-r)))
    simp_rw [hg]
    have hmid : Tendsto (fun j : ℕ => 1-r^j) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hpow
    convert (tendsto_const_nhds (x := B)).add ((hmid.div_const (1-r)).const_mul A) using 1
    rw [mul_one_div]


end Guardian2256Shrink
end Guardian2256ShrinkSection

section Guardian2300ArcsSection
open Set MeasureTheory
open scoped Topology

namespace Guardian2300Arcs

noncomputable def midpoint (t : ℕ → ℝ) (i : ℕ) : ℝ := (t i+t (i+1))/2

def arc (t : ℕ → ℝ) (i : ℕ) : Set ℝ := Ioc (t i) (t (i+1))

theorem arc_unique {t : ℕ → ℝ} (ht : StrictMono t) {i j : ℕ} {x : ℝ}
    (hi : x ∈ arc t i) (hj : x ∈ arc t j) : i = j := by
  rcases lt_trichotomy i j with hij | he | hij
  · exact False.elim ((not_lt_of_ge (hi.2.trans (ht.monotone (by omega)))) hj.1)
  · exact he
  · exact False.elim ((not_lt_of_ge (hj.2.trans (ht.monotone (by omega)))) hi.1)

noncomputable def pulse {E : Type*} [AddGroup E] (v : E) (t : ℕ → ℝ)
    (U W : ℕ → E) (i : ℕ) (x : ℝ) : E := by
  classical
  exact if x ∈ arc t i then (if x ≤ midpoint t i then U i else W i) - v else 0

noncomputable def control (v : ℂ) (t : ℕ → ℝ) (U W : ℕ → ℂ) (x : ℝ) : ℂ :=
  v + ∑' i, pulse v t U W i x

theorem measurable_control (v : ℂ) (t : ℕ → ℝ) (U W : ℕ → ℂ) :
    Measurable (control v t U W) := by
  refine measurable_const.add (Measurable.tsum fun i => ?_)
  classical
  unfold pulse
  exact Measurable.ite (show MeasurableSet (arc t i) from measurableSet_Ioc)
    ((Measurable.ite (show MeasurableSet (Iic (midpoint t i)) from measurableSet_Iic)
      (measurable_const (a := U i)) (measurable_const (a := W i))).sub measurable_const) measurable_const

theorem control_on_arc {v : ℂ} {t : ℕ → ℝ} (ht : StrictMono t) (U W : ℕ → ℂ)
    {i : ℕ} {x : ℝ} (hx : x ∈ arc t i) :
    control v t U W x = if x ≤ midpoint t i then U i else W i := by
  unfold control
  rw [tsum_eq_single i]
  · simp [pulse,hx]
  · intro j hj
    have h : x ∉ arc t j := fun hz => hj (arc_unique ht hz hx)
    simp [pulse,h]

theorem control_off_arcs (v : ℂ) (t : ℕ → ℝ) (U W : ℕ → ℂ) {x : ℝ}
    (hx : ∀ i, x ∉ arc t i) : control v t U W x = v := by
  simp [control,pulse,hx]

theorem control_norm (v : ℂ) (t : ℕ → ℝ) (ht : StrictMono t) (U W : ℕ → ℂ) (s : ℝ)
    (hv : ‖v‖ = s) (hU : ∀ i, ‖U i‖ = s) (hW : ∀ i, ‖W i‖ = s) (x : ℝ) :
    ‖control v t U W x‖ = s := by
  by_cases h : ∃ i, x ∈ arc t i
  · obtain ⟨i,hi⟩ := h
    rw [control_on_arc ht U W hi]
    split <;> simp [hU,hW]
  · rw [control_off_arcs v t U W (not_exists.mp h), hv]

theorem bounded_integrable_Icc {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (a b : ℝ) : IntegrableOn f (Icc a b) volume := by
  let μ := volume.restrict (Icc a b)
  have hg : Integrable (fun _ : ℝ => B) μ :=
    integrableOn_const (μ := volume) (C := B) measure_Icc_lt_top.ne
  exact hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)

theorem bounded_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact (bounded_integrable_Icc hf B hB (min a b) (max a b)).mono_set Ioc_subset_Icc_self

theorem integral_on_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (c : E) (hc : ∀ x ∈ Ioc a b, f x = c) :
    ∫ x in a..b, f x = (b-a) • c := by
  rw [← intervalIntegral.integral_const c]
  apply intervalIntegral.integral_congr_ae'
  · exact Filter.Eventually.of_forall hc
  · exact Filter.Eventually.of_forall fun x hx => False.elim ((not_lt_of_ge (hx.2.trans hab)) hx.1)

theorem control_integral_arc (v : ℂ) (t : ℕ → ℝ) (ht : StrictMono t) (U W : ℕ → ℂ)
    (s : ℝ) (hv : ‖v‖ = s) (hU : ∀ i, ‖U i‖ = s) (hW : ∀ i, ‖W i‖ = s)
    (i : ℕ) :
    ∫ x in t i..t (i+1), control v t U W x =
      (((t (i+1)-t i)/2):ℝ) • (U i+W i) := by
  let M := midpoint t i
  let V := control v t U W
  have hm₁ : t i ≤ M := by dsimp [M,midpoint]; linarith [ht (show i < i+1 by omega)]
  have hm₂ : M ≤ t (i+1) := by dsimp [M,midpoint]; linarith [ht (show i < i+1 by omega)]
  have hBound : ∀ x, ‖V x‖ ≤ s := fun x => (control_norm v t ht U W s hv hU hW x).le
  have hi₁ := bounded_intervalIntegrable (measurable_control v t U W) s hBound (t i) M
  have hi₂ := bounded_intervalIntegrable (measurable_control v t U W) s hBound M (t (i+1))
  have hA : ∫ x in t i..M, V x = (M-t i) • U i := by
    apply integral_on_const hm₁
    intro x hx
    dsimp [V]
    rw [control_on_arc ht U W (show x ∈ arc t i from ⟨hx.1,hx.2.trans hm₂⟩),if_pos hx.2]
  have hB : ∫ x in M..t (i+1), V x = (t (i+1)-M) • W i := by
    apply integral_on_const hm₂
    intro x hx
    dsimp [V]
    rw [control_on_arc ht U W (show x ∈ arc t i from ⟨hm₁.trans_lt hx.1,hx.2⟩),if_neg (not_le.mpr hx.1)]
  change ∫ x in t i..t (i+1), V x = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,hA,hB,smul_add]
  have hM₁ : M-t i = (t (i+1)-t i)/2 := by dsimp [M,midpoint]; ring
  have hM₂ : t (i+1)-M = (t (i+1)-t i)/2 := by dsimp [M,midpoint]; ring
  rw [hM₁,hM₂]

theorem velocityPair (d : ℂ) (τ s : ℝ) (hτ : 0 < τ) (hs : 0 ≤ s) (h : ‖d‖ ≤ s*τ) :
    ∃ U W : ℂ, ‖U‖ = s ∧ ‖W‖ = s ∧ (τ/2) • (U+W) = d := by
  let w := d/(τ:ℂ)
  have hτ' : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
  have hw : ‖w‖ ≤ s := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hτ.le]
    exact (div_le_iff₀ hτ).2 h
  have hxy : w.re^2+w.im^2 ≤ s^2 := by
    have hMul := mul_nonneg (sub_nonneg.mpr hw) (add_nonneg hs (norm_nonneg w))
    have hs' : ‖w‖^2 ≤ s^2 := by nlinarith only [hMul]
    rw [Complex.sq_norm,Complex.normSq_apply] at hs'
    nlinarith only [hs']
  obtain ⟨x,y,h₁,h₂⟩ := Guardian2200Pilot.twoVelocityConstantSpeed w.re w.im s hxy
  let z : ℂ := ⟨x,y⟩
  have hU : ‖w+z‖ = s := by
    have hS := Complex.sq_norm (w+z)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im] at hS
    change ‖w+z‖^2 = (w.re+x)*(w.re+x)+(w.im+y)*(w.im+y) at hS
    have he : ‖w+z‖^2 = s^2 := by nlinarith only [hS,h₁]
    have hf : (‖w+z‖-s)*(‖w+z‖+s) = 0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with hl | hl <;> linarith only [hl,hs,norm_nonneg (w+z)]
  have hW : ‖w-z‖ = s := by
    have hS := Complex.sq_norm (w-z)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hS
    change ‖w-z‖^2 = (w.re-x)*(w.re-x)+(w.im-y)*(w.im-y) at hS
    have he : ‖w-z‖^2 = s^2 := by nlinarith only [hS,h₂]
    have hf : (‖w-z‖-s)*(‖w-z‖+s) = 0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with hl | hl <;> linarith only [hl,hs,norm_nonneg (w-z)]
  refine ⟨w+z,w-z,hU,hW,?_⟩
  rw [Algebra.smul_def]
  change ((τ/2:ℝ):ℂ)*((w+z)+(w-z)) = d
  rw [Complex.ofReal_div,Complex.ofReal_ofNat]
  calc
    _ = (τ:ℂ)*w := by ring
    _ = d := by exact mul_div_cancel₀ d hτ'

theorem realizesDiscreteGuardian (P : ℕ → ℂ) (t : ℕ → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (ht : StrictMono t) (ht₀ : 0 < t 0) (hP₀ : P 0 = ((s*t 0:ℝ):ℂ))
    (hSpeed : ∀ i, ‖P (i+1)-P i‖ ≤ s*(t (i+1)-t i)) :
    ∃ V : ℝ → ℂ, Measurable V ∧ (∀ x, ‖V x‖ = s) ∧
      ∀ i, ∫ x in (0:ℝ)..t i, V x = P i := by
  have hExist (i : ℕ) := velocityPair (P (i+1)-P i) (t (i+1)-t i) s
    (sub_pos.mpr (ht (by omega))) hs (hSpeed i)
  choose U W hU hW hStep using hExist
  let V := control (s:ℂ) t U W
  have hS : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hs]
  have hMeas : Measurable V := measurable_control _ _ _ _
  have hV (x : ℝ) : ‖V x‖ = s := control_norm _ _ ht _ _ _ hS hU hW x
  have hBound : ∀ x, ‖V x‖ ≤ s := fun x => (hV x).le
  refine ⟨V,hMeas,hV,?_⟩
  intro i
  induction i with
  | zero =>
    have hV₀ : ∫ x in (0:ℝ)..t 0, V x = (t 0-0) • (s:ℂ) := by
      apply integral_on_const ht₀.le
      intro x hx
      apply control_off_arcs
      intro j hj
      exact (not_lt_of_ge (hx.2.trans (ht.monotone (Nat.zero_le j)))) hj.1
    rw [hV₀,hP₀,sub_zero,Algebra.smul_def]
    change (t 0:ℂ)*(s:ℂ) = ((s*t 0:ℝ):ℂ)
    push_cast
    ring
  | succ i ih =>
    have h₁ := bounded_intervalIntegrable hMeas s hBound 0 (t i)
    have h₂ := bounded_intervalIntegrable hMeas s hBound (t i) (t (i+1))
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,ih]
    rw [control_integral_arc _ _ ht _ _ s hS hU hW i,hStep i]
    abel_nf


end Guardian2300Arcs
end Guardian2300ArcsSection

section Guardian2305StarsSection
open Set MeasureTheory Filter Guardian2300Arcs Guardian2230Ramp
open scoped Topology

namespace Guardian2305Stars

def cycleLabel (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ hn⟩

theorem cycleLabel_add (n : ℕ) (hn : 0 < n) (i : ℕ) :
    cycleLabel n hn (i+n) = cycleLabel n hn i := by
  apply Fin.ext
  simp [cycleLabel]

noncomputable def carries {ι : Type*} (t : ℕ → ℝ) (label : ℕ → ι) (x : ℝ) : Option ι := by
  classical
  exact if h : ∃ i, x ∈ arc t i then some (label (Classical.choose h)) else none

theorem carries_arc {ι : Type*} {t : ℕ → ℝ} (ht : StrictMono t)
    (label : ℕ → ι) {x : ℝ} {i : ℕ} (hx : x ∈ arc t i) : carries t label x = some (label i) := by
  classical
  have h : ∃ j, x ∈ arc t j := ⟨i,hx⟩
  have hh : Classical.choose h = i := arc_unique ht (Classical.choose_spec h) hx
  simp only [carries,dif_pos h,hh]

theorem carries_iff {ι : Type*} {t : ℕ → ℝ} (ht : StrictMono t)
    (label : ℕ → ι) (x : ℝ) (i : ι) :
    carries t label x = some i ↔ ∃ j, label j = i ∧ x ∈ arc t j := by
  constructor
  · intro h
    unfold carries at h
    split at h
    · rename_i h'
      exact ⟨Classical.choose h',Option.some.inj h,Classical.choose_spec h'⟩
    · simp at h
  · rintro ⟨j,rfl,hj⟩
    exact carries_arc ht label hj

noncomputable def followerVelocity {ι : Type*} (V : ℝ → ℂ) (carry : ℝ → Option ι)
    (u : ι → ℂ) (i : ι) (x : ℝ) : ℂ := by
  classical
  exact if carry x = some i then V x else u i

noncomputable def followerPosition {ι : Type*} (V : ℝ → ℂ) (carry : ℝ → Option ι)
    (u : ι → ℂ) (i : ι) (x : ℝ) : ℂ :=
  u i + ∫ y in (0:ℝ)..x, followerVelocity V carry u i y

theorem measurable_follower {ι : Type*} {t : ℕ → ℝ} (ht : StrictMono t) (label : ℕ → ι)
    {V : ℝ → ℂ} (hV : Measurable V) (u : ι → ℂ) (i : ι) :
    Measurable (followerVelocity V (carries t label) u i) := by
  classical
  have hE : {x | carries t label x = some i} = ⋃ j : {j : ℕ // label j = i}, arc t j.val := by
    ext x
    rw [mem_ofPred_eq,carries_iff ht] -- membership in the countable arcs
    simp only [mem_iUnion,Subtype.exists]
    constructor
    · rintro ⟨j,hj,hx⟩
      exact ⟨j,hj,hx⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨j,hj,hx⟩
  have hM : MeasurableSet {x | carries t label x = some i} := by
    rw [hE]
    exact MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
  exact Measurable.ite hM hV measurable_const

theorem follower_bounded {ι : Type*} (V : ℝ → ℂ) (carry : ℝ → Option ι)
    (u : ι → ℂ) (i : ι) (s : ℝ) (hV : ∀ x, ‖V x‖ ≤ s) (hu : ‖u i‖ ≤ s) :
    ∀ x, ‖followerVelocity V carry u i x‖ ≤ s := by
  intro x
  unfold followerVelocity
  split
  · exact hV x
  · exact hu

theorem integrates_follower_if_free {ι : Type*} (V : ℝ → ℂ) (carry : ℝ → Option ι)
    (u : ι → ℂ) (i : ι) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioc a b, carry x ≠ some i) :
    ∫ x in a..b, followerVelocity V carry u i x = (b-a) • u i := by
  apply integral_on_const hab
  intro x hx
  simp [followerVelocity,h x hx]

theorem follower_follows {ι : Type*} (V : ℝ → ℂ) (carry : ℝ → Option ι)
    (u : ι → ℂ) (i : ι) {a b : ℝ} (hab : a ≤ b)
    (hV : IntervalIntegrable V volume a b) (hVa : IntervalIntegrable V volume 0 a)
    (hF : IntervalIntegrable (followerVelocity V carry u i) volume a b)
    (hFa : IntervalIntegrable (followerVelocity V carry u i) volume 0 a)
    (h : ∀ x ∈ Ioc a b, carry x = some i)
    (hStart : followerPosition V carry u i a = ∫ x in (0:ℝ)..a, V x) :
    followerPosition V carry u i b = ∫ x in (0:ℝ)..b, V x := by
  have he : ∫ x in a..b, followerVelocity V carry u i x = ∫ x in a..b, V x := by
    apply intervalIntegral.integral_congr_ae'
    · exact Filter.Eventually.of_forall (fun x hx => by simp [followerVelocity,h x hx])
    · exact Filter.Eventually.of_forall (fun x hx => False.elim ((not_lt_of_ge (hx.2.trans hab)) hx.1))
  unfold followerPosition at hStart ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hFa hF,
    ← intervalIntegral.integral_add_adjacent_intervals hVa hV,← add_assoc,hStart,he]

theorem power_cycle (ρ : ℂ) {n : ℕ} (hn : 0 < n) (hpow : ρ^n = 1) (j : ℕ) :
    ρ^(cycleLabel n hn j).val = ρ^j := by
  have h := Nat.mod_add_div j n
  change ρ^(j%n) = ρ^j
  calc
    _ = ρ^(j%n)*((ρ^n)^(j/n)) := by rw [hpow,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,h]

theorem free_before_first {n : ℕ} (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    {i : ℕ} (hi : i < n) (x : ℝ) (hx : x ≤ t i) :
    carries t (cycleLabel n hn) x ≠ some (cycleLabel n hn i) := by
  intro h
  obtain ⟨j,hj,hxj⟩ := (carries_iff ht _ _ _).mp h
  have hji : j < i := ht.lt_iff_lt.mp (hxj.1.trans_le hx)
  have hEq := congrArg Fin.val hj
  change j%n = i%n at hEq
  rw [Nat.mod_eq_of_lt (hji.trans hi),Nat.mod_eq_of_lt hi] at hEq
  omega

theorem free_between {n : ℕ} (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (j : ℕ) (x : ℝ) (hx : x ∈ Ioc (t (j+1)) (t (j+n))) :
    carries t (cycleLabel n hn) x ≠ some (cycleLabel n hn j) := by
  intro h
  obtain ⟨i,hi,hxi⟩ := (carries_iff ht _ _ _).mp h
  have hj_i : j+1 ≤ i := by
    have hh : t (j+1) < t (i+1) := hx.1.trans_le hxi.2
    have hh' := ht.lt_iff_lt.mp hh
    omega
  have hi_j : i < j+n := ht.lt_iff_lt.mp (hxi.1.trans_le hx.2)
  have hMod : j ≡ i [MOD n] := (congrArg Fin.val hi).symm
  have hdvd : n ∣ i-j := (Nat.modEq_iff_dvd' (by omega)).mp hMod
  have hle := Nat.le_of_dvd (show 0 < i-j by omega) hdvd
  omega

theorem allPickups {m : ℕ} (ρ : ℂ) (hρ : ‖ρ‖ = 1) (hpow : ρ^(m+1) = 1)
    (P : ℕ → ℂ) (t : ℕ → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0)
    (hInit : ∀ i ≤ m, P i = ((1+t i:ℝ):ℂ)*ρ^i)
    (hContacts : HasContacts m (fun i => ρ^(i-1)) P t)
    (V : ℝ → ℂ) (hV : Measurable V) (s : ℝ) (hs : 1 ≤ s) (hS : ∀ x, ‖V x‖ ≤ s)
    (hP : ∀ i, ∫ x in (0:ℝ)..t i, V x = P i) :
    let label := cycleLabel (m+1) (by omega)
    let C := carries t label
    let u (i : Fin (m+1)) := ρ^i.val
    (∀ i, followerPosition V C u (label i) (t i) = P i) ∧
    (∀ x i, C x = some i → followerPosition V C u i x = ∫ y in (0:ℝ)..x, V y) := by
  let n := m+1
  have hn : 0 < n := by dsimp [n]; omega
  let label := cycleLabel n hn
  let C := carries t label
  let u (i : Fin n) := ρ^i.val
  let F := followerVelocity V C u
  let X := followerPosition V C u
  have hIV (a b : ℝ) := bounded_intervalIntegrable hV s hS a b
  have hu (i : Fin n) : ‖u i‖ ≤ s := by simpa [u,norm_pow,hρ] using hs
  have hIF (i : Fin n) (a b : ℝ) :=
    bounded_intervalIntegrable (measurable_follower ht label hV u i) s
      (follower_bounded V C u i s hS (hu i)) a b
  have hC (i : ℕ) {x : ℝ} (hx : x ∈ arc t i) (hstart : X (label i) (t i) = P i) :
      X (label i) x = ∫ y in (0:ℝ)..x, V y := by
    apply follower_follows V C u (label i) hx.1.le (hIV _ _) (hIV _ _) (hIF _ _ _) (hIF _ _ _)
    · intro y hy
      exact carries_arc ht label (show y ∈ arc t i from ⟨hy.1,hy.2.trans hx.2⟩)
    · rw [hP]
      exact hstart
  have hPick (i : ℕ) : X (label i) (t i) = P i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < n
      · have hh : ∫ x in (0:ℝ)..t i, F (label i) x = (t i-0) • u (label i) := by
          apply integrates_follower_if_free V C u _ (ht₀.le.trans (ht.monotone (Nat.zero_le i)))
          intro x hx
          exact free_before_first hn t ht hi x hx.2
        change u (label i) + (∫ x in (0:ℝ)..t i, F (label i) x) = P i
        rw [hh,hInit i (by dsimp [n] at hi; omega),sub_zero,Algebra.smul_def]
        change ρ^(label i).val+(t i:ℂ)*ρ^(label i).val = ((1+t i:ℝ):ℂ)*ρ^i
        rw [power_cycle ρ hn hpow i,Complex.ofReal_add,Complex.ofReal_one]
        ring
      · let j := i-n
        have hji : j < i := by dsimp [j]; omega
        have hjn : j+n = i := by dsimp [j]; omega
        have hRel : X (label j) (t (j+1)) = P (j+1) := by
          rw [hC j (show t (j+1) ∈ arc t j from ⟨ht (by omega),le_rfl⟩) (ih j hji),hP]
        have hFree : ∫ x in t (j+1)..t (j+n), F (label j) x =
            (t (j+n)-t (j+1)) • u (label j) := by
          apply integrates_follower_if_free V C u _ (ht.monotone (by omega))
          exact free_between hn t ht j
        have hEq : X (label j) (t (j+n)) = X (label j) (t (j+1)) +
            (t (j+n)-t (j+1)) • u (label j) := by
          change u (label j)+(∫ x in (0:ℝ)..t (j+n), F (label j) x) =
            u (label j)+(∫ x in (0:ℝ)..t (j+1),F (label j) x)+_
          rw [← intervalIntegral.integral_add_adjacent_intervals (hIF (label j) 0 (t (j+1)))
            (hIF (label j) (t (j+1)) (t (j+n))),hFree,add_assoc]
        have hMatch := hContacts (j+1) (by omega)
        rw [show j+1+m=j+n by dsimp [n]; omega] at hMatch
        simp only [Nat.add_sub_cancel] at hMatch
        have hlabel : label i = label j := by
          rw [← hjn]
          exact cycleLabel_add n hn j
        rw [hlabel,← hjn,hEq,hRel]
        change P (j+1)+(t (j+n)-t (j+1)) • ρ^(label j).val = P (j+n)
        rw [power_cycle ρ hn hpow j,← hMatch]
  exact ⟨hPick,fun x i hi => by
    obtain ⟨j,hj,hx⟩ := (carries_iff ht label x i).mp hi
    rw [← hj]
    exact hC j hx (hPick j)⟩

theorem terminalFollowers {n : ℕ} (hn : 0 < n) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (V : ℝ → ℂ) (hV : Measurable V) (s : ℝ) (hs : 1 ≤ s) (hS : ∀ x, ‖V x‖ ≤ s)
    (P : ℕ → ℂ) (t : ℕ → ℝ) (ht : StrictMono t) (ht₀ : 0 < t 0)
    (L : ℝ) (C : ℂ) (htLim : Tendsto t atTop (𝓝 L)) (hPLim : Tendsto P atTop (𝓝 C))
    (hPick : ∀ i, followerPosition V (carries t (cycleLabel n hn))
        (fun i => ρ^i.val) (cycleLabel n hn i) (t i) = P i) :
    0 < L ∧ ∀ i : Fin n, followerPosition V (carries t (cycleLabel n hn)) (fun i => ρ^i.val) i L = C := by
  let K := carries t (cycleLabel n hn)
  let u (i : Fin n) := ρ^i.val
  let X := followerPosition V K u
  have hLe (i : ℕ) : t i ≤ L := ge_of_tendsto htLim
    (eventually_atTop.2 ⟨i,fun j hj => ht.monotone hj⟩)
  have hL : 0 < L := ht₀.trans_le (hLe 0)
  refine ⟨hL,?_⟩
  intro i
  change X i L = C
  have hUi : ‖u i‖ ≤ s := by simpa [u,norm_pow,hρ] using hs
  have hInt := bounded_intervalIntegrable
    (measurable_follower ht (cycleLabel n hn) hV u i) s
    (follower_bounded V K u i s hS hUi) 0 L
  have hCont0 : ContinuousOn (fun b => ∫ x in (0:ℝ)..b, followerVelocity V K u i x) (Icc 0 L) := by
    have h0 : (0:ℝ) ∈ uIcc 0 L := left_mem_uIcc
    simpa only [uIcc_of_le hL.le] using intervalIntegral.continuousOn_primitive_interval' hInt h0
  have hCont : ContinuousOn (X i) (Icc 0 L) := continuousOn_const.add hCont0
  let a (j : ℕ) := i.val+j*n
  have hLab (j : ℕ) : cycleLabel n hn (a j) = i := by
    apply Fin.ext
    simp only [cycleLabel,a,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  have hA : Tendsto a atTop atTop := tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall fun j => show j ≤ a j by
      dsimp [a]
      have hh := Nat.mul_le_mul_left j (show 1 ≤ n by omega)
      omega) tendsto_id
  have hAL := htLim.comp hA
  have hWithin : Tendsto (fun j => t (a j)) atTop (𝓝[Icc 0 L] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hAL, Filter.Eventually.of_forall ?_⟩
    intro j
    exact ⟨ht₀.le.trans (ht.monotone (Nat.zero_le _)),hLe _⟩
  have hXI := (hCont L (right_mem_Icc.mpr hL.le)).tendsto.comp hWithin
  have hMatch : (fun j => X i (t (a j))) = fun j => P (a j) := by
    funext j
    have h := hPick (a j)
    rwa [hLab j] at h
  change Tendsto (fun j => X i (t (a j))) atTop (𝓝 (X i L)) at hXI
  rw [hMatch] at hXI
  exact tendsto_nhds_unique hXI (hPLim.comp hA)


end Guardian2305Stars
end Guardian2305StarsSection

section Guardian2310RootSection
open Set MeasureTheory Filter Guardian2300Arcs Guardian2305Stars Guardian2256Shrink
open scoped Topology

namespace Guardian2310Root

open OMA.S_mo_402126

noncomputable def toPlane : ℂ →L[ℝ] Plane := Complex.equivRealProdCLM.toContinuousLinearMap

theorem toPlane_apply (z : ℂ) : toPlane z = (z.re,z.im) := rfl

theorem complexToOriginal {n : ℕ} {s L : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (V : ℝ → ℂ) (K : ℝ → Option (Fin n)) (u : Fin n → ℂ) (C : ℂ)
    (hu : ∀ i, toPlane (u i) = outwardDirection i) (hU : ∀ i, ‖u i‖ ≤ s)
    (hV : Measurable V) (hS : ∀ x, ‖V x‖ = s)
    (hF : ∀ i, Measurable (followerVelocity V K u i))
    (hC : ∀ x ∈ Icc 0 L, ∀ i, K x = some i →
      followerPosition V K u i x = ∫ y in (0:ℝ)..x, V y)
    (hM : ∀ i, followerPosition V K u i L = C) :
    canReunite n s := by
  classical
  let G (x : ℝ) := toPlane (V x)
  have hIV (x : ℝ) : IntervalIntegrable V volume 0 x :=
    bounded_intervalIntegrable hV s (fun y => (hS y).le) 0 x
  have hIF (i : Fin n) (x : ℝ) : IntervalIntegrable (followerVelocity V K u i) volume 0 x :=
    bounded_intervalIntegrable (hF i) s (follower_bounded V K u i s (fun y => (hS y).le) (hU i)) 0 x
  have hVel (i : Fin n) : starVelocity G K i = fun x => toPlane (followerVelocity V K u i x) := by
    funext x
    by_cases h : K x = some i
    · simp [starVelocity,followerVelocity,h,G]
    · simp [starVelocity,followerVelocity,h,hu]
  have hGP (x : ℝ) : guardianPosition G x = toPlane (∫ y in (0:ℝ)..x, V y) :=
    toPlane.intervalIntegral_comp_comm (hIV x)
  have hSP (i : Fin n) (x : ℝ) :
      starPosition G K i x = toPlane (followerPosition V K u i x) := by
    unfold starPosition followerPosition
    rw [hVel i, toPlane.intervalIntegral_comp_comm (hIF i x),map_add,hu i]
  refine ⟨hs,L,G,K,hL,?_,?_,?_,?_,toPlane C,?_⟩
  · exact ⟨toPlane.integrable_comp (hIV L).1,toPlane.integrable_comp (hIV L).2⟩
  · intro i
    rw [hVel i]
    exact ⟨toPlane.integrable_comp (hIF i L).1,toPlane.integrable_comp (hIF i L).2⟩
  · exact Filter.Eventually.of_forall fun x => by
      change ((toPlane (V x)).1)^2+((toPlane (V x)).2)^2 = s^2
      rw [toPlane_apply]
      have hSq := Complex.sq_norm (V x)
      rw [hS,Complex.normSq_apply] at hSq
      nlinarith only [hSq]
  · intro x hx i hi
    rw [hSP i x,hGP x,hC x hx i hi]
  · intro i
    rw [hSP i L,hM i]

noncomputable def unitRot (n : ℕ) : ℂ :=
  Complex.exp (((2*Real.pi/(n:ℝ):ℝ):ℂ)*Complex.I)

theorem unitRot_norm (n : ℕ) : ‖unitRot n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem unitRot_pow_angle (n j : ℕ) :
    (unitRot n)^j = Complex.exp (((2*Real.pi*(j:ℝ)/(n:ℝ):ℝ):ℂ)*Complex.I) := by
  unfold unitRot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem unitRot_pow (n : ℕ) (hn : 0 < n) : (unitRot n)^n = 1 := by
  rw [unitRot_pow_angle]
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast (ne_of_gt hn) : (n:ℝ) ≠ 0)]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem unitRot_outward {n : ℕ} (i : Fin n) :
    toPlane ((unitRot n)^i.val) = outwardDirection i := by
  rw [unitRot_pow_angle,toPlane_apply,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rfl

theorem unitRot_two : unitRot 2 = -1 := by
  unfold unitRot
  norm_num only [Nat.cast_ofNat]
  rw [show 2*Real.pi/(2:ℝ) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

theorem unitRot_nonsingular (m : ℕ) (hm : 2 ≤ m) :
    unitRot (m+1) ≠ 1 ∧ ((unitRot (m+1))^m).im ≠ 0 := by
  let a := 2*Real.pi/((m+1:ℕ):ℝ)
  have hn : 2 < ((m+1:ℕ):ℝ) := by exact_mod_cast (show 2 < m+1 by omega)
  have hnp : 0 < ((m+1:ℕ):ℝ) := by linarith
  have ha : 0 < a := by dsimp [a]; positivity [Real.pi_pos]
  have hapi : a < Real.pi := by
    dsimp [a]
    apply (div_lt_iff₀ hnp).2
    nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hn)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha hapi
  constructor
  · intro he
    have hre := congrArg Complex.im he
    change (Complex.exp ((a:ℂ)*Complex.I)).im = 0 at hre
    rw [Complex.exp_ofReal_mul_I_im] at hre
    exact (ne_of_gt hsin) hre
  · rw [unitRot_pow_angle,Complex.exp_ofReal_mul_I_im]
    have hh : 2*Real.pi*(m:ℝ)/((m+1:ℕ):ℝ) = 2*Real.pi-a := by
      dsimp [a]
      push_cast
      field_simp
      ring
    rw [hh,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi,zero_mul,one_mul,zero_sub]
    exact neg_ne_zero.mpr (ne_of_gt hsin)

theorem largeOriginal (m : ℕ) (hm : 2 ≤ m) {speed : ℝ} (hs : (m:ℝ) < speed) :
    canReunite (m+1) speed := by
  let ρ := unitRot (m+1)
  have hrho : ‖ρ‖ = 1 := unitRot_norm _
  have hp : ρ^(m+1) = 1 := unitRot_pow _ (by omega)
  have hsp : 1 ≤ speed := by
    have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact h.trans hs.le
  have hsn : 0 ≤ speed := zero_le_one.trans hsp
  obtain ⟨hρne,hz⟩ := unitRot_nonsingular m hm
  obtain ⟨P,t,ht₀,hFirst,hInit,hContacts,hSpeed,K,r,A,B,C,hr0,hr1,hA,hTail⟩ :=
    exactDiscreteJourney (by omega : 0 < m) ρ hrho hρne hp hz hs
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i => sub_pos.mp (hSpeed i).1
  have hP₀ : P 0 = ((speed*t 0:ℝ):ℂ) := by
    rw [hInit 0 (by omega),pow_zero,mul_one,hFirst]
  obtain ⟨V,hV,hVS,hVI⟩ := realizesDiscreteGuardian P t speed hsn ht ht₀ hP₀ (fun i => (hSpeed i).2)
  let label := cycleLabel (m+1) (by omega)
  let Carry := carries t label
  let u (i : Fin (m+1)) := ρ^i.val
  obtain ⟨hPick,hCar⟩ := allPickups ρ hrho hp P t ht ht₀ hInit hContacts
    V hV speed hsp (fun x => (hVS x).le) hVI
  let L := B+A/(1-r)
  have hh := terminalLimits ρ m r A B C hrho hr0 hr1
  have hLimT : Tendsto t atTop (𝓝 L) :=
    hh.2.congr' (eventually_atTop.2 ⟨K,fun i hi => (hTail i hi).2.symm⟩)
  have hLimP : Tendsto P atTop (𝓝 C) :=
    hh.1.congr' (eventually_atTop.2 ⟨K,fun i hi => (hTail i hi).1.symm⟩)
  obtain ⟨hL,hMeet⟩ := terminalFollowers (by omega : 0 < m+1) ρ hrho V hV speed hsp
    (fun x => (hVS x).le) P t ht ht₀ L C hLimT hLimP hPick
  exact complexToOriginal hL hsn V Carry u C (fun i => unitRot_outward i)
    (fun i => by simpa [u,norm_pow,hrho] using hsp) hV hVS
    (fun i => measurable_follower ht label hV u i) (fun x _ i hi => hCar x i hi) hMeet

theorem twoOriginal {s : ℝ} (hs : 1 < s) : canReunite 2 s := by
  classical
  have hs₀ : 0 < s := by linarith
  have hp : 0 < s-1 := sub_pos.mpr hs
  let a := 1/(s-1)
  let T := (2*s*a+1)/(s-1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : a*(s-1) = 1 := by dsimp [a]; field_simp
  have hAc : s*a = 1+a := by nlinarith only [hA]
  have hT : T*(s-1) = 2*s*a+1 := by dsimp [T]; field_simp
  have haT : a < T := by dsimp [T]; apply (lt_div_iff₀ hp).2; nlinarith only [hA,hAc,ha]
  let V (t : ℝ) : ℂ := if t ≤ a then (s:ℂ) else -(s:ℂ)
  let K (t : ℝ) : Option (Fin 2) := if a < t then some 0 else none
  let u (i : Fin 2) := (unitRot 2)^i.val
  let F := followerVelocity V K u
  let X := followerPosition V K u
  let M : ℂ := ((-1-T:ℝ):ℂ)
  have hV : Measurable V := Measurable.ite (show MeasurableSet (Iic a) from measurableSet_Iic)
    measurable_const measurable_const
  have hVS (t : ℝ) : ‖V t‖ = s := by
    unfold V
    split <;> simp [Complex.norm_real,Real.norm_of_nonneg hs₀.le]
  have hU (i : Fin 2) : ‖u i‖ ≤ s := by simpa [u,norm_pow,unitRot_norm] using hs.le
  have hEast : u 0 = 1 := by simp [u]
  have hWest : u 1 = -1 := by simp [u,unitRot_two]
  have hF (i : Fin 2) : Measurable (F i) := by
    refine Measurable.ite ?_ hV measurable_const
    have hh : {x | K x = some i} = if i = 0 then Ioi a else ∅ := by
      ext x
      by_cases hi : i = 0
      · subst i
        simp [K,ite_eq_left_iff,not_lt]
      · simp only [hi,if_false,mem_empty_iff_false,iff_false,mem_ofPred_eq,K]
        split <;> simp_all
        exact Ne.symm hi
    rw [hh]
    split
    · exact measurableSet_Ioi
    · exact MeasurableSet.empty
  have hIV (x y : ℝ) := bounded_intervalIntegrable hV s (fun t => (hVS t).le) x y
  have hIF (i : Fin 2) (x y : ℝ) := bounded_intervalIntegrable (hF i) s
    (follower_bounded V K u i s (fun t => (hVS t).le) (hU i)) x y
  have hOne : ∫ x in (0:ℝ)..a, V x = ((s*a:ℝ):ℂ) := by
    rw [integral_on_const ha.le (s:ℂ) (fun x hx => if_pos hx.2),sub_zero,Algebra.smul_def]
    change (a:ℂ)*(s:ℂ) = ((s*a:ℝ):ℂ)
    push_cast
    ring
  have hCatch : X 0 a = ∫ x in (0:ℝ)..a, V x := by
    have hh : ∫ x in (0:ℝ)..a, F 0 x = (a-0) • u 0 := by
      apply integrates_follower_if_free V K u 0 ha.le
      intro x hx
      simp [K,not_lt.mpr hx.2]
    change u 0 + (∫ x in (0:ℝ)..a, F 0 x) = _
    rw [hh,hEast,hOne,sub_zero,Algebra.smul_def]
    change 1+(a:ℂ)*1 = ((s*a:ℝ):ℂ)
    rw [mul_one,hAc,Complex.ofReal_add,Complex.ofReal_one]
  have hFollow (x : ℝ) (hx : a < x) : X 0 x = ∫ y in (0:ℝ)..x, V y := by
    apply follower_follows V K u 0 hx.le (hIV _ _) (hIV _ _) (hIF _ _ _) (hIF _ _ _)
    · intro y hy
      exact if_pos hy.1
    · exact hCatch
  have hPos : ∫ x in (0:ℝ)..T, V x = M := by
    have hh : ∫ x in a..T, V x = (T-a) • (-(s:ℂ)) :=
      integral_on_const haT.le _ (fun x hx => if_neg (not_le.mpr hx.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIV 0 a) (hIV a T),
      hOne,hh,Algebra.smul_def]
    unfold M
    change ((s*a:ℝ):ℂ)+((T-a:ℝ):ℂ)*(-(s:ℂ)) = ((-1-T:ℝ):ℂ)
    exact_mod_cast (show s*a+(T-a)*(-s) = -1-T by nlinarith only [hT])
  have hWestM : X 1 T = M := by
    have hh : ∫ x in (0:ℝ)..T, F 1 x = (T-0) • u 1 := by
      apply integrates_follower_if_free V K u 1 (ha.trans haT).le
      intro x hx
      dsimp [K]
      split <;> decide
    change u 1 + (∫ x in (0:ℝ)..T, F 1 x) = M
    rw [hh,hWest,sub_zero,Algebra.smul_def]
    change (-1:ℂ)+(T:ℂ)*(-1) = ((-1-T:ℝ):ℂ)
    push_cast
    ring
  refine complexToOriginal (ha.trans haT) hs₀.le V K u M (fun i => unitRot_outward i) hU hV hVS hF ?_ ?_
  · intro x hx i hi
    by_cases hax : a < x
    · have hi₀ : i = 0 := by simpa [K,hax,eq_comm] using hi
      subst i
      exact hFollow x hax
    · simp [K,hax] at hi
  · intro i
    fin_cases i
    · exact (hFollow T haT).trans hPos
    · exact hWestM

theorem solved :
    ∀ n : ℕ, 2 ≤ n → IsGLB { speed : ℝ | canReunite n speed } ((n : ℝ) - 1) := by
  intro n hn
  have hUpper (s : ℝ) (hs : (n:ℝ)-1 < s) : canReunite n s := by
    by_cases h : n = 2
    · subst n
      exact twoOriginal (by norm_num at hs ⊢; exact hs)
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hm : 2 ≤ m := by omega
      have hs' : (m:ℝ) < s := by exact_mod_cast (by push_cast at hs; linarith : (m:ℝ) < s)
      exact largeOriginal m hm hs'
  refine ⟨?_,?_⟩
  · intro s hs
    exact (Guardian2200Lower.sharpLower hn hs).le
  · intro L hL
    by_contra! hlt
    obtain ⟨x,hx,hy⟩ := exists_between hlt
    have hx' := hL (hUpper x hx)
    linarith




end Guardian2310Root
end Guardian2310RootSection

theorem OMA.solution : type_of% @OMA.S_mo_402126.main :=
  Guardian2310Root.solved
