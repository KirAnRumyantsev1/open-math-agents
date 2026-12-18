import OMAStatements.S_mo_368095

-- Roots-of-unity filter: Fedor Petrov, MathOverflow 368095 (2020).
-- The weighted-square identity gives the additional asymptotic.

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

private theorem double_factor {I : Type*} [Fintype I] (x y : I → ℝ) :
    (∑ i, ∑ j, x i * y j) = (∑ i, x i) * ∑ j, y j := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem real_weighted_deficit {I : Type*} [Fintype I] (p x : I → ℝ) :
    (∑ i, ∑ j, p i * p j * (x i - x j) ^ 2) =
      2 * ((∑ i, p i) * (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2) := by
  have hp (i j : I) : p i * p j * (x i - x j) ^ 2 =
    (p i * x i ^ 2) * p j + p i * (p j * x j ^ 2) -
      2 * ((p i * x i) * (p j * x j)) := by ring
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hc :
      (∑ i, ∑ j, 2 * ((p i * x i) * (p j * x j))) =
        2 * (∑ i, p i * x i) ^ 2 := by
    calc
      _ = 2 * (∑ i, ∑ j, (p i * x i) * (p j * x j)) := by simp_rw [Finset.mul_sum]
      _ = _ := by rw [double_factor]; ring
  rw [double_factor, double_factor, hc]
  ring

private theorem complex_weighted_deficit {I : Type*} [Fintype I]
    (p : I → ℝ) (z : I → ℂ) (hp : ∑ i, p i = 1)
    (hz : ∀ i, Complex.normSq (z i) = 1) :
    (∑ i, ∑ j, p i * p j * Complex.normSq (z i - z j)) =
      2 * (1 - Complex.normSq (∑ i, (p i : ℂ) * z i)) := by
  have hb (i j : I) :
      p i * p j * Complex.normSq (z i - z j) =
      p i * p j * ((z i).re - (z j).re) ^ 2 +
        p i * p j * ((z i).im - (z j).im) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hz' (i : I) : p i * (z i).re ^ 2 + p i * (z i).im ^ 2 = p i := by
    have hi : (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, pow_two] using hz i
    rw [← mul_add, hi, mul_one]
  have hR : (∑ i, p i * (z i).re ^ 2) + ∑ i, p i * (z i).im ^ 2 = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hz']
    exact hp
  have hre :
      (∑ i, (p i : ℂ) * z i).re = ∑ i, p i * (z i).re := by
    rw [Complex.re_sum]
    simp [Complex.mul_re]
  have him :
      (∑ i, (p i : ℂ) * z i).im = ∑ i, p i * (z i).im := by
    rw [Complex.im_sum]
    simp [Complex.mul_im]
  simp_rw [hb, Finset.sum_add_distrib]
  rw [real_weighted_deficit p (fun i => (z i).re),
    real_weighted_deficit p (fun i => (z i).im), hp, Complex.normSq_apply, hre, him]
  linarith only [hR]

theorem weighted_normSq_lt_one_of_distinct_pilot {I : Type*} [Fintype I]
    (p : I → ℝ) (z : I → ℂ) (hp : ∑ i, p i = 1)
    (hpos : ∀ i, 0 < p i) (hz : ∀ i, Complex.normSq (z i) = 1)
    (i j : I) (hij : z i ≠ z j) :
    Complex.normSq (∑ l, (p l : ℂ) * z l) < 1 := by
  have hterm (a b : I) : 0 ≤ p a * p b * Complex.normSq (z a - z b) :=
    mul_nonneg (mul_nonneg (hpos _).le (hpos _).le) (Complex.normSq_nonneg _)
  have h0 : 0 < p i * p j * Complex.normSq (z i - z j) :=
    mul_pos (mul_pos (hpos _) (hpos _)) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hij))
  have h1 : p i * p j * Complex.normSq (z i - z j) ≤
      ∑ b, p i * p b * Complex.normSq (z i - z b) :=
    Finset.single_le_sum (fun b _ => hterm i b) (by simp)
  have h2 : (∑ b, p i * p b * Complex.normSq (z i - z b)) ≤
      ∑ a, ∑ b, p a * p b * Complex.normSq (z a - z b) :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hterm a b)) (by simp)
  have h := h0.trans_le (h1.trans h2)
  rw [complex_weighted_deficit p z hp hz] at h
  linarith only [h]


open Filter Topology

private theorem mode_limits_pilot {J : Type*} [Fintype J] (w : J → ℂ)
    (D : J → Prop) [DecidablePred D] (B : ℕ) (hB : 0 < B)
    (hD : ∀ j, D j → w j ^ B = 1)
    (hN : ∀ j, ¬ D j → ‖w j‖ < 1) :
    Tendsto (fun m : ℕ => ∑ j, w j ^ (B * m)) atTop
      (𝓝 ((Finset.univ.filter D).card : ℂ)) := by
  have hlim (j : J) :
      Tendsto (fun m : ℕ => w j ^ (B * m)) atTop (𝓝 (if D j then 1 else 0)) := by
    by_cases hd : D j
    · simp only [pow_mul, hD j hd, one_pow, if_pos hd]
      exact tendsto_const_nhds
    · simp only [pow_mul, if_neg hd]
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (hN j hd) hB.ne'
  have hsum := tendsto_finsetSum (Finset.univ : Finset J) (fun j _ => hlim j)
  have hcard : (∑ j, if D j then (1 : ℂ) else 0) = (Finset.univ.filter D).card := by
    rw [← Finset.sum_filter]
    simp
  rwa [hcard] at hsum

private theorem constant_modes_card_pilot {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (i0 : I)
    (D : (I → A) → Prop) [DecidablePred D]
    (hD : ∀ j, D j ↔ ∀ i, j i = j i0) :
    ((Finset.univ : Finset (I → A)).filter D).card = Fintype.card A := by
  classical
  rw [← Finset.card_univ (α := A)]
  refine Finset.card_bij' (fun j _ => j i0) (fun a _ _ => a) ?_ ?_ ?_ ?_
  · simp
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hD _).mpr (fun _ => rfl)⟩
  · intro j hj
    funext i
    exact ((hD _).mp (Finset.mem_filter.mp hj).2 i).symm
  · simp

private noncomputable def zeta_pilot (B : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / B)

private theorem zeta_pow_eq_exp_pilot (B x : ℕ) :
    zeta_pilot B ^ x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / B) := by
  rw [zeta_pilot, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem weighted_phase_sum_tendsto_pilot {K B : ℕ} (hB : 0 < B) (i0 : Fin K)
    (p : Fin K → ℝ) (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) :
    Tendsto (fun m : ℕ => ∑ j : Fin K → Fin B,
      (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m))
      atTop (𝓝 (B : ℂ)) := by
  classical
  simp_rw [← zeta_pow_eq_exp_pilot]
  let w (j : Fin K → Fin B) := ∑ i, (p i : ℂ) * zeta_pilot B ^ ((j i : ℕ))
  let D (j : Fin K → Fin B) : Prop := ∀ i, j i = j i0
  have hζ : IsPrimitiveRoot (zeta_pilot B) B := Complex.isPrimitiveRoot_exp B hB.ne'
  have hunit (x : ℕ) : Complex.normSq (zeta_pilot B ^ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, zeta_pilot, Complex.norm_exp]
    have hr : (2 * (Real.pi : ℂ) * Complex.I / (B : ℂ)).re = 0 := by
      simp [Complex.div_natCast_re, Complex.mul_re]
    simp [hr]
  have hcard : ((Finset.univ : Finset (Fin K → Fin B)).filter D).card = B := by
    rw [constant_modes_card_pilot i0 D (fun _ => Iff.rfl), Fintype.card_fin]
  have hd (j : Fin K → Fin B) (hj : D j) : w j ^ B = 1 := by
    change ∀ i, j i = j i0 at hj
    have he : w j = zeta_pilot B ^ (j i0 : ℕ) := by
      have hpc : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast hp
      dsimp [w]
      simp_rw [hj]
      rw [← Finset.sum_mul, hpc, one_mul]
    rw [he, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hn (j : Fin K → Fin B) (hj : ¬ D j) : ‖w j‖ < 1 := by
    have hbad : ∃ i, j i ≠ j i0 := by simpa only [D, not_forall] using hj
    obtain ⟨i, hi⟩ := hbad
    have hneq : zeta_pilot B ^ (j i : ℕ) ≠ zeta_pilot B ^ (j i0 : ℕ) := by
      intro h
      exact hi (Fin.ext (hζ.pow_inj (j i).isLt (j i0).isLt h))
    have hlt := weighted_normSq_lt_one_of_distinct_pilot p
      (fun i => zeta_pilot B ^ (j i : ℕ)) hp hpos (fun i => hunit _) i i0 hneq
    change Complex.normSq (w j) < 1 at hlt
    rw [Complex.normSq_eq_norm_sq] at hlt
    nlinarith [norm_nonneg (w j)]
  have h := mode_limits_pilot w D B hB hd hn
  rwa [hcard] at h



private theorem char_sum_pilot {ζ : ℂ} {B : ℕ} (hζ : IsPrimitiveRoot ζ B) (n : ℕ) :
    (∑ j : Fin B, ζ ^ ((j : ℕ) * n)) = if B ∣ n then (B : ℂ) else 0 := by
  simp_rw [Nat.mul_comm _ n, pow_mul]
  by_cases h : B ∣ n
  · simp [(hζ.pow_eq_one_iff_dvd n).mpr h, h]
  · rw [if_neg h, Fin.sum_univ_eq_sum_range]
    have hnz : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (fun t => h ((hζ.pow_eq_one_iff_dvd n).mp t))
    apply mul_right_cancel₀ hnz
    rw [geom_sum_mul, zero_mul, ← pow_mul, Nat.mul_comm n B, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

private theorem char_product_sums_pilot {K B : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ B)
    (x : Fin K → ℕ) :
    (∑ j : Fin K → Fin B, ∏ i, ζ ^ ((j i : ℕ) * x i)) =
      if ∀ i, B ∣ x i then (B : ℂ) ^ K else 0 := by
  rw [← Fintype.prod_sum (fun i (j : Fin B) => ζ ^ ((j : ℕ) * x i))]
  simp_rw [char_sum_pilot hζ]
  by_cases h : ∀ i, B ∣ x i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private noncomputable def coeff_pilot {K : ℕ} (p : Fin K → ℝ) (x : Fin K → ℕ) : ℂ :=
  (Nat.multinomial Finset.univ x : ℂ) * ∏ i, (p i : ℂ) ^ x i

private theorem mode_sum_multinomial_pilot {K B : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ B) (p : Fin K → ℝ) (M : ℕ) :
    (∑ j : Fin K → Fin B, (∑ i, (p i : ℂ) * ζ ^ (j i : ℕ)) ^ M) =
      ∑ x ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin K)) M).filter (fun x => ∀ i, B ∣ x i),
        (B : ℂ) ^ K * coeff_pilot p x := by
  classical
  let A : Finset (Fin K → ℕ) := Finset.piAntidiag Finset.univ M
  change _ = ∑ x ∈ A.filter _, _
  calc
    _ = ∑ j : Fin K → Fin B, ∑ x ∈ A,
          coeff_pilot p x * ∏ i, ζ ^ ((j i : ℕ) * x i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro x _
      simp only [coeff_pilot, mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_assoc]
    _ = ∑ x ∈ A, coeff_pilot p x *
          (if ∀ i, B ∣ x i then (B : ℂ) ^ K else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, char_product_sums_pilot hζ x]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ i, B ∣ x i <;> simp [h, mul_comm]

private noncomputable def multiS_pilot (K B m : ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ x ∈ Finset.Nat.antidiagonalTuple K m,
    (Nat.multinomial Finset.univ (fun i => B * x i) : ℝ) * ∏ i, p i ^ (B * x i)

theorem exact_mode_sum_formula_pilot {K B : ℕ} (hB : 0 < B) (p : Fin K → ℝ) (m : ℕ) :
    (∑ j : Fin K → Fin B,
      (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m)) =
      (B : ℂ) ^ K * ((multiS_pilot K B m p : ℝ) : ℂ) := by
  classical
  simp_rw [← zeta_pow_eq_exp_pilot]
  have hζ : IsPrimitiveRoot (zeta_pilot B) B := Complex.isPrimitiveRoot_exp B hB.ne'
  rw [mode_sum_multinomial_pilot hζ]
  rw [multiS_pilot, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_bij' (fun y _ i => y i / B) (fun x _ i => B * x i) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hm := Finset.mem_filter.mp hy
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hsum := (Finset.mem_piAntidiag.mp hm.1).1
    have h1 : B * (∑ i : Fin K, y i / B) = B * m := by
      rw [Finset.mul_sum]
      simp_rw [Nat.mul_div_cancel' (hm.2 _)]
      exact hsum
    exact Nat.eq_of_mul_eq_mul_left hB h1
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [← Finset.mul_sum, Finset.Nat.mem_antidiagonalTuple.mp hx]
    · exact fun i => dvd_mul_right B (x i)
  · intro y hy
    funext i
    exact Nat.mul_div_cancel' ((Finset.mem_filter.mp hy).2 i)
  · intro x _
    funext i
    simp [hB.ne']
  · intro y hy
    have he (i : Fin K) : B * (y i / B) = y i :=
      Nat.mul_div_cancel' ((Finset.mem_filter.mp hy).2 i)
    simp [coeff_pilot, he]


open scoped BigOperators
open Filter Topology

private theorem exact_limit_from_modes_pilot {K B : ℕ} (hB : 0 < B) (p : Fin K → ℝ)
    (hp : ∑ i, p i = 1) (hp_pos : ∀ i, 0 < p i) :
    Tendsto (fun m : ℕ => (B : ℝ) ^ (K - 1) * multiS_pilot K B m p) atTop (𝓝 1) := by
  have hK : 0 < K := by
    by_contra h
    have he : K = 0 := by omega
    subst K
    simp at hp
  let i0 : Fin K := ⟨0, hK⟩
  have h := weighted_phase_sum_tendsto_pilot hB i0 p hp hp_pos
  simp_rw [exact_mode_sum_formula_pilot hB] at h
  have hr : Tendsto (fun m : ℕ => (B : ℝ) ^ K * multiS_pilot K B m p) atTop
      (𝓝 (B : ℝ)) := by
    have hh (m : ℕ) :
      ((B : ℂ) ^ K * Complex.ofReal (multiS_pilot K B m p)).re =
        (B : ℝ) ^ K * multiS_pilot K B m p := by
      rw [← Complex.ofReal_natCast B, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hc := Complex.continuous_re.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, hh, Complex.natCast_re] using hc
  have hs0 : Tendsto (fun _ : ℕ => (B : ℝ)⁻¹) atTop (𝓝 ((B : ℝ)⁻¹)) :=
    tendsto_const_nhds
  have hs := hs0.mul hr
  have hn : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hdeg : K - 1 + 1 = K := by omega
  have heq : (B : ℝ)⁻¹ * (B : ℝ)^K = (B : ℝ)^(K-1) := by
    calc
      _ = (B : ℝ)⁻¹ * (B : ℝ)^((K-1)+1) := by rw [hdeg]
      _ = (B : ℝ)^(K-1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  simpa only [← mul_assoc, heq, inv_mul_cancel₀ hn] using hs

theorem multiplayer_whole_pilot :
    ∀ (K B : ℕ) (p : Fin K → ℝ), 0 < B → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ m : ℕ, ((multiS_pilot K B m p : ℝ) : ℂ) =
        ((B : ℂ) ^ K)⁻¹ * ∑ j : Fin K → Fin B,
          (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m)) ∧
      ((∀ i, 0 < p i) →
        Tendsto (fun m : ℕ => (B : ℝ) ^ (K - 1) * multiS_pilot K B m p) atTop (𝓝 1)) := by
  intro K B p hB _ hp
  refine ⟨?_, exact_limit_from_modes_pilot hB p hp⟩
  intro m
  rw [exact_mode_sum_formula_pilot hB, ← mul_assoc, inv_mul_cancel₀
    (pow_ne_zero K (by exact_mod_cast hB.ne') : (B : ℂ)^K ≠ 0), one_mul]



theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  exact multiplayer_whole_pilot
