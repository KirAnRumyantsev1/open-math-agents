import OMAStatements.S_arxiv_1812_02032

/- Bandini and Valentino, arXiv:1812.02032, Theorem 5.5.
For different indices the upper index is too small, or else there is
a carry across the p^r boundary. Kummer thus replaces the digit-by-digit
Lucas argument. -/

open OMA.S_arxiv_1812_02032

private theorem digit_vanish {p r U V : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (h : U % (p^r) < V % (p^r)) : (U.choose V : ZMod p) = 0 := by
  by_cases hv : V ≤ U
  · apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply dvd_of_one_le_padicValNat
    rw [padicValNat_choose hv (show Nat.log p U < Nat.log p U + r + 1 by omega)]
    apply Finset.card_pos.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr, by omega⟩, ?_⟩⟩
    by_contra! hsmall
    have e : U % (p^r) = V % (p^r) + (U-V) % (p^r) := by
      calc
        _ = (V+(U-V)) % (p^r) := by rw [Nat.add_sub_of_le hv]
        _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hsmall]
    rw [e] at h
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) h
  · simp [Nat.choose_eq_zero_of_lt (by omega : U < V)]

private theorem block_choose {p r j a b : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (hj : j < p ^ r) (ha : a ≤ j) (hb : b ≤ j) :
    ((j+a*(p^r-1)).choose (j+b*(p^r-1)) : ZMod p) = if a=b then 1 else 0 := by
  have two : 2 ≤ p ^ r := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) _)
  have rem : ∀ i ≤ j, (j+i*(p^r-1)) % (p^r) = j-i := by
    intro i hi
    have H : j+i*(p^r-1) = j-i + i*(p^r) := by
      rw [Nat.mul_sub, mul_one]
      have h' : i ≤ i*(p^r) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [H, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  split
  · subst b; simp
  · rcases lt_or_gt_of_ne ‹a ≠ b› with h|h
    · have hlt : j+a*(p^r-1) < j+b*(p^r-1) := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _
      simp [Nat.choose_eq_zero_of_lt hlt]
    · apply digit_vanish hr
      rw [rem a ha,rem b hb]; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  let : Fact p.Prime := ⟨hp⟩
  have hq : 2 ≤ p ^ r := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have hj' : j < p ^ r := by omega
  ext a b
  simp only [M, Matrix.of_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl, block_choose hr hj' (by omega) (by omega)]
    by_cases h : a.val+a.val+1=n
    · simp [h, show n-(a.val+1)=a.val by omega]
    · simp [h, show n-(a.val+1)≠a.val by omega]
  · rw [if_neg hab, block_choose hr hj' (by omega) (by omega),
        block_choose hr hj' (by omega) (by omega)]
    have ne : n - (a.val+1) ≠ n - (b.val+1) := by omega
    rw [if_neg ne]
    by_cases h : a.val+b.val+1=n
    · simp [h, show n-(a.val+1)=b.val by omega, pow_succ]
    · simp [h, show n-(a.val+1)≠b.val by omega]
