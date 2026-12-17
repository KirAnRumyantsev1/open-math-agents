import OMAStatements.S_mo_250892

open Matrix Polynomial
open OMA.S_mo_250892

namespace TraceCounterexample250892

private theorem a_diag : A = diagonal (![4, 3, 2, 1] : Fin 4 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, diagonal]

private theorem d_diag : D = diagonal (![8, 6, 4, 2] : Fin 4 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, diagonal]

private theorem q_diag : Q = diagonal (![1, 1, -1, -1] : Fin 4 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q, diagonal]

theorem a_pos : A.PosDef := by
  rw [a_diag, posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem d_pos : D.PosDef := by
  rw [d_diag, posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem roots_diagonal4 (a b c d : ℝ) :
    (diagonal (![a,b,c,d] : Fin 4 → ℝ)).charpoly.roots = (↑[a,b,c,d] : Multiset ℝ) := by
  rw [charpoly_diagonal, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem a_eigenvalues : List.ofFn a_pos.isHermitian.eigenvalues₀ = [4,3,2,1] := by
  rw [← a_pos.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, a_diag, roots_diagonal4]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  norm_num

theorem d_eigenvalues : List.ofFn d_pos.isHermitian.eigenvalues₀ = [8,6,4,2] := by
  rw [← d_pos.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, d_diag, roots_diagonal4]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  norm_num

theorem strictSpectralGap :
    a_pos.isHermitian.eigenvalues₀ 0 + a_pos.isHermitian.eigenvalues₀ 0 +
      a_pos.isHermitian.eigenvalues₀ 3 + a_pos.isHermitian.eigenvalues₀ 3 <
    d_pos.isHermitian.eigenvalues₀ 0 + d_pos.isHermitian.eigenvalues₀ 1 := by
  have ha : a_pos.isHermitian.eigenvalues₀ = (![4,3,2,1] : Fin 4 → ℝ) := by
    apply List.ofFn_inj.mp
    rw [a_eigenvalues]
    rfl
  have hd : d_pos.isHermitian.eigenvalues₀ = (![8,6,4,2] : Fin 4 → ℝ) := by
    apply List.ofFn_inj.mp
    rw [d_eigenvalues]
    rfl
  rw [ha, hd]
  change (4+4+1+1:ℝ) < 8+6
  norm_num

private theorem exactMatrixWitness : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · rw [q_diag, diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal]
  · rw [q_diag, a_diag, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal]
  · rw [q_diag, trace_diagonal, Fin.sum_univ_four]
    change (1+1+(-1)+(-1):ℝ)=0
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, D]

end TraceCounterexample250892

theorem OMA.solution : type_of% @OMA.S_mo_250892.main :=
  TraceCounterexample250892.exactMatrixWitness

