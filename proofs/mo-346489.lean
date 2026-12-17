import OMAStatements.S_mo_346489

/- An explicit certificate: if the two Laplacians are XY and YX, their characteristic
   polynomials agree. On the other hand, only the second graph has a leaf. -/
namespace SixCert

abbrev V := Fin 6

def left : V → V → Bool := fun i j =>
  ![![false,false,true,true,true,true],
    ![false,false,false,false,true,true],
    ![true,false,false,true,false,false],
    ![true,false,true,false,false,false],
    ![true,true,false,false,false,false],
    ![true,true,false,false,false,false]] i j

def right : V → V → Bool := fun i j =>
  ![![false,false,true,false,true,true],
    ![false,false,true,false,true,true],
    ![true,true,false,true,false,false],
    ![false,false,true,false,false,false],
    ![true,true,false,false,false,false],
    ![true,true,false,false,false,false]] i j

def G : SimpleGraph V where
  Adj i j := left i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def H : SimpleGraph V where
  Adj i j := right i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (left i j = true))
instance : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (right i j = true))

theorem different : IsEmpty (G ≃g H) := by
  refine ⟨fun f => ?_⟩
  have two : ∀ i j : V, ∃ k : V, G.Adj i k ∧ k ≠ j := by decide
  have one : ∀ k : V, H.Adj 3 k → k = 2 := by decide
  obtain ⟨k,hk,hne⟩ := two (f.symm 3) (f.symm 2)
  have he := f.map_rel_iff.mpr hk
  rw [f.apply_symm_apply] at he
  exact hne (f.injective ((one _ he).trans (f.apply_symm_apply 2).symm))

def X : Matrix V V ℚ :=
  !![2,2,-2,0,-2,-2; 0,0,-2,0,0,0; 0,-2,0,0,0,0; -2,0,0,0,0,0;
    -1,-1,1,-1,1,-1; -1,-1,1,-1,-1,1]

def Y : Matrix V V ℚ :=
  !![1/2,0,1/2,-1,0,0; 1/2,0,-1,1/2,0,0; 0,-1,0,0,1/2,1/2;
    0,0,1/2,1/2,-1/2,-1/2; -1/2,1/2,0,0,1/2,-1/2; -1/2,1/2,0,0,-1/2,1/2]

set_option maxHeartbeats 1500000 in
theorem certL : G.lapMatrix ℚ = X * Y := by
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.adjMatrix_apply,
    Matrix.mul_apply, V, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem certR : H.lapMatrix ℚ = Y * X := by
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.adjMatrix_apply,
    Matrix.mul_apply, V, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> decide +kernel

end SixCert

open SixCert in
theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  refine ⟨G, H, inferInstance, inferInstance, ?_, different⟩
  rw [certL, certR, Matrix.charpoly_mul_comm]
