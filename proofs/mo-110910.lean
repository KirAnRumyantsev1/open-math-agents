import OMAStatements.S_mo_110910
open scoped Padic Matrix
namespace FiniteTorsion110910
abbrev V := Fin 2 → ZMod 4
abbrev G := Multiplicative (ZMod 2)
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev R := MonoidAlgebra ℤ_[2] G
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 4)
def S : Mat := !![1, 2; 0, 1]
theorem ss : S * S = 1 := by
  decide +kernel
def rep : G →* Mat where
  toFun g := if g = 1 then 1 else S
  map_one' := by simp
  map_mul' := by
    decide +kernel

noncomputable def coeff : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2
noncomputable abbrev scalarMatrix : ℤ_[2] →+* Mat := (algebraMap (ZMod 4) Mat).comp coeff
noncomputable def rho : R →+* Mat :=
  MonoidAlgebra.liftNCRingHom scalarMatrix rep (by
    intro x y
    exact Algebra.commutes (coeff x) (rep y))

noncomputable instance : Module R V :=
  Module.compHom V (Matrix.toLinAlgEquiv'.toRingHom.comp rho)

theorem groupSquare (u : G) (hu : u ≠ 1) (x : V) :
    MonoidAlgebra.of ℤ_[2] G u • x = S.mulVec x := by
  change (rho (MonoidAlgebra.single u 1)).mulVec x = S.mulVec x
  unfold rho
  erw [MonoidAlgebra.liftNCRingHom_single]
  rw [map_one, one_mul]
  change (if u = 1 then (1 : Mat) else S).mulVec x = _
  simp [hu]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem noSplitMatrix :
    ∀ a b c d : ZMod 4,
      a * a + b * c = a → a * b + b * d = b →
      c * a + d * c = c → c * b + d * d = d →
      2 * c = 0 → 2 * a = 2 * d →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  decide +kernel


def e0 : V := ![1, 0]
def e1 : V := ![0, 1]

theorem v_decomp (x : V) : x = (x 0).val • e0 + (x 1).val • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1, nsmul_eq_mul]

theorem el_apply (f : V →+ V) (x : V) (i : Fin 2) :
    f x i = x 0 * f e0 i + x 1 * f e1 i := by
  have h := congrArg (fun v => f v i) (v_decomp x)
  simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply] at h
  simpa [nsmul_eq_mul] using h

theorem sx0 (x : V) : S.mulVec x 0 = x 0 + 2 * x 1 := by
  simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sx1 (x : V) : S.mulVec x 1 = x 1 := by
  simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem commuteZ4 (f : V →+ V)
    (hf : ∀ x, f (f x) = f x) (hc : ∀ x, f (S.mulVec x) = S.mulVec (f x)) :
    (∀ x, f x = 0) ∨ (∀ x, f x = x) := by
  let a := f e0 0
  let b := f e1 0
  let c := f e0 1
  let d := f e1 1
  have h00 : a*a+b*c=a := by
    have z := congrFun (hf e0) 0
    rw [el_apply] at z
    simpa [a, b, c, mul_comm] using z
  have h01 : a*b+b*d=b := by
    have z := congrFun (hf e1) 0
    rw [el_apply] at z
    simpa [a, b, d, mul_comm] using z
  have h10 : c*a+d*c=c := by
    have z := congrFun (hf e0) 1
    rw [el_apply] at z
    simpa [a, c, d, mul_comm] using z
  have h11 : c*b+d*d=d := by
    have z := congrFun (hf e1) 1
    rw [el_apply] at z
    simpa [b, c, d, mul_comm] using z
  have q0 : 2*c=0 := by
    have z := congrFun (hc e0) 0
    change f (S.mulVec e0) 0 = S.mulVec (f e0) 0 at z
    rw [el_apply, sx0, sx1, sx0] at z
    simp [e0] at z
    exact z
  have q1 : 2*a=2*d := by
    have z := congrFun (hc e1) 0
    change f (S.mulVec e1) 0 = S.mulVec (f e1) 0 at z
    rw [el_apply, sx0, sx1, sx0] at z
    simp [e1] at z
    change 2*a+b = b+2*d at z
    linear_combination z
  rcases noSplitMatrix a b c d h00 h01 h10 h11 q0 q1 with h | h
  · left
    intro x
    ext i
    rw [el_apply]
    rcases h with ⟨ha,hb,hc,hd⟩
    fin_cases i <;> simp_all [a,b,c,d]
  · right
    intro x
    ext i
    rw [el_apply]
    rcases h with ⟨ha,hb,hc,hd⟩
    fin_cases i <;> simp_all [a,b,c,d]

theorem noComplement (U W : Submodule R V) (hU : U ≠ ⊥) (hW : W ≠ ⊥)
    (h : IsCompl U W) : False := by
  let e : V →ₗ[R] V := U.subtype.comp (U.projectionOnto W h)
  have heU (x : U) : e x = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h x)
  have heW (x : W) : e x = 0 :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_right h x)
  have hE (x : V) : e (e x) = e x := heU (U.projectionOnto W h x)
  let u : G := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by decide
  have hS (x : V) : e (S.mulVec x) = S.mulVec (e x) := by
    simpa only [groupSquare u hu] using e.map_smul (MonoidAlgebra.of ℤ_[2] G u) x
  rcases commuteZ4 e.toAddMonoidHom hE hS with hz | hI
  · apply hU
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (heU ⟨x, hx⟩).symm.trans (hz x)
  · apply hW
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (hI x).symm.trans (heW ⟨x, hx⟩)


noncomputable def P : Submodule R V := LinearMap.range (2 • (LinearMap.id : V →ₗ[R] V))
noncomputable abbrev Q := V ⧸ P

def F (x : V) : V := ![x 0, 0]

theorem Fadd (x y : V) : F (x+y) = F x + F y := by
  ext i
  fin_cases i <;> simp [F]

theorem F2 (x : V) : F (2 • x) = 2 • F x := by
  ext i
  fin_cases i <;> simp [F]

theorem singleAct (g : G) (r : ℤ_[2]) (x : V) :
    (MonoidAlgebra.single g r : R) • x = coeff r • (rep g).mulVec x := by
  change (rho (MonoidAlgebra.single g r)).mulVec x = _
  unfold rho
  erw [MonoidAlgebra.liftNCRingHom_single]
  change ((algebraMap (ZMod 4) Mat) (coeff r) * rep g).mulVec x = _
  
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;> ring

theorem FScomm (g : G) (r : ℤ_[2]) (x : V) :
    P.mkQ (F ((MonoidAlgebra.single g r : R) • x)) =
      (MonoidAlgebra.single g r : R) • P.mkQ (F x) := by
  rw [← map_smul]
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [singleAct, singleAct]
  by_cases hg : g = 1
  · simp [rep, hg, F]
  · rw [show rep g = S by exact if_neg hg]
    change F (coeff r • S.mulVec x) - coeff r • S.mulVec (F x) ∈ P
    refine ⟨![coeff r * x 1, 0], ?_⟩
    change (2 : ℕ) • (![coeff r * x 1, 0] : V) =
      F (coeff r • S.mulVec x) - coeff r • S.mulVec (F x)
    ext i
    fin_cases i <;> simp [F, S, Matrix.vecHead, Matrix.vecTail, nsmul_eq_mul, smul_eq_mul] <;> ring

theorem FRcomm (r : R) (x : V) : P.mkQ (F (r • x)) = r • P.mkQ (F x) := by
  induction r using MonoidAlgebra.induction with
  
  | zero =>
    have fzero : F (0 : V) = 0 := by ext i; fin_cases i <;> simp [F]
    rw [zero_smul, fzero, map_zero, zero_smul]
  | single_add g r a hnr hna ih =>
    rw [add_smul, Fadd, map_add, FScomm, ih, add_smul]

noncomputable def Epre : V →ₗ[R] Q where
  toFun x := P.mkQ (F x)
  map_add' x y := by rw [Fadd, map_add]
  map_smul' r x := FRcomm r x

theorem EpreP : P ≤ LinearMap.ker Epre := by
  rintro _ ⟨y, rfl⟩
  change P.mkQ (F ((2 : ℕ) • y)) = 0
  rw [F2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨F y, rfl⟩

noncomputable def E : Q →ₗ[R] Q := P.liftQ Epre EpreP

theorem E_apply (x : V) : E (P.mkQ x) = P.mkQ (F x) := rfl

theorem E_isIdem : IsIdempotentElem E := by
  change E * E = E
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := P.mkQ_surjective q
  change E (E (P.mkQ x)) = E (P.mkQ x)
  rw [E_apply, E_apply]
  congr 1

theorem e0_nonzero : P.mkQ e0 ≠ 0 := by
  intro h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩ := h
  have he : ∀ x : ZMod 4, (2 : ℕ) • x ≠ 1 := by decide +kernel
  apply he (v 0)
  exact congrFun hv 0

theorem e1_nonzero : P.mkQ e1 ≠ 0 := by
  intro h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩ := h
  have he : ∀ x : ZMod 4, (2 : ℕ) • x ≠ 1 := by decide +kernel
  apply he (v 1)
  exact congrFun hv 1

theorem qComplement : ∃ U W : Submodule R Q, U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W := by
  have h0 : F e0 = e0 := by ext i; fin_cases i <;> decide
  have h1 : F e1 = 0 := by ext i; fin_cases i <;> decide
  refine ⟨LinearMap.range E, LinearMap.ker E, ?_, ?_, LinearMap.IsIdempotentElem.isCompl E_isIdem⟩
  · intro h
    apply e0_nonzero
    have mem : P.mkQ e0 ∈ LinearMap.range E := ⟨P.mkQ e0, by rw [E_apply, h0]⟩
    simpa [h] using mem
  · intro h
    apply e1_nonzero
    have mem : P.mkQ e1 ∈ LinearMap.ker E := LinearMap.mem_ker.mpr (by rw [E_apply, h1, map_zero])
    simpa [h] using mem

theorem exactDisproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  have hd : OMA.S_mo_110910.Decomposable R V := (h 2 G V).1.mpr
    ⟨1, by decide, qComplement⟩
  obtain ⟨U, W, hU, hW, hUW⟩ := hd
  exact noComplement U W hU hW hUW

end FiniteTorsion110910

/-- A finite torsion module admits no nontrivial split, but its mod 2 reduction does. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) :=
  FiniteTorsion110910.exactDisproof
