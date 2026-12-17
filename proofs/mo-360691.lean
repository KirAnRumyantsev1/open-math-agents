import OMAStatements.S_mo_360691
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-! The scissors relation is the universal relation for additive invariants.
The compactly supported localization sequence explains it cohomologically:
rank-nullity identifies dimensions as sums of consecutive boundary ranks,
whose alternating contributions cancel. See the discussion by Donu Arapura
and Balazs on https://mathoverflow.net/questions/360691. -/

namespace OMA.S_mo_360691
universe u v
universe w

private theorem cut {X : Type u} [TopologicalSpace X]
    (A : LocallyClosed X) (C : Set X) (hC : IsClosed C) :
    scissorClass A =
      scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩ +
      scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ := by
  have hr : FreeAbelianGroup.of A -
      FreeAbelianGroup.of (⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) -
      FreeAbelianGroup.of (⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ : LocallyClosed X)
      ∈ scissorRel X := AddSubgroup.subset_closure ⟨A,C,hC,rfl⟩
  have hm := (QuotientAddGroup.eq_zero_iff (N := scissorRel X) _).mpr hr
  change QuotientAddGroup.mk' (scissorRel X) (_ - _ - _) = 0 at hm
  simp only [map_sub] at hm
  change scissorClass A -
      scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩ -
      scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ = 0 at hm
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hm)

theorem scissors_universal {X : Type u} [TopologicalSpace X] {M : Type v}
    [AddCommGroup M] (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔ ∃! φ : GrothendieckScissorGroup X →+ M,
      ∀ A : LocallyClosed X, φ (scissorClass A) = μ A := by
  constructor
  · intro hμ
    let f : FreeAbelianGroup (LocallyClosed X) →+ M := FreeAbelianGroup.lift μ
    have hf : scissorRel X ≤ f.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨A,C,hC,rfl⟩
      change f (_ - _ - _) = 0
      simp only [map_sub,f,FreeAbelianGroup.lift_apply_of]
      rw [hμ A C hC]
      abel
    let φ := QuotientAddGroup.lift (scissorRel X) f hf
    have hφ (A : LocallyClosed X) : φ (scissorClass A)=μ A := by
      exact FreeAbelianGroup.lift_apply_of μ A
    refine ⟨φ,hφ,?_⟩
    intro ψ hψ
    apply DFunLike.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (scissorRel X) x
    have hcomp : ψ.comp (QuotientAddGroup.mk' (scissorRel X)) =
        φ.comp (QuotientAddGroup.mk' (scissorRel X)) :=
      FreeAbelianGroup.lift_ext _ _ (fun A => (hψ A).trans (hφ A).symm)
    exact DFunLike.congr_fun hcomp y
  · rintro ⟨φ,hφ,_⟩ A C hC
    have he := congrArg φ (cut A C hC)
    simpa only [map_add,hφ] using he

theorem rank_add_of_exact {K : Type u} [Field K] {A B C : Type w}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : Function.Exact f g) :
    Module.finrank K B = Module.finrank K f.range + Module.finrank K g.range := by
  rw [← (LinearMap.exact_iff.mp h)]
  rw [Nat.add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker g).symm

theorem scissor_empty (X : Type u) [TopologicalSpace X] :
    scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) = 0 := by
  let E : LocallyClosed X := ⟨∅,isClosed_empty.isLocallyClosed⟩
  have h := cut E ∅ isClosed_empty
  have he₁ : (⟨E.1 \ (∅ : Set X),E.2.inter isClosed_empty.isOpen_compl.isLocallyClosed⟩ :
      LocallyClosed X) = E := Subtype.ext (by simp)
  have he₂ : (⟨E.1 ∩ (∅ : Set X),E.2.inter isClosed_empty.isLocallyClosed⟩ :
      LocallyClosed X) = E := Subtype.ext (by simp [E])
  rw [he₁,he₂] at h
  exact (add_right_inj (G := GrothendieckScissorGroup X) (a := scissorClass E)).mp
    (show scissorClass E + scissorClass E = 0 + scissorClass E by simpa using h.symm)

theorem scissor_union {X : Type u} [TopologicalSpace X]
    (C₁ C₂ : Set X) (h₁ : IsClosed C₁) (h₂ : IsClosed C₂) :
    scissorClass ⟨C₁ ∪ C₂, (h₁.union h₂).isLocallyClosed⟩ +
          scissorClass ⟨C₁ ∩ C₂, (h₁.inter h₂).isLocallyClosed⟩ =
        scissorClass ⟨C₁, h₁.isLocallyClosed⟩ +
        scissorClass ⟨C₂, h₂.isLocallyClosed⟩ := by
  let A : LocallyClosed X := ⟨C₁ ∪ C₂,(h₁.union h₂).isLocallyClosed⟩
  let B : LocallyClosed X := ⟨C₁,h₁.isLocallyClosed⟩
  have hA := cut A C₂ h₂
  have hB := cut B C₂ h₂
  have hd : (⟨A.1 \ C₂,A.2.inter h₂.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
      ⟨B.1 \ C₂,B.2.inter h₂.isOpen_compl.isLocallyClosed⟩ := by
    apply Subtype.ext
    change (C₁ ∪ C₂) \ C₂ = C₁ \ C₂
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have hi : (⟨A.1 ∩ C₂,A.2.inter h₂.isLocallyClosed⟩ : LocallyClosed X) =
      ⟨C₂,h₂.isLocallyClosed⟩ := Subtype.ext (by simp [A])
  rw [hd,hi] at hA
  change scissorClass A + scissorClass ⟨B.1 ∩ C₂,B.2.inter h₂.isLocallyClosed⟩ =
    scissorClass B + scissorClass ⟨C₂,h₂.isLocallyClosed⟩
  rw [hA,hB]
  abel

private theorem telescope {M : Type w} [AddCommGroup M] {n : ℕ} (f : Fin (n+1) → M) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  have hs := Fin.sum_univ_succ f
  have hc := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  have hleft : (∑ i : Fin n, f i.succ) = (∑ i : Fin (n+1),f i)-f 0 := by
    rw [hs]
    abel
  have hright : (∑ i : Fin n, f i.castSucc) = (∑ i : Fin (n+1),f i)-f (Fin.last n) := by
    rw [hc]
    abel
  rw [hleft,hright]
  abel

theorem scissor_stratify {X : Type u} [TopologicalSpace X]
    (n : ℕ) (Z : Fin (n+1) → Set X) (hZ : ∀ i, IsClosed (Z i))
    (h0 : Z ⟨0,Nat.zero_lt_succ n⟩ = ∅)
    (hinc : ∀ i : Fin n, Z i.castSucc ⊆ Z i.succ) :
    scissorClass ⟨Z ⟨n,Nat.lt_succ_self n⟩,(hZ _).isLocallyClosed⟩ =
      ∑ i : Fin n, scissorClass ⟨Z i.succ \ Z i.castSucc,
        (hZ i.succ).isLocallyClosed.inter (hZ i.castSucc).isOpen_compl.isLocallyClosed⟩ := by
  let f (i : Fin (n+1)) := scissorClass ⟨Z i,(hZ _).isLocallyClosed⟩
  have hz : f 0 = 0 := by
    have he : (⟨Z 0,(hZ _).isLocallyClosed⟩ : LocallyClosed X) =
        ⟨∅,isClosed_empty.isLocallyClosed⟩ := Subtype.ext h0
    change scissorClass _ = 0
    rw [he,scissor_empty]
  change f (Fin.last n) = _
  have ht := telescope f
  rw [hz,sub_zero] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  have hc := cut (⟨Z i.succ,(hZ i.succ).isLocallyClosed⟩ : LocallyClosed X)
    (Z i.castSucc) (hZ i.castSucc)
  have hi : (⟨Z i.succ ∩ Z i.castSucc,
        (hZ i.succ).isLocallyClosed.inter (hZ i.castSucc).isLocallyClosed⟩ : LocallyClosed X) =
      ⟨Z i.castSucc,(hZ i.castSucc).isLocallyClosed⟩ :=
    Subtype.ext (Set.inter_eq_right.mpr (hinc i))
  rw [hi] at hc
  change f i.succ = _ + f i.castSucc at hc
  rw [hc]
  abel

theorem finite_scissor_count (X : Type u) [TopologicalSpace X] [Finite X] :
    ∃! φ : GrothendieckScissorGroup X →+ ℤ, ∀ A : LocallyClosed X,
      φ (scissorClass A) = (Nat.card A.1 : ℤ) := by
  apply (scissors_universal (μ := fun A : LocallyClosed X => (Nat.card A.1 : ℤ))).mp
  intro A C hC
  change (A.1.ncard : ℤ) = ((A.1 \ C).ncard : ℤ) + ((A.1 ∩ C).ncard : ℤ)
  have hp := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left : A.1 ∩ C ⊆ A.1)
  have hs : A.1 \ (A.1 ∩ C) = A.1 \ C := by ext x; simp
  rw [hs] at hp
  exact_mod_cast hp.symm

theorem finite_scissor_product {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite X] [Finite Y] (A : LocallyClosed X) (B : LocallyClosed Y) :
    IsLocallyClosed (A.1 ×ˢ B.1) ∧
      (Nat.card ↑(A.1 ×ˢ B.1) : ℤ) = (Nat.card A.1 : ℤ) * (Nat.card B.1 : ℤ) := by
  constructor
  · rcases A.2 with ⟨oA,cA,hoA,hcA,heA⟩
    rcases B.2 with ⟨oB,cB,hoB,hcB,heB⟩
    refine ⟨oA ×ˢ oB,cA ×ˢ cB,hoA.prod hoB,hcA.prod hcB,?_⟩
    rw [heA,heB]
    ext p
    simp only [Set.mem_prod,Set.mem_inter_iff]
    tauto
  · exact_mod_cast Set.ncard_prod (s := A.1) (t := B.1)


private theorem boundary_cancellation (n : ℕ) (d : ℕ → ℤ)
    (h0 : d 0 = 0) (hn : d n = 0) :
    (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * d i) +
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * d ((i : ℕ) + 1)) = 0 := by
  let f (i : Fin (n + 1)) : ℤ := (-1 : ℤ) ^ (i : ℕ) * d i
  have h₁ := Fin.sum_univ_castSucc f
  have h₂ := Fin.sum_univ_succ f
  change ∑ i : Fin (n + 1), f i = (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * d i) +
    (-1 : ℤ) ^ n * d n at h₁
  change ∑ i : Fin (n + 1), f i = (-1 : ℤ) ^ (0 : ℕ) * d 0 +
    (∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + 1) * d ((i : ℕ) + 1)) at h₂
  have hneg :
      (∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + 1) * d ((i : ℕ) + 1)) =
        -(∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * d ((i : ℕ) + 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_succ]
  rw [hn,mul_zero,add_zero] at h₁
  rw [h0,mul_zero,zero_add,hneg] at h₂
  rw [← h₁,h₂,neg_add_cancel]

theorem euler_localization (K : Type u) [Field K] (n : ℕ)
    (U X Z : Fin n → Type u)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, FiniteDimensional K (X i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)] [∀ i, FiniteDimensional K (Z i)]
    (α : ∀ i, U i →ₗ[K] X i)
    (β : ∀ i, X i →ₗ[K] Z i)
    (δ : ∀ (i : Fin n) (h : i.1 + 1 < n), Z i →ₗ[K] U ⟨i.1 + 1, h⟩)
    (hfirst : ∀ h0 : 0 < n, Function.Injective (α ⟨0, h0⟩))
    (hlast : ∀ hn : 0 < n, Function.Surjective (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (hαβ : ∀ i : Fin n, Function.Exact (α i) (β i))
    (hβδ : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (β i) (δ i h))
    (hδα : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (δ i h) (α ⟨i.1 + 1, h⟩)) :
    eulerChar K X = eulerChar K U + eulerChar K Z := by
  let d (j : ℕ) : ℤ :=
    if hj : j < n then
      if h : j = 0 then 0 else
        Module.finrank K (δ ⟨j-1,by omega⟩ (by change j-1+1<n; omega)).range
    else 0
  have hd0 : d 0 = 0 := by simp [d]
  have hdn : d n = 0 := by simp [d]
  have hδ (i : Fin n) (h : i.1 + 1 < n) :
      d (i.1 + 1) = (Module.finrank K (δ i h).range : ℤ) := by
    dsimp only [d]
    rw [dif_pos h,dif_neg (by omega : i.1+1 ≠ 0)]
    all_goals rfl
  have hker (i : Fin n) :
      (Module.finrank K (α i).ker : ℤ) = d i.1 := by
    by_cases hi0 : i.1 = 0
    · have i0 : i = ⟨0,by have := i.2; omega⟩ := Fin.ext hi0
      rw [i0]
      change (Module.finrank K (α ⟨0,_⟩).ker : ℤ) = d 0
      rw [hd0,LinearMap.ker_eq_bot.mpr (hfirst _)]
      simp
    · let j : Fin n := ⟨i.1-1,by have := i.2; omega⟩
      have hj : j.1+1 < n := by have := i.2; dsimp [j]; omega
      have hi : (⟨j.1+1,hj⟩ : Fin n) = i := by apply Fin.ext; dsimp [j]; omega
      have he := (LinearMap.exact_iff.mp (hδα j hj))
      have hx : d i.1 = (Module.finrank K (δ j hj).range : ℤ) := by
        have hji : j.1+1=i.1 := by dsimp [j]; omega
        rw [← hji,hδ]
      rw [hx]
      calc
        (Module.finrank K (α i).ker : ℤ)
            = (Module.finrank K (α ⟨j.1+1,hj⟩).ker : ℤ) :=
                congrArg (fun k : Fin n => (Module.finrank K (α k).ker : ℤ)) hi.symm
        _ = (Module.finrank K (δ j hj).range : ℤ) := by rw [he]
  have hu (i : Fin n) : (Module.finrank K (U i) : ℤ) =
      (Module.finrank K (α i).range : ℤ) + d i.1 := by
    rw [← hker]
    exact_mod_cast (LinearMap.finrank_range_add_finrank_ker (α i)).symm
  have hx (i : Fin n) : (Module.finrank K (X i) : ℤ) =
      (Module.finrank K (α i).range : ℤ) + (Module.finrank K (β i).range : ℤ) := by
    exact_mod_cast rank_add_of_exact (α i) (β i) (hαβ i)
  have hz (i : Fin n) : (Module.finrank K (Z i) : ℤ) =
      (Module.finrank K (β i).range : ℤ) + d (i.1+1) := by
    by_cases hi : i.1+1 < n
    · rw [hδ i hi]
      exact_mod_cast rank_add_of_exact (β i) (δ i hi) (hβδ i hi)
    · have hs : i.1+1=n := by have := i.2; omega
      have hs' : Function.Surjective (β i) := by
        have hn : 0<n := by have := i.2; omega
        have hi' : i=⟨n-1,Nat.sub_lt hn Nat.one_pos⟩ := by apply Fin.ext; dsimp; omega
        exact hi'.symm ▸ hlast hn
      rw [hs,hdn,add_zero,LinearMap.range_eq_top.mpr hs']
      simp
  have hpoint (i : Fin n) : (Module.finrank K (X i) : ℤ) =
      (Module.finrank K (U i) : ℤ) + (Module.finrank K (Z i) : ℤ) - (d i.1 + d (i.1+1)) := by
    have h₁ := hu i
    have h₂ := hx i
    have h₃ := hz i
    omega
  unfold eulerChar
  simp_rw [hpoint,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [boundary_cancellation n d hd0 hdn,sub_zero]


end OMA.S_mo_360691

theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  open OMA.S_mo_360691 in
  refine ⟨?_,?_,finite_scissor_count,?_,euler_localization⟩
  · intro X _ M _ μ
    exact scissors_universal μ
  · intro X _
    exact ⟨scissor_empty X,scissor_union,scissor_stratify⟩
  · intro X Y _ _ _ _ A B
    exact finite_scissor_product A B
