import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1
namespace CubicCriticalBrooks
open Finset
variable {V : Type} [DecidableEq V]

def AdjNbr (R : Finset V) (E : V→V→Prop) [DecidableRel E] (x : V) : Finset V :=
  R.filter (fun y=>y≠x ∧ E x y)

def Proper (R : Finset V) (E : V→V→Prop) (c : V→Fin 3) : Prop :=
  ∀ x∈R,∀ y∈R,x≠y→E x y→c x≠c y

def perm3 (i : Fin 6) (x : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => x
  | 1 => if x=0 then 0 else if x=1 then 2 else 1
  | 2 => if x=0 then 1 else if x=1 then 0 else 2
  | 3 => if x=0 then 1 else if x=1 then 2 else 0
  | 4 => if x=0 then 2 else if x=1 then 0 else 1
  | _ => if x=0 then 2 else if x=1 then 1 else 0

theorem perm_align : ∀ a b c d : Fin 3, (a=b ↔ c=d) →
    ∃ i:Fin 6, Function.Injective (perm3 i) ∧ perm3 i a=c ∧ perm3 i b=d := by decide

theorem free_color (F : Finset (Fin 3)) (hf : F.card≤2) : ∃ a:Fin 3, a∉F := by
  have hlt : F.card < (univ : Finset (Fin 3)).card := by simpa using Nat.lt_of_le_of_lt hf (by decide : 2<3)
  by_contra hn
  have sub : (univ : Finset (Fin 3)) ⊆ F := by
    intro a _; by_contra ha; exact hn ⟨a,ha⟩
  have le := card_le_card sub
  omega

theorem color_subset (R : Finset V) (E : V→V→Prop)
    (crit : ∀ v∈R,∃ c:V→Fin 3,Proper (R.erase v) E c)
    (A : Finset V) (sub : A⊆R) (ne : A≠R) : ∃ c:V→Fin 3,Proper A E c := by
  classical
  have existsv : ∃ v∈R,v∉A := by
    by_contra h
    apply ne
    apply Subset.antisymm sub
    intro v hv
    by_contra hvA
    exact h ⟨v,hv,hvA⟩
  obtain ⟨v,hv,hn⟩:=existsv
  obtain ⟨c,hc⟩:=crit v hv
  refine ⟨c,?_⟩
  intro x hx y hy hxy e
  exact hc x (mem_erase.mpr ⟨fun h=>hn (h ▸ hx),sub hx⟩) y
    (mem_erase.mpr ⟨fun h=>hn (h ▸ hy),sub hy⟩) hxy e

theorem recolor_one (C : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (c : V→Fin 3) (hc : Proper C E c)
    (u : V) (a : Fin 3) (free : a∉(AdjNbr C E u).image c) :
    Proper C E (fun x=>if x=u then a else c x) := by
  intro x tx y ty xy e
  by_cases hx : x=u
  · subst x
    have hy : y≠u:=Ne.symm xy
    simp only [if_pos rfl,if_neg hy]
    intro eq
    exact free (mem_image.mpr ⟨y,mem_filter.mpr ⟨ty,hy,e⟩,eq.symm⟩)
  · by_cases hy : y=u
    · subst y
      simp only [if_neg hx,if_pos rfl]
      intro eq
      exact free (mem_image.mpr ⟨x,mem_filter.mpr ⟨tx,hx,sym x u e⟩,eq⟩)
    · simp only [if_neg hx,if_neg hy]
      exact hc x tx y ty xy e

-- If u,v form an independent boundary and u has at most one neighbor
-- on this side, a coloring making the boundary equal can be changed
-- to make it different while leaving all other vertices untouched.
theorem make_different (C : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (u v : V) (uv : u≠v)
    (c : V→Fin 3) (hc : Proper C E c) (hu : (AdjNbr C E u).card≤1) :
    ∃ d:V→Fin 3,Proper C E d ∧ d u≠d v := by
  classical
  let F:=insert (c v) ((AdjNbr C E u).image c)
  have hF : F.card≤2 := by
    have h1:=Finset.card_insert_le (c v) ((AdjNbr C E u).image c)
    have h2:=Finset.card_image_le (s:=AdjNbr C E u) (f:=c)
    change (insert (c v) ((AdjNbr C E u).image c)).card≤2
    omega
  obtain ⟨a,ha⟩:=free_color F hF
  have hfree : a∉(AdjNbr C E u).image c := by intro h; exact ha (mem_insert_of_mem h)
  have hav : a≠c v := by intro h; exact ha (h ▸ mem_insert_self _ _)
  refine ⟨fun x=>if x=u then a else c x,recolor_one C E sym c hc u a hfree,?_⟩
  simpa [Ne.symm uv] using hav

-- If both independent boundary vertices have at most one neighbor
-- each, recolor them simultaneously to a common unused color.
theorem make_same (C : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (u v : V) (uv : u≠v) (nonadj : ¬ E u v)
    (c : V→Fin 3) (hc : Proper C E c) (hu : (AdjNbr C E u).card≤1) (hv : (AdjNbr C E v).card≤1) :
    ∃ d:V→Fin 3,Proper C E d ∧ d u=d v := by
  classical
  let F:=((AdjNbr C E u).image c)∪((AdjNbr C E v).image c)
  have hF : F.card≤2 := by
    have h1:=Finset.card_union_le ((AdjNbr C E u).image c) ((AdjNbr C E v).image c)
    have h2:=Finset.card_image_le (s:=AdjNbr C E u) (f:=c)
    have h3:=Finset.card_image_le (s:=AdjNbr C E v) (f:=c)
    change (((AdjNbr C E u).image c)∪((AdjNbr C E v).image c)).card≤2
    omega
  obtain ⟨a,ha⟩:=free_color F hF
  let d : V→Fin 3:=fun x=>if x=u ∨ x=v then a else c x
  refine ⟨d,?_,by simp [d]⟩
  intro x tx y ty xy e
  by_cases hx : x=u ∨ x=v
  · have hy : ¬ (y=u ∨ y=v) := by
      intro hy
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
      · exact xy rfl
      · exact nonadj e
      · exact nonadj (sym v u e)
      · exact xy rfl
    simp only [d,if_pos hx,if_neg hy]
    intro eq
    rcases hx with hx|hx <;> subst x
    · exact ha (mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨ty,Ne.symm xy,e⟩,eq.symm⟩))
    · exact ha (mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨ty,Ne.symm xy,e⟩,eq.symm⟩))
  · by_cases hy : y=u ∨ y=v
    · simp only [d,if_neg hx,if_pos hy]
      intro eq
      rcases hy with hy|hy <;> subst y
      · exact ha (mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨tx,xy,sym x u e⟩,eq⟩))
      · exact ha (mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨tx,xy,sym x v e⟩,eq⟩))
    · simpa only [d,if_neg hx,if_neg hy] using hc x tx y ty xy e

-- Align two side colorings across their two common boundary vertices.
theorem combine_boundary (A B : Finset V) (E : V→V→Prop)
    (sym : ∀ x y,E x y→E y x) (u v : V)
    (cross : ∀ x∈A,∀ y∈B,¬ E x y)
    (ca cb : V→Fin 3) (ha : Proper (insert u (insert v A)) E ca)
    (hb : Proper (insert u (insert v B)) E cb) (agree : ca u=ca v ↔ cb u=cb v) :
    ∃ c:V→Fin 3,Proper (insert u (insert v (A∪B))) E c := by
  obtain ⟨i,inj,eu,ev⟩:=perm_align (cb u) (cb v) (ca u) (ca v) agree.symm
  let C1:=insert u (insert v A)
  let C2:=insert u (insert v B)
  let col:V→Fin 3:=fun x=>if x∈C1 then ca x else perm3 i (cb x)
  have allmem : ∀ x, x∈insert u (insert v (A∪B)) → x∈C1 ∨ x∈C2 := by
    intro x hx
    simp only [mem_insert,mem_union] at hx
    simp only [C1,C2,mem_insert]
    tauto
  refine ⟨col,?_⟩
  intro x tx y ty xy e
  by_cases hx : x∈C1
  · by_cases hy : y∈C1
    · simpa only [col,if_pos hx,if_pos hy] using ha x hx y hy xy e
    · have yb : y∈C2 := (allmem y ty).resolve_left hy
      have xeq : ca x=perm3 i (cb x) := by
        simp only [C1,mem_insert] at hx
        rcases hx with h|h|h
        · simpa [h] using eu.symm
        · simpa [h] using ev.symm
        · have hb' : y∈B := by
            simp only [C2,mem_insert] at yb
            rcases yb with yh|yh|yh
            · exact False.elim (hy (by simp [C1,yh]))
            · exact False.elim (hy (by simp [C1,yh]))
            · exact yh
          exact False.elim (cross x h y hb' e)
      have xb : x∈C2 := by
        simp only [C1,mem_insert] at hx
        rcases hx with h|h|h
        · simp [C2,h]
        · simp [C2,h]
        · have hb' : y∈B := by
            simp only [C2,mem_insert] at yb
            rcases yb with yh|yh|yh
            · exact False.elim (hy (by simp [C1,yh]))
            · exact False.elim (hy (by simp [C1,yh]))
            · exact yh
          exact False.elim (cross x h y hb' e)
      simp only [col,if_pos hx,if_neg hy,xeq]
      intro eq; exact hb x xb y yb xy e (inj eq)
  · by_cases hy : y∈C1
    · have xb : x∈C2 := (allmem x tx).resolve_left hx
      have yeq : ca y=perm3 i (cb y) := by
        simp only [C1,mem_insert] at hy
        rcases hy with h|h|h
        · simpa [h] using eu.symm
        · simpa [h] using ev.symm
        · have ha' : x∈B := by
            simp only [C2,mem_insert] at xb
            rcases xb with xh|xh|xh
            · exact False.elim (hx (by simp [C1,xh]))
            · exact False.elim (hx (by simp [C1,xh]))
            · exact xh
          exact False.elim (cross y h x ha' (sym x y e))
      have yb : y∈C2 := by
        simp only [C1,mem_insert] at hy
        rcases hy with h|h|h
        · simp [C2,h]
        · simp [C2,h]
        · have ha' : x∈B := by
            simp only [C2,mem_insert] at xb
            rcases xb with xh|xh|xh
            · exact False.elim (hx (by simp [C1,xh]))
            · exact False.elim (hx (by simp [C1,xh]))
            · exact xh
          exact False.elim (cross y h x ha' (sym x y e))
      simp only [col,if_neg hx,if_pos hy,yeq]
      intro eq; exact hb x xb y yb xy e (inj eq)
    · have xb : x∈C2 := (allmem x tx).resolve_left hx
      have yb : y∈C2 := (allmem y ty).resolve_left hy
      simp only [col,if_neg hx,if_neg hy]
      intro eq; exact hb x xb y yb xy e (inj eq)

-- If the left side has equal boundary and right different, force one
-- compatible change. The two sides' degrees sum to at most three.
theorem resolve_conflict (A B : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (u v : V) (uv : u≠v)
    (cross : ∀ x∈A,∀ y∈B,¬ E x y)
    (du : (AdjNbr (insert u (insert v A)) E u).card+(AdjNbr (insert u (insert v B)) E u).card≤3)
    (dv : (AdjNbr (insert u (insert v A)) E v).card+(AdjNbr (insert u (insert v B)) E v).card≤3)
    (ca cb : V→Fin 3) (ha : Proper (insert u (insert v A)) E ca)
    (hb : Proper (insert u (insert v B)) E cb) (same : ca u=ca v) (diff : cb u≠cb v) :
    ∃ c:V→Fin 3,Proper (insert u (insert v (A∪B))) E c := by
  have nonadj : ¬ E u v := by
    intro ev; exact ha u (by simp) v (by simp) uv ev same
  by_cases hdu : (AdjNbr (insert u (insert v A)) E u).card≤1
  · obtain ⟨d,hdr,hd⟩:=make_different (insert u (insert v A)) E sym u v uv ca ha hdu
    exact combine_boundary A B E sym u v cross d cb hdr hb (by simp [hd,diff])
  · by_cases hdv : (AdjNbr (insert u (insert v A)) E v).card≤1
    · obtain ⟨d,hdr,hd⟩:=make_different (insert u (insert v A)) E sym v u (Ne.symm uv) ca ha hdv
      exact combine_boundary A B E sym u v cross d cb hdr hb (by simp [Ne.symm hd,diff])
    · obtain ⟨d,hdr,hd⟩:=make_same (insert u (insert v B)) E sym u v uv nonadj cb hb (by omega) (by omega)
      exact combine_boundary A B E sym u v cross ca d ha hdr (by simp [same,hd])

-- Direct contradiction if a cubic vertex-critical graph splits after
-- deleting two vertices. Boundary edge case already agrees (different).
theorem no_two_cut (R A B : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (u v : V) (uv : u≠v)
    (cover : R=insert u (insert v (A∪B)))
    (ha : A.Nonempty) (hb : B.Nonempty) (disj : Disjoint A B)
    (ua : u∉A) (va : v∉A) (ub : u∉B) (vb : v∉B)
    (cross : ∀ x∈A,∀ y∈B,¬E x y)
    (degree : ∀ x∈R,(AdjNbr R E x).card≤3)
    (crit : ∀ w∈R,∃ c:V→Fin 3,Proper (R.erase w) E c) :
    ∃ c:V→Fin 3,Proper R E c := by
  classical
  let C1:=insert u (insert v A)
  let C2:=insert u (insert v B)
  have sub1 : C1⊆R := by intro x hx; rw [cover]; simpa [C1] using (show x∈insert u (insert v (A∪B)) from by simp [C1] at hx; aesop)
  have sub2 : C2⊆R := by intro x hx; rw [cover]; simpa [C2] using (show x∈insert u (insert v (A∪B)) from by simp [C2] at hx; aesop)
  have ne1 : C1≠R := by
    obtain ⟨b,hb'⟩:=hb
    have bn : b∉C1 := by
      simp only [C1,mem_insert,not_or]
      exact ⟨fun h=>ub (h ▸ hb'),fun h=>vb (h ▸ hb'),fun h => Finset.disjoint_left.mp disj h hb'⟩
    intro eq; exact bn (eq.symm ▸ (show b∈R by simp [cover,hb']))
  have ne2 : C2≠R := by
    obtain ⟨a,ha'⟩:=ha
    have an : a∉C2 := by
      simp only [C2,mem_insert,not_or]
      exact ⟨fun h=>ua (h ▸ ha'),fun h=>va (h ▸ ha'),(Finset.disjoint_left.mp disj ha')⟩
    intro eq; exact an (eq.symm ▸ (show a∈R by simp [cover,ha']))
  obtain ⟨ca,hca⟩:=color_subset R E crit C1 sub1 ne1
  obtain ⟨cb,hcb⟩:=color_subset R E crit C2 sub2 ne2
  rw [cover]
  by_cases sameA : ca u=ca v
  · by_cases sameB : cb u=cb v
    · exact combine_boundary A B E sym u v cross ca cb hca hcb (by simp [sameA,sameB])
    · have nonadj : ¬ E u v := by intro e; exact hca u (by simp [C1]) v (by simp [C1]) uv e sameA
      have bd : ∀ w∈({u,v}:Finset V), (AdjNbr C1 E w).card+(AdjNbr C2 E w).card≤3 := by
        intro w hw
        have dj : Disjoint (AdjNbr C1 E w) (AdjNbr C2 E w) := by
          apply Finset.disjoint_left.mpr
          intro z hz1 hz2
          obtain ⟨z1,zw,e⟩:=mem_filter.mp hz1
          obtain ⟨z2,_,_⟩:=mem_filter.mp hz2
          have zu : z≠u := by
            intro h; subst z
            simp only [mem_insert,mem_singleton] at hw
            rcases hw with eq|eq
            · exact zw eq.symm
            · exact nonadj (sym v u (eq ▸ e))
          have zv : z≠v := by
            intro h; subst z
            simp only [mem_insert,mem_singleton] at hw
            rcases hw with eq|eq
            · exact nonadj (eq ▸ e)
            · exact zw eq.symm
          have za : z∈A := by simpa [C1,zu,zv] using z1
          have zb : z∈B := by simpa [C2,zu,zv] using z2
          exact Finset.disjoint_left.mp disj za zb
        have sub : AdjNbr C1 E w ∪ AdjNbr C2 E w ⊆ AdjNbr R E w := by
          intro z hz
          rcases mem_union.mp hz with h|h
          · obtain ⟨z1,zw,e⟩:=mem_filter.mp h; exact mem_filter.mpr ⟨sub1 z1,zw,e⟩
          · obtain ⟨z2,zw,e⟩:=mem_filter.mp h; exact mem_filter.mpr ⟨sub2 z2,zw,e⟩
        have wr : w∈R := by simp only [mem_insert,mem_singleton] at hw; rcases hw with h|h <;> simp [cover,h]
        calc
          _ = (AdjNbr C1 E w ∪ AdjNbr C2 E w).card := (card_union_of_disjoint dj).symm
          _ ≤ (AdjNbr R E w).card := card_le_card sub
          _ ≤ 3 := degree w wr
      exact resolve_conflict A B E sym u v uv cross (bd u (by simp)) (bd v (by simp)) ca cb hca hcb sameA sameB
  · by_cases sameB : cb u=cb v
    · -- symmetric branch will use the same boundary-degree lemma
      have nonadj : ¬ E u v := by intro e; exact hcb u (by simp [C2]) v (by simp [C2]) uv e sameB
      have bd : ∀ w∈({u,v}:Finset V), (AdjNbr C1 E w).card+(AdjNbr C2 E w).card≤3 := by
        intro w hw
        have dj : Disjoint (AdjNbr C1 E w) (AdjNbr C2 E w) := by
          apply Finset.disjoint_left.mpr
          intro z hz1 hz2
          obtain ⟨z1,zw,e⟩:=mem_filter.mp hz1
          obtain ⟨z2,_,_⟩:=mem_filter.mp hz2
          have zu : z≠u := by
            intro h; subst z
            simp only [mem_insert,mem_singleton] at hw
            rcases hw with eq|eq
            · exact zw eq.symm
            · exact nonadj (sym v u (eq ▸ e))
          have zv : z≠v := by
            intro h; subst z
            simp only [mem_insert,mem_singleton] at hw
            rcases hw with eq|eq
            · exact nonadj (eq ▸ e)
            · exact zw eq.symm
          have za : z∈A := by simpa [C1,zu,zv] using z1
          have zb : z∈B := by simpa [C2,zu,zv] using z2
          exact Finset.disjoint_left.mp disj za zb
        have sub : AdjNbr C1 E w ∪ AdjNbr C2 E w ⊆ AdjNbr R E w := by
          intro z hz
          rcases mem_union.mp hz with h|h
          · obtain ⟨z1,zw,e⟩:=mem_filter.mp h; exact mem_filter.mpr ⟨sub1 z1,zw,e⟩
          · obtain ⟨z2,zw,e⟩:=mem_filter.mp h; exact mem_filter.mpr ⟨sub2 z2,zw,e⟩
        have wr : w∈R := by simp only [mem_insert,mem_singleton] at hw; rcases hw with h|h <;> simp [cover,h]
        calc
          _ = (AdjNbr C1 E w ∪ AdjNbr C2 E w).card := (card_union_of_disjoint dj).symm
          _ ≤ (AdjNbr R E w).card := card_le_card sub
          _ ≤ 3 := degree w wr
      have d1 := bd u (by simp); have d2:=bd v (by simp)
      have h := resolve_conflict B A E sym u v uv (by intro x hx y hy e; exact cross y hy x hx (sym x y e))
        (by simpa [C1,C2,add_comm] using d1) (by simpa [C1,C2,add_comm] using d2) cb ca hcb hca sameB sameA
      simpa [union_comm] using h
    · exact combine_boundary A B E sym u v cross ca cb hca hcb (by simp [sameA,sameB])

-- Every nontrivial partition after deleting two vertices has a crossing edge.
theorem connected_after_pair (R : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (u v : V) (uv : u≠v) (tu : u∈R) (tv : v∈R)
    (degree : ∀ x∈R,(AdjNbr R E x).card≤3)
    (crit : ∀ w∈R,∃ c:V→Fin 3,Proper (R.erase w) E c)
    (bad : ¬∃ c:V→Fin 3,Proper R E c)
    (A : Finset V) (ha : A.Nonempty) (sub : A⊆(R.erase u).erase v)
    (hb : (((R.erase u).erase v)\A).Nonempty) :
    ∃ x∈A,∃ y∈(((R.erase u).erase v)\A),E x y := by
  classical
  by_contra ng
  let U:=(R.erase u).erase v
  let B:=U\A
  have ab : A∪B=U := by
    ext x; constructor
    · intro h; rcases mem_union.mp h with h|h
      · exact sub h
      · exact (mem_sdiff.mp h).1
    · intro h; by_cases ha : x∈A
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,ha⟩)
  have disj : Disjoint A B := by apply disjoint_left.mpr; intro x h hx; exact (mem_sdiff.mp hx).2 h
  have ua : u∉A := by intro h; have := sub h; simp at this
  have va : v∉A := by intro h; have := sub h; simp at this
  have ub : u∉B := by simp [B,U]
  have vb : v∉B := by simp [B,U]
  have cover : R=insert u (insert v (A∪B)) := by
    rw [ab]; ext x; simp only [U,mem_insert,mem_erase]
    by_cases xu : x=u
    · subst x; simp [tu]
    · by_cases xv : x=v
      · subst x; simp [tv]
      · simp [xu,xv]
  exact bad (no_two_cut R A B E sym u v uv cover ha hb disj ua va ub vb
    (fun x hx y hy e=>ng ⟨x,hx,y,hy,e⟩) degree crit)

-- Color one more vertex if a distinct neighbor is still uncolored.
theorem greedy_extend (R C : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (z p : V) (tz : z∈R) (tp : p∈R)
    (zp : z≠p) (edge : E z p) (sub : C⊆R) (zc : z∉C) (pc : p∉C)
    (degree : ∀ x∈R,(AdjNbr R E x).card≤3)
    (c : V→Fin 3) (hc : Proper C E c) :
    ∃ d:V→Fin 3,Proper (insert z C) E d ∧ ∀ x∈C,d x=c x := by
  classical
  have hsub : insert p (AdjNbr C E z) ⊆ AdjNbr R E z := by
    intro x hx
    rcases mem_insert.mp hx with hp|hp
    · subst x; exact mem_filter.mpr ⟨tp,Ne.symm zp,edge⟩
    · obtain ⟨tx,xz,ex⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨sub tx,xz,ex⟩
  have hpnc : p∉AdjNbr C E z := fun h=>pc (mem_filter.mp h).1
  have hcard:=card_le_card hsub
  rw [card_insert_of_notMem hpnc] at hcard
  have h2 : (AdjNbr C E z).card≤2 := by have := degree z tz; omega
  have hfree : ((AdjNbr C E z).image c).card≤2 := (card_image_le).trans h2
  obtain ⟨a,ha⟩:=free_color ((AdjNbr C E z).image c) hfree
  let col : V→Fin 3 := fun x=>if x=z then a else c x
  refine ⟨col,?_,?_⟩
  · intro x tx y ty xy e
    by_cases xz : x=z
    · subst x
      have yz : y≠z:=Ne.symm xy
      have yc : y∈C := (mem_insert.mp ty).resolve_left yz
      simp only [col,if_pos rfl,if_neg yz]
      intro eq; exact ha (mem_image.mpr ⟨y,mem_filter.mpr ⟨yc,yz,e⟩,eq.symm⟩)
    · by_cases yz : y=z
      · subst y
        have xc : x∈C := (mem_insert.mp tx).resolve_left xz
        simp only [col,if_neg xz,if_pos rfl]
        intro eq; exact ha (mem_image.mpr ⟨x,mem_filter.mpr ⟨xc,xz,sym x z e⟩,eq⟩)
      · simp only [col,if_neg xz,if_neg yz]
        exact hc x ((mem_insert.mp tx).resolve_left xz) y ((mem_insert.mp ty).resolve_left yz) xy e
  · intro x hx
    have xz : x≠z := by intro h; subst x; exact zc hx
    simp [col,xz]

-- Precolor two nonadjacent vertices equal. The remaining graph is
-- connected by the verified no-two-cut result. Grow an uncolored prefix
-- from the prescribed final vertex, recursively color its complement.
theorem color_except_last (R : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (x y v : V)
    (xy : x≠y) (vx : v≠x) (vy : v≠y) (tx : x∈R) (ty : y∈R) (tv : v∈R)
    (nonadj : ¬ E x y)
    (degree : ∀ w∈R,(AdjNbr R E w).card≤3)
    (crit : ∀ w∈R,∃ c:V→Fin 3,Proper (R.erase w) E c)
    (bad : ¬∃ c:V→Fin 3,Proper R E c) :
    ∃ c : V→Fin 3, Proper (R.erase v) E c ∧ c x=0 ∧ c y=0 := by
  classical
  let U:=(R.erase x).erase y
  have vu : v∈U := by simp [U,vx,vy,tv]
  have subUR : U⊆R := by intro z hz; exact (mem_erase.mp (mem_erase.mp hz).2).2
  have xu : x∉U := by simp [U]
  have yu : y∉U := by simp [U]
  have aux : ∀ n : Nat, ∀ A : Finset V, A⊆U → v∈A → U.card-A.card=n →
      ∃ c:V→Fin 3, Proper (R\A) E c ∧ c x=0 ∧ c y=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A su va hn
      by_cases eq : A=U
      · subst A
        refine ⟨fun _=>0,?_,rfl,rfl⟩
        intro a ha b hb ab e
        obtain ⟨ta,na⟩:=mem_sdiff.mp ha
        obtain ⟨tb,nb⟩:=mem_sdiff.mp hb
        have ha' : a=x ∨ a=y := by
          by_cases h : a=x
          · exact Or.inl h
          · right; by_contra hy; exact na (mem_erase.mpr ⟨hy,mem_erase.mpr ⟨h,ta⟩⟩)
        have hb' : b=x ∨ b=y := by
          by_cases h : b=x
          · exact Or.inl h
          · right; by_contra hy; exact nb (mem_erase.mpr ⟨hy,mem_erase.mpr ⟨h,tb⟩⟩)
        rcases ha' with h|h <;> rcases hb' with h'|h' <;> subst a <;> subst b
        · exact False.elim (ab rfl)
        · exact False.elim (nonadj e)
        · exact False.elim (nonadj (sym y x e))
        · exact False.elim (ab rfl)
      · have hb : (U\A).Nonempty := by
          by_contra hn'
          have he : U\A=∅ := not_nonempty_iff_eq_empty.mp hn'
          exact eq (Subset.antisymm su (by intro w hw; by_contra h; have hm : w∈U\A := mem_sdiff.mpr ⟨hw,h⟩; rw [he] at hm; exact notMem_empty w hm))
        obtain ⟨p,hp,z,hz,epz⟩:=connected_after_pair R E sym x y xy tx ty degree crit bad A ⟨v,va⟩ su hb
        obtain ⟨zu,za⟩:=mem_sdiff.mp hz
        let A':=insert z A
        have su' : A'⊆U := by
          intro w hw; rcases mem_insert.mp hw with h|h
          · subst w; exact zu
          · exact su h
        have hcard : A'.card=A.card+1 := card_insert_of_notMem za
        have hle : A'.card≤U.card := card_le_card su'
        have nlt : U.card-A'.card<n := by omega
        obtain ⟨c,hc,cx,cy⟩:=ih _ nlt A' su' (mem_insert_of_mem va) rfl
        let C:=R\A'
        have zc : z∉C := by simp [C,A']
        have pc : p∉C := by simp [C,A',hp]
        have zp : z≠p := by intro h; exact za (h.symm ▸ hp)
        obtain ⟨d,hdr,hd⟩:=greedy_extend R C E sym z p (subUR zu) (subUR (su hp)) zp (sym p z epz) (sdiff_subset) zc pc degree c hc
        have heq : insert z C=R\A := by
          ext w; simp only [C,A',mem_insert,mem_sdiff,not_or]
          by_cases h : w=z
          · subst w; simp [subUR zu,za]
          · simp [h]
        have xc : x∈C := mem_sdiff.mpr ⟨tx,fun h=>xu (su' h)⟩
        have yc : y∈C := mem_sdiff.mpr ⟨ty,fun h=>yu (su' h)⟩
        exact ⟨d,heq ▸ hdr,(hd x xc).trans cx,(hd y yc).trans cy⟩
  obtain ⟨c,hc,cx,cy⟩:=aux (U.card-({v}:Finset V).card) {v}
    (by intro w hw; have h:=mem_singleton.mp hw; simpa [h] using vu) (by simp) rfl
  exact ⟨c,by simpa only [sdiff_singleton_eq_erase] using hc,cx,cy⟩

-- If the final hole sees two equal-colored distinct neighbors, at most
-- two colors are forbidden; extend the proper puncture coloring.
theorem finish_repeated (R : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (v x y : V) (tv : v∈R)
    (hx : x∈AdjNbr R E v) (hy : y∈AdjNbr R E v) (xy : x≠y)
    (degree : (AdjNbr R E v).card≤3)
    (c : V→Fin 3) (hc : Proper (R.erase v) E c) (same : c x=c y) :
    ∃ d:V→Fin 3,Proper R E d := by
  classical
  let N:=AdjNbr R E v
  have img : N.image c=(N.erase y).image c := by
    ext a
    constructor
    · intro ha
      obtain ⟨z,hz,hza⟩:=mem_image.mp ha
      by_cases zy : z=y
      · subst z; exact mem_image.mpr ⟨x,mem_erase.mpr ⟨xy,hx⟩,same.trans hza⟩
      · exact mem_image.mpr ⟨z,mem_erase.mpr ⟨zy,hz⟩,hza⟩
    · intro ha; obtain ⟨z,hz,hza⟩:=mem_image.mp ha
      exact mem_image.mpr ⟨z,(mem_erase.mp hz).2,hza⟩
  have hN : (N.erase y).card≤2 := by
    rw [card_erase_of_mem hy]
    exact Nat.sub_le_sub_right degree 1
  have hfree : (N.image c).card≤2 := by rw [img]; exact card_image_le.trans hN
  obtain ⟨a,ha⟩:=free_color (N.image c) hfree
  let d : V→Fin 3:=fun z=>if z=v then a else c z
  refine ⟨d,?_⟩
  intro p tp q tq pq e
  by_cases pv : p=v
  · subst p
    have qv : q≠v:=Ne.symm pq
    simp only [d,if_pos rfl,if_neg qv]
    intro eq
    exact ha (mem_image.mpr ⟨q,mem_filter.mpr ⟨tq,qv,e⟩,eq.symm⟩)
  · by_cases qv : q=v
    · subst q
      simp only [d,if_neg pv,if_pos rfl]
      intro eq
      exact ha (mem_image.mpr ⟨p,mem_filter.mpr ⟨tp,pv,sym p v e⟩,eq⟩)
    · simp only [d,if_neg pv,if_neg qv]
      exact hc p (mem_erase.mpr ⟨pv,tp⟩) q (mem_erase.mpr ⟨qv,tq⟩) pq e

-- A finite cubic vertex-critical obstruction is a K4; no external
-- Brooks theorem is needed.
theorem cubic_is_K4 (R : Finset V) (E : V→V→Prop) [DecidableRel E]
    (sym : ∀ x y,E x y→E y x) (hne : R.Nonempty)
    (degree : ∀ v∈R,(AdjNbr R E v).card=3)
    (crit : ∀ w∈R,∃ c:V→Fin 3,Proper (R.erase w) E c)
    (bad : ¬∃ c:V→Fin 3,Proper R E c) :
    R.card=4 ∧ ∀ x∈R,∀ y∈R,x≠y→E x y := by
  classical
  obtain ⟨v,tv⟩:=hne
  let N:=AdjNbr R E v
  have cl : ∀ x∈N,∀ y∈N,x≠y→E x y := by
    intro x hx y hy xy
    by_contra na
    obtain ⟨tx,xv,ex⟩:=mem_filter.mp hx
    obtain ⟨ty,yv,ey⟩:=mem_filter.mp hy
    obtain ⟨c,hc,cx,cy⟩:=color_except_last R E sym x y v xy (Ne.symm xv) (Ne.symm yv) tx ty tv na
      (fun z hz=>(degree z hz).le) crit bad
    exact bad (finish_repeated R E sym v x y tv hx hy xy (degree v tv).le c hc (cx.trans cy.symm))
  let C:=insert v N
  have Csub : C⊆R := by
    intro x hx; rcases mem_insert.mp hx with h|h
    · simpa [h] using tv
    · exact (mem_filter.mp h).1
  have Ccard : C.card=4 := by
    have hn : v∉N := by simp [N,AdjNbr]
    change (insert v N).card=4
    rw [card_insert_of_notMem hn,degree v tv]
  have clique : ∀ x∈C,∀ y∈C,x≠y→E x y := by
    intro x hx y hy xy
    rcases mem_insert.mp hx with h|h
    · subst x
      rcases mem_insert.mp hy with h'|h'
      · exact False.elim (xy h'.symm)
      · exact (mem_filter.mp h').2.2
    · rcases mem_insert.mp hy with h'|h'
      · subst y; exact sym v x (mem_filter.mp h).2.2
      · exact cl x h y h' xy
  have hCR : C=R := by
    by_contra h
    obtain ⟨c,hc⟩:=color_subset R E crit C Csub h
    have inj : Set.InjOn c (C : Set V) := by
      intro x hx y hy eq
      by_contra xy
      exact hc x hx y hy xy (clique x hx y hy xy) eq
    have hcard := card_image_of_injOn inj
    have hle : (C.image c).card≤3 := by
      have hh := card_le_card (subset_univ (C.image c))
      simpa using hh
    omega
  exact ⟨hCR ▸ Ccard,hCR ▸ clique⟩

end CubicCriticalBrooks
theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n R E dE sym nonempty degree critically bad
  exact CubicCriticalBrooks.cubic_is_K4 R E sym nonempty degree
    (by intro w hw; obtain ⟨c,pc⟩:=critically w hw
        exact ⟨c,fun x hx y hy ne edge => pc hx hy ne edge⟩)
    (by rintro ⟨c,pc⟩; exact bad ⟨c,by intro x hx y hy ne edge; exact pc x hx y hy ne edge⟩)
