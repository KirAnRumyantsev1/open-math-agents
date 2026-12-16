import OMAStatements.S_mo_417425

namespace OMA.S_mo_417425

open NumberField
open scoped MatrixGroups NumberField

open Matrix.GeneralLinearGroup
lemma root_unit (u : ℝˣ) (hu : 0 < (u : ℝ)) (d : ℕ) :
    ∃ t : ℝˣ, t ^ (d+1) = u := by
  let x : ℝ := (u : ℝ) ^ (1 / (d+1 : ℝ))
  have hxp : 0 < x := Real.rpow_pos_of_pos hu _
  refine ⟨Units.mk0 x (ne_of_gt hxp),?_⟩
  ext
  change x ^ (d+1 : ℕ) = (u : ℝ)
  dsimp [x]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  push_cast
  rw [one_div_mul_cancel (by positivity : (d : ℝ) + 1 ≠ 0), Real.rpow_one]

lemma normalize_arch (K : Type) [Field K] (d : ℕ) (y : Arch K d)
    (hy : archPositive y) : ∃ x : Arch K d, special x ∧ sameGL y x := by
  classical
  choose t ht using fun w => root_unit _ (hy w) d
  let x := scalar (d:=d) t⁻¹ * y
  refine ⟨x, ?_, 1, t⁻¹, ?_, ?_⟩
  · intro w
    change det (scalar (d:=d) t⁻¹ w * y w) = 1
    simp [OMA.S_mo_417425.scalar, det_scalar, ← inv_pow, ht]
  · intro w
    simp
  · funext w
    simp [x, embed]

lemma lift_det (K : Type) [Field K] (d : ℕ) (u : (𝓞 K)ˣ) : det (detLift d u) = u :=
  (Matrix.GeneralLinearGroup.det_surjective u).choose_spec

lemma scalar_swap (K : Type) [Field K] (d : ℕ) (t : RealPlace K → ℝˣ) (a : Arch K d) :
    scalar t * a = a * scalar t := by
  funext w
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

lemma embed_mul' (K : Type) [Field K] (d : ℕ)
    (a b : GL (Fin (d + 1)) (𝓞 K)) :
    embed (a*b) = (embed a * embed b : Arch K d) := by
  funext w
  exact map_mul (Matrix.GeneralLinearGroup.map (realInt w)) a b

lemma fiber_arch (K : Type) [Field K] (d : ℕ) (x y : Arch K d)
    (hx : special x) (hy : special y) :
    sameGL x y ↔ ∃ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ),
        positive u ∧ Roots d u t ∧ sameSL (scalar t⁻¹ * embed (detLift d u) * x) y := by
  constructor
  · rintro ⟨g,s,hg,hs⟩
    let u := det g
    let a := detLift d u
    refine ⟨u,s⁻¹,hg,?_,g*a⁻¹,?_,?_⟩
    · intro w
      have hh := congrArg (fun v : Arch K d => det (v w)) hs
      change det (y w) = det (scalar (d:=d) s w * embed g w * x w) at hh
      rw [map_mul, map_mul, hx w, hy w, mul_one] at hh
      simp only [OMA.S_mo_417425.scalar, det_scalar, Fintype.card_fin, embed,
        Matrix.GeneralLinearGroup.map_det] at hh
      change (s w)⁻¹ ^ (d+1) = realUnit w u
      rw [inv_pow]
      exact eq_of_inv_mul_eq_one (by
        rw [inv_inv]
        exact hh.symm)
    · simp [a,lift_det,u]
    · rw [inv_inv, hs, embed_mul']
      have hi : embed (a⁻¹) * (embed a : Arch K d) = 1 := by
        rw [← embed_mul', inv_mul_cancel]
        funext w
        simp [embed]
      change scalar s * embed g * x = embed g * embed a⁻¹ * (scalar s * embed a * x)
      have hc := scalar_swap K d s (embed g * embed a⁻¹)
      calc
        _ = (scalar s * (embed g * (embed a⁻¹ * embed a))) * x := by rw [hi,mul_one]
        _ = ((scalar s * (embed g * embed a⁻¹)) * embed a) * x := by group
        _ = _ := by rw [hc]; group
  · rintro ⟨u,t,hu,ht,h,hh,he⟩
    refine ⟨h * detLift d u,t⁻¹,?_,?_⟩
    · simpa [hh,lift_det] using hu
    · rw [he, embed_mul']
      change embed h * (scalar t⁻¹ * embed (detLift d u) * x) =
        scalar t⁻¹ * (embed h * embed (detLift d u)) * x
      simp only [← mul_assoc]
      rw [← scalar_swap K d t⁻¹ (embed h)]

lemma int_inj {K : Type} [Field K] (w : RealPlace K) :
    Function.Injective (realInt w) :=
  (InfinitePlace.embedding_of_isReal w.2).injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)

lemma unit_inj {K : Type} [Field K] (w : RealPlace K) :
    Function.Injective (realUnit w) := by
  intro a b hab
  apply Units.ext
  exact int_inj w (congrArg (fun z : ℝˣ => z.val) hab)

lemma integral_scalar {K : Type} [Field K] [Nonempty (RealPlace K)] (d : ℕ)
    (g : GL (Fin (d+1)) (𝓞 K)) (t : RealPlace K → ℝˣ)
    (he : embed g = scalar t) : ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v := by
  let a : 𝓞 K := (g : Matrix (Fin (d+1)) (Fin (d+1)) (𝓞 K)) 0 0
  let b : 𝓞 K := (↑(g⁻¹) : Matrix (Fin (d+1)) (Fin (d+1)) (𝓞 K)) 0 0
  have h1 (w : RealPlace K) : realInt w a = (t w : ℝ) := by
    have h := congrArg (fun x : Arch K d => (↑(x w) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) 0 0) he
    simpa [a,embed,OMA.S_mo_417425.scalar,Matrix.GeneralLinearGroup.coe_scalar] using h
  have hi (w : RealPlace K) : embed g⁻¹ w = Matrix.GeneralLinearGroup.scalar _ ((t w)⁻¹) := by
    change Matrix.GeneralLinearGroup.map (realInt w) g⁻¹ = _
    rw [map_inv]
    have hv := congrFun he w
    change Matrix.GeneralLinearGroup.map (realInt w) g = _ at hv
    rw [hv, map_inv]
    rfl
  have h2 (w : RealPlace K) : realInt w b = (((t w)⁻¹ : ℝˣ) : ℝ) := by
    have h := congrArg (fun x : GL (Fin (d+1)) ℝ => (↑x : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) 0 0) (hi w)
    change realInt w b = (↑(Matrix.GeneralLinearGroup.scalar (Fin (d+1)) ((t w)⁻¹) : GL (Fin (d+1)) ℝ) :
      Matrix (Fin (d+1)) (Fin (d+1)) ℝ) 0 0 at h
    simpa only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using h
  let w₀ : RealPlace K := Classical.choice inferInstance
  have hh : a*b = 1 := by
    apply int_inj w₀
    rw [map_mul,h1,h2,map_one,← Units.val_mul,mul_inv_cancel,Units.val_one]
  let v : (𝓞 K)ˣ := ⟨a,b,hh,by simpa [mul_comm] using hh⟩
  refine ⟨v,?_⟩
  funext w
  apply Units.ext
  exact (h1 w).symm

lemma special_root {K : Type} [Field K] (d : ℕ) (u : (𝓞 K)ˣ)
    (t : RealPlace K → ℝˣ) (ht : Roots d u t) :
    special (scalar t⁻¹ * embed (detLift d u) : Arch K d) := by
  intro w
  change det (Matrix.GeneralLinearGroup.scalar _ (t w)⁻¹ *
    Matrix.GeneralLinearGroup.map (realInt w) (detLift d u)) = 1
  simp only [map_mul, det_scalar, Fintype.card_fin, Matrix.GeneralLinearGroup.map_det,
    lift_det]
  change (t w)⁻¹ ^ (d+1) * realUnit w u = 1
  rw [inv_pow, ht w, inv_mul_cancel]

lemma embed_scalar' {K : Type} [Field K] (d : ℕ) (v : (𝓞 K)ˣ) :
    embed (Matrix.GeneralLinearGroup.scalar (Fin (d+1)) v) =
      (scalar (fun w => realUnit w v) : Arch K d) := by
  funext w
  apply Units.ext
  ext i j
  by_cases h : i=j <;> simp [embed,OMA.S_mo_417425.scalar,
    Matrix.GeneralLinearGroup.coe_scalar,Matrix.diagonal_apply,h,realUnit]

lemma criterion_arch (K : Type) [Field K] (d : ℕ) (hK : Nonempty (RealPlace K)) :
      ((∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y) ↔
       (∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
        ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v)) := by
  letI : Nonempty (RealPlace K) := hK
  constructor
  · intro h u t hu ht
    let a := detLift d u
    let y : Arch K d := scalar t⁻¹ * embed a
    have h1 : special (1 : Arch K d) := by intro w; simp
    have h2 : special y := special_root d u t ht
    have hgl : sameGL (1 : Arch K d) y := ⟨a,t⁻¹,by simpa [a,lift_det] using hu,by simp [y]⟩
    obtain ⟨g,hg,he⟩ := h 1 y h1 h2 hgl
    have hh : embed (a*g⁻¹) = (scalar t : Arch K d) := by
      have he' : scalar t⁻¹ * (embed a : Arch K d) = embed g := by simpa [y] using he
      have ht' : scalar t * (scalar t⁻¹ : Arch K d) = 1 := by
        funext w
        change Matrix.GeneralLinearGroup.scalar _ (t w) *
          Matrix.GeneralLinearGroup.scalar _ (t w)⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one]
      have hv : (scalar t : Arch K d) * embed g = embed a := by
        rw [← he', ← mul_assoc, ht', one_mul]
      rw [embed_mul', ← hv, mul_assoc]
      have hg' : (embed g * embed g⁻¹ : Arch K d) = 1 := by
        rw [← embed_mul', mul_inv_cancel]
        funext w
        simp [embed]
      rw [hg', mul_one]
    exact integral_scalar d _ _ hh
  · intro h x y hx hy hgl
    obtain ⟨u,t,hu,ht,g,hg,he⟩ := (fiber_arch K d x y hx hy).mp hgl
    obtain ⟨v,hv⟩ := h u t hu ht
    have hvp : v^(d+1) = u := by
      let w : RealPlace K := Classical.choice hK
      apply unit_inj w
      rw [map_pow, ← show t w = realUnit w v from congrFun hv w, ht w]
    let r := Matrix.GeneralLinearGroup.scalar (Fin (d+1)) v⁻¹
    have hr : embed r = (scalar t⁻¹ : Arch K d) := by
      rw [embed_scalar']
      congr 1
      funext w
      simp [hv]
    refine ⟨g * (r * detLift d u), ?_, ?_⟩
    · simp [r, hg, det_scalar, lift_det, ← inv_pow, hvp]
    · rw [he, ← hr, embed_mul', embed_mul']
      group


lemma obstruction {K : Type} [Field K] (d : ℕ) (hk : Nonempty (RealPlace K))
    (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ) (hu : positive u) (ht : Roots d u t)
    (hn : ¬ ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  have h : ¬ ∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y :=
    fun he => hn ((criterion_arch K d hk).mp he u t hu ht)
  push_neg at h
  exact h

lemma obstruction_even {K : Type} [Field K] (d : ℕ)
    (hk : Nontrivial (RealPlace K)) (hd : Even (d+1)) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  classical
  letI : Nontrivial (RealPlace K) := hk
  obtain ⟨w,z,hwz⟩ := exists_pair_ne (RealPlace K)
  let t : RealPlace K → ℝˣ := fun p => if p=w then -1 else 1
  apply obstruction d ⟨w⟩ 1 t
  · intro p
    simp
  · intro p
    simp only [map_one]
    by_cases hp : p=w
    · simp only [t,if_pos hp]
      apply Units.ext
      change (-1:ℝ)^(d+1) = 1
      rw [hd.neg_pow,one_pow]
    · simp [t,hp]
  · rintro ⟨v,hv⟩
    have hz := congrFun hv z
    simp only [t, if_neg hwz.symm] at hz
    have hv1 : v=1 := unit_inj z (by simpa using hz.symm)
    have he := congrFun hv w
    rw [hv1,map_one] at he
    have hb : (-(1 : ℝˣ)) = 1 := by simpa [t] using he
    have hh := congrArg (fun x : ℝˣ => x.val) hb
    norm_num at hh

lemma obstruction_nonpower {K : Type} [Field K] (d : ℕ) (hk : Nonempty (RealPlace K))
    (u : (𝓞 K)ˣ) (hu : positive u) (hn : ∀ v : (𝓞 K)ˣ, v^(d+1) ≠ u) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  classical
  choose t ht using fun w => root_unit (realUnit w u) (hu w) d
  apply obstruction d hk u t hu ht
  rintro ⟨v,hv⟩
  apply hn v
  let w := Classical.choice hk
  apply unit_inj w
  rw [map_pow, ← congrFun hv w, ht w]

lemma primitive_positive_unit (K : Type) [Field K] [NumberField K] (d : ℕ)
    (hk : Nontrivial (RealPlace K)) (hd : 2 < d+1) :
    ∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d+1) ≠ u := by
  classical
  letI : Nontrivial (RealPlace K) := hk
  letI : Nontrivial (InfinitePlace K) :=
    Function.Injective.nontrivial (f := (fun w : RealPlace K => w.val)) Subtype.val_injective
  have hr : 0 < NumberField.Units.rank K := by
    unfold NumberField.Units.rank
    have hh := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (InfinitePlace K))
    omega
  let B := NumberField.Units.basisUnitLattice K
  let i : Fin (NumberField.Units.rank K) := ⟨0,hr⟩
  let a := NumberField.Units.fundSystem K i
  let q := QuotientGroup.mk' (NumberField.Units.torsion K)
  let f := NumberField.Units.logEmbeddingEquiv K
  have hb : f (Additive.ofMul (q a)) = B i := by
    change NumberField.Units.logEmbeddingEquiv K _ = _
    rw [show Additive.ofMul (q a) = NumberField.Units.basisModTorsion K i from
      NumberField.Units.fundSystem_mk K i]
    rfl
  refine ⟨a^2,?_,?_⟩
  · intro w
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero (realUnit w a).ne_zero
  · intro v hv
    have h := congrArg (fun u : (𝓞 K)ˣ => B.repr (f (Additive.ofMul (q u))) i) hv
    simp only [map_pow, ofMul_pow, map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul] at h
    rw [hb] at h
    have hb' : B.repr (B i) i = 1 := by simp
    rw [hb'] at h
    norm_num at h
    have hh : (↑d + 1 : ℤ) ∣ 2 := ⟨_,by simpa using h.symm⟩
    have hle := Int.le_of_dvd (by norm_num : (0:ℤ)<2) hh
    omega



end OMA.S_mo_417425

open OMA.S_mo_417425

theorem OMA.solution : type_of% @OMA.S_mo_417425.main := by
  intro K _ _ d
  refine ⟨normalize_arch K d, fiber_arch K d, criterion_arch K d, ?_, ?_⟩
  · intro hk he
    exact obstruction_even d hk he
  · intro hk hd
    obtain ⟨u, hu, hnp⟩ := primitive_positive_unit K d hk hd
    letI : Nontrivial (RealPlace K) := hk
    exact ⟨⟨u,hu,hnp⟩, obstruction_nonpower d (inferInstance : Nonempty (RealPlace K)) u hu hnp⟩
