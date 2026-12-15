import OMAStatements.S_mo_479909
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-!
# Spanning smooth closed curves by flat immersions (MathOverflow 479909)
Credit: @KirAnRumyantsev1
Source: https://mathoverflow.net/questions/479909
The parallel-ruling observation also appears in the Left to Solve note by @alecdibble.
We give an independent Lean construction using Hausdorff dimension for the
two-parameter cone of tangent multiples and explicit local translation charts.
The surface is noncompact, as permitted by the question. In addition to
the analytic target, the same construction applies to smooth curves.
-/
open scoped Manifold Topology
open Set Filter MeasureTheory
noncomputable section
namespace Cyl479
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev H := EuclideanHalfSpace 2
abbrev C := AddCircle (1 : ℝ)
abbrev R : Type := ↥(Ici (0 : ℝ))
abbrev S := R × C

def splitH : H ≃ₜ R × ℝ where
  toFun x := (⟨x.val 0, x.property⟩, x.val 1)
  invFun x := ⟨WithLp.toLp 2 ![x.1.val,x.2], x.1.property⟩
  left_inv x := by
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i <;> rfl
  right_inv x := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd

def q (x : H) : S := ((splitH x).1, ((splitH x).2 : C))

lemma qLocal : IsLocalHomeomorph q := by
  intro x
  obtain ⟨e, he, h⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) (splitH x).2
  refine ⟨splitH.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl R).prod e), ⟨trivial, trivial, he⟩, ?_⟩
  funext y
  exact Prod.ext rfl (congrFun h (splitH y).2)

lemma qSurj : Function.Surjective q := by
  rintro ⟨r,z⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨splitH.symm (r,t), rfl⟩

def L (p : S) := qLocal.localInverseAt (qSurj p).choose
lemma symmL (p : S) : (L p).symm.toFun = q := qLocal.localInverseAt_symm _
lemma memL (p : S) : p ∈ (L p).source := by
  have h := qLocal.apply_self_mem_localInverseAt_source (x := (qSurj p).choose)
  rw [(qSurj p).choose_spec] at h
  exact h
local instance cylCharts : ChartedSpace H S where
  atlas := range L
  chartAt := L
  mem_chart_source := memL
  chart_mem_atlas p := mem_range_self p
lemma qL {p y : S} (hy : y ∈ (L p).source) : q (L p y) = y := by
  have h := (L p).left_inv hy
  change (L p).symm.toFun (L p y) = y at h
  rw [symmL] at h
  exact h

lemma Lq {p : S} {x : H} (hx : x ∈ (L p).target) : L p (q x) = x := by
  rw [← symmL p]
  exact (L p).right_inv hx

def tr (d : E 2) (hd : d 0 = 0) (z : H) : H :=
  ⟨z.val + d, by change 0 ≤ z.val 0 + d 0; rw [hd, add_zero]; exact z.property⟩

lemma atlasSmooth : IsManifold (𝓡∂ 2) ⊤ S := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨p',rfl⟩ x hx
  let I := 𝓡∂ 2
  let z := I.symm x
  have hs : q z ∈ (L p').source := by
    have hh : (L p).symm.toFun z ∈ (L p').source := hx.1.2
    rwa [symmL] at hh
  let w := L p' (q z)
  have he : q w = q z := qL hs
  let d : E 2 := w.val - z.val
  have h0 : d 0 = 0 := sub_eq_zero.mpr (congrArg (fun y : S => y.1.val) he)
  have h1 : (d 1 : C) = 0 := by
    change ((w.val 1 - z.val 1 : ℝ) : C) = 0
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrArg Prod.snd he
  have hcont : Continuous (fun t => tr d h0 (I.symm t)) :=
    ((continuous_subtype_val.comp I.continuous_symm).add continuous_const).subtype_mk _
  have hw : tr d h0 (I.symm x) ∈ (L p').target := by
    have hew : tr d h0 (I.symm x) = w := by
      apply EuclideanHalfSpace.ext
      exact add_sub_cancel _ _
    rw [hew]
    exact (L p').map_source hs
  apply ((contDiff_id.add contDiff_const : ContDiff ℝ ⊤ (fun t : E 2 => t + d)).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.preimage_mem_nhds ((L p').open_target.mem_nhds hw))] with t ht ht'
  let u := I.symm t
  have heq : q (tr d h0 u) = q u := by
    apply Prod.ext
    · apply Subtype.ext
      change u.val 0 + d 0 = u.val 0
      rw [h0, add_zero]
    · change ((u.val 1 + d 1 : ℝ) : C) = (u.val 1 : C)
      rw [AddCircle.coe_add, h1, add_zero]
  change I (L p' ((L p).symm.toFun u)) = t + d
  rw [symmL, ← heq, Lq (p:=p') ht']
  exact congrArg (· + d) (I.right_inv ht.2)
open scoped ContDiff

abbrev I := 𝓡∂ 2
abbrev U := Set.range I
abbrev B := I.boundary S
lemma boundary_iff (p : S) : p ∈ B ↔ 0 = p.1.val := by
  change I (L p p) ∈ frontier (range I) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (L p p).val 0 ↔ _
  rw [show (L p p).val 0 = p.1.val from congrArg (fun y : S => y.1.val) (qL (memL p))]

def bEquiv : B ≃ₜ C where
  toFun x := x.val.2
  invFun z := ⟨(⟨0,mem_Ici.mpr le_rfl⟩,z), (boundary_iff _).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact Subtype.ext ((boundary_iff _).mp x.property)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    have h : Continuous (fun z : C => ((⟨0,mem_Ici.mpr le_rfl⟩ : R),z)) := by fun_prop
    exact h.subtype_mk (fun z => (boundary_iff _).mpr rfl)

variable {γ : ℝ → E 3}
lemma liftCont (hp : Function.Periodic γ 1) (hc : Continuous γ) :
    Continuous (hp.lift : C → E 3) := by
  apply ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap QuotientAddGroup.mk_surjective).continuous_iff.mpr
  exact hc

def circHomeo (hp : Function.Periodic γ 1) (hc : Continuous γ)
    (hi : InjOn γ (Ico 0 1)) : C ≃ₜ Set.range γ := by
  let g : C → Set.range γ := fun z => ⟨hp.lift z, by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact mem_range_self t⟩
  have hb : Function.Bijective g := by
    constructor
    · intro z w h
      obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico z
      obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico w
      exact congrArg (fun r : ℝ => (r : C)) (hi ht hs (congrArg Subtype.val h))
    · rintro ⟨v,t,rfl⟩
      exact ⟨(t:C),rfl⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb)
  exact (liftCont hp hc).subtype_mk _

def surface (hp : Function.Periodic γ 1) (v : E 3) (y : S) :=
  hp.lift y.2 + y.1.val • v

lemma boundaryMap (hp : Function.Periodic γ 1) (hc : Continuous γ)
    (hi : InjOn γ (Ico 0 1)) (v : E 3) :
    ∃ e : B ≃ₜ Set.range γ, ∀ x : B, surface hp v x.val = (e x).val := by
  refine ⟨bEquiv.trans (circHomeo hp hc hi), fun x => ?_⟩
  change hp.lift x.val.2 + x.val.1.val • v = hp.lift x.val.2
  rw [← (boundary_iff _).mp x.property, zero_smul, add_zero]

def G (γ : ℝ → E 3) (v : E 3) (x : E 2) := γ (x 1) + x 0 • v
lemma chartEq (hp : Function.Periodic γ 1) (v : E 3) (p : S) :
    EqOn (surface hp v ∘ (extChartAt I p).symm) (G γ v) U := by
  intro x hx
  change surface hp v ((L p).symm.toFun (I.symm x)) = G γ v x
  rw [symmL]
  change G γ v (I (I.symm x)) = G γ v x
  rw [I.right_inv hx]

def pr (i : Fin 2) : E 2 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma surfaceSmooth {n : ℕ∞ω} (hp : Function.Periodic γ 1)
    (hg : ContDiff ℝ n γ) (v : E 3) :
    ContMDiff I 𝓘(ℝ, E 3) n (surface hp v) := by
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨(((liftCont hp hg.continuous).comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).continuousAt, ?_⟩
  have h : ContDiff ℝ n (G γ v) :=
    (hg.comp (pr 1).contDiff).add ((pr 0).contDiff.smul contDiff_const)
  apply (h.contDiffOn.congr (chartEq hp v p))
  exact mem_range_self _
lemma goodDir (hg : ContDiff ℝ 2 γ) :
    ∃ v : E 3, ∀ t r : ℝ, r • deriv γ t ≠ v := by
  let F : ℝ × ℝ → E 3 := fun x => x.2 • deriv γ x.1
  have hf : ContDiff ℝ 1 F := contDiff_snd.smul (hg.deriv'.comp contDiff_fst)
  have he := hf.dimH_range_le
  have hlt : dimH (range F) < (Module.finrank ℝ (E 3) : ENNReal) := by
    refine lt_of_le_of_lt he ?_
    norm_num [E, Module.finrank_prod]
  obtain ⟨v,hv⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
  exact ⟨v, fun t r h => hv ⟨(t,r),h⟩⟩

def D (γ : ℝ → E 3) (v : E 3) (x : E 2) : E 2 →L[ℝ] E 3 :=
  (pr 1).smulRight (deriv γ (x 1)) + (pr 0).smulRight v

lemma diffG (hg : ContDiff ℝ 2 γ) (v : E 3) (x : E 2) :
    HasFDerivAt (G γ v) (D γ v x) x := by
  have h := (hg.differentiable (by decide) (pr 1 x)).hasDerivAt.hasFDerivAt.comp x
    (pr 1).hasFDerivAt
  exact h.add ((pr 0).hasFDerivAt.smul_const v)

def DD (γ : ℝ → E 3) (x : E 2) : E 2 →L[ℝ] E 2 →L[ℝ] E 3 :=
  (ContinuousLinearMap.smulRightL ℝ (E 2) (E 3) (pr 1)).comp
    ((pr 1).smulRight (deriv (deriv γ) (x 1)))

lemma diffD (hg : ContDiff ℝ 2 γ) (v : E 3) (x : E 2) :
    HasFDerivAt (D γ v) (DD γ x) x := by
  have h := (hg.differentiable_deriv_two (pr 1 x)).hasDerivAt.hasFDerivAt.comp x
    (pr 1).hasFDerivAt
  exact ((ContinuousLinearMap.smulRightL ℝ (E 2) (E 3) (pr 1)).hasFDerivAt.comp x h).add_const
    ((pr 0).smulRight v)
lemma rank (reg : ∀ t, deriv γ t ≠ 0) {v : E 3}
    (hv : ∀ t r : ℝ, r • deriv γ t ≠ v) (x : E 2) :
    Function.Injective (D γ v x) := by
  have hk : ∀ y, D γ v x y = 0 → y = 0 := by
    intro y hy
    change y 1 • deriv γ (x 1) + y 0 • v = 0 at hy
    have h0 : y 0 = 0 := by
      by_contra hn
      apply hv (x 1) (-(y 0)⁻¹ * y 1)
      rw [mul_smul, eq_neg_of_add_eq_zero_left hy, neg_smul, smul_neg,
        neg_neg, inv_smul_smul₀ hn]
    rw [h0, zero_smul, add_zero] at hy
    have h1 := (smul_eq_zero.mp hy).resolve_right (reg _)
    ext i
    fin_cases i
    · exact h0
    · exact h1
  intro a b hab
  exact sub_eq_zero.mp (hk _ (by rw [map_sub, hab, sub_self]))

lemma firstWithin (hg : ContDiff ℝ 2 γ) (v : E 3) {f : E 2 → E 3}
    (he : EqOn f (G γ v) U) : EqOn (fderivWithin ℝ f U) (D γ v) U := by
  intro x hx
  exact (((diffG hg v x).hasFDerivWithinAt).congr he (he hx)).fderivWithin (I.uniqueDiffOn _ hx)

lemma secondWithin (hg : ContDiff ℝ 2 γ) (v : E 3) {f : E 2 → E 3}
    (he : EqOn f (G γ v) U) (x : E 2) (hx : x ∈ U) :
    fderivWithin ℝ (fderivWithin ℝ f U) U x = DD γ x := by
  have h := firstWithin hg v he
  exact (((diffD hg v x).hasFDerivWithinAt).congr h (h hx)).fderivWithin (I.uniqueDiffOn _ hx)

lemma ruled (x : E 2) (y : E 2) :
    DD γ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y = 0 := by
  change y 1 • ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1) • deriv (deriv γ) (x 1)) = 0
  simp
def Flat (n : ℕ∞ω) (f : S → E 3) : Prop :=
  ContMDiff I 𝓘(ℝ, E 3) n f ∧
    ∀ p : S,
      let chart := extChartAt I p
      let h : E 2 → E 3 := f ∘ chart.symm
      let D := fderivWithin ℝ h U
      let L := D (chart p)
      let H := fderivWithin ℝ D U (chart p)
      Function.Injective L ∧
        ∀ ν : E 3, (∀ v : E 2, inner ℝ ν (L v) = 0) →
          let u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          let v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
          inner ℝ ν (H u u) * inner ℝ ν (H v v) =
            inner ℝ ν (H u v) * inner ℝ ν (H v u)

lemma result {n : ℕ∞ω} (hn : 2 ≤ n) (hg : ContDiff ℝ n γ)
    (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) (reg : ∀ t, deriv γ t ≠ 0) :
    ∃ f : S → E 3, Flat n f ∧ ∃ e : B ≃ₜ Set.range γ, ∀ x : B, f x.val = (e x).val := by
  have hg2 := hg.of_le hn
  obtain ⟨v,hv⟩ := goodDir hg2
  refine ⟨surface hp v, ⟨surfaceSmooth hp hg v, ?_⟩, boundaryMap hp hg.continuous hi v⟩
  intro p
  dsimp only
  have hx : extChartAt I p p ∈ U := mem_range_self _
  have eq := chartEq hp v p
  constructor
  · rw [firstWithin hg2 v eq hx]
    exact rank reg hv _
  · intro ν _
    rw [secondWithin hg2 v eq _ hx, ruled, ruled, inner_zero_right,
      zero_mul, zero_mul]

theorem smooth (hg : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) (reg : ∀ t, deriv γ t ≠ 0) :
    ∃ f : S → E 3, Flat ∞ f ∧ ∃ e : B ≃ₜ Set.range γ, ∀ x : B, f x.val = (e x).val :=
  result (by decide) hg hp hi reg

end Cyl479

open Cyl479 in
theorem OMA.solution : type_of% @OMA.S_mo_479909.main := by
  intro γ hg hp hi reg
  exact ⟨S, inferInstance, cylCharts, inferInstance, inferInstance, qSurj.connectedSpace qLocal.continuous,
    atlasSmooth, result le_top hg hp hi reg⟩

end
