import OMAStatements.S_mo_352243

/-!
# Uniform simplex interpolation and a nontriangulable singular image
Credit: @KirAnRumyantsev1
Source: https://mathoverflow.net/questions/352243
The first part formalizes vertex interpolation from the discussion. In the
second part, our continuous interval map traces infinitely many slopes.
Puncturing a finite polyhedron at one point gives a finite union of convex
pieces, on each of which the continuous integer-valued slope label is constant.
-/

namespace OMA.S_mo_352243

open Set Metric Filter
open scoped BigOperators unitInterval Topology

open Set Metric
open scoped BigOperators
lemma int_single {m : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (v : Fin m → E) (i : Fin m) :
    interpolate v (Pi.single i 1) = v i := by
  unfold interpolate
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma convex_on {m : ℕ} (s : Finset (Fin m)) : Convex ℝ (simplexOn s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  change a * x i + b * y i = 0
  simp [hx.2 i hi, hy.2 i hi]

lemma asLin {m : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (v : Fin m → E) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] E, (L : _ → _) = interpolate v := by
  refine ⟨⟨⟨interpolate v, ?_⟩, ?_⟩, rfl⟩
  · intro x y
    simp [interpolate, add_smul, Finset.sum_add_distrib]
  · intro r x
    simp [interpolate, mul_smul, Finset.smul_sum]

lemma image_on {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → E) (s : Finset (Fin m)) :
    interpolate v '' simplexOn s = convexHull ℝ (v '' (s : Set (Fin m))) := by
  classical
  obtain ⟨L,hL⟩ := asLin v
  apply Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    have hs : ∑ i ∈ s, x i = 1 := by rw [Finset.sum_subset (Finset.subset_univ _)]; exact hx.1.2
                                             ; intro i _ hi; exact hx.2 i hi
    have hc := (convex_convexHull ℝ (v '' (s : Set (Fin m)))).sum_mem
      (fun i _ => hx.1.1 i) hs (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
    change ∑ i, x i • v i ∈ _
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hx.2 i hi])]
    exact hc
  · apply convexHull_min
    · rintro z ⟨i,hi,rfl⟩
      refine ⟨Pi.single i 1, ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩, int_single v i⟩
      have hj' : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [hj']
    · rw [← hL]
      exact (convex_on s).linear_image L


lemma weighted352 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] (a : ι → ℝ) (w : ι → E)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) {ε : ℝ}
    (hw : ∀ i, a i ≠ 0 → ‖w i‖ ≤ ε) :
    ‖∑ i, a i • w i‖ ≤ ε := by
  calc
    _ ≤ ∑ i, ‖a i • w i‖ := norm_sum_le _ _
    _ ≤ ∑ i, a i * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : a i = 0
      · simp [h]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i)]
        exact mul_le_mul_of_nonneg_left (hw i h) (ha i)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]


lemma inte_cont {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Fin m → E) :
    Continuous (interpolate v) := by
  unfold interpolate
  fun_prop

lemma approx352 : 
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {d : ℕ} (D : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → E)
      (U : Set E) (ε : ℝ), IsCompact D → IsOpen U → 0 < ε →
      ContinuousOn f D → MapsTo f D U →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {m : ℕ} (v : Fin m → (Fin d → ℝ)) (F : Finset (Finset (Fin m))),
        let S := ⋃ s ∈ F, simplexOn s
        MapsTo (interpolate v) S D →
        (∀ s ∈ F, ∀ x ∈ simplexOn s, ∀ i ∈ s, dist (v i) (interpolate v x) < δ) →
        Continuous (interpolate (f ∘ v)) ∧
        (interpolate (f ∘ v) '' S =
          ⋃ s ∈ F, convexHull ℝ ((f ∘ v) '' (s : Set (Fin m)))) ∧
        ContinuousOn (deform f v) (Icc (0 : ℝ) 1 ×ˢ S) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S,
          dist (deform f v p) (f (interpolate v p.2)) < ε ∧ deform f v p ∈ U) ∧
        (∀ x, f (interpolate v x) = interpolate (f ∘ v) x →
          ∀ t : ℝ, deform f v (t, x) = f (interpolate v x)) := by
  intro E _ _ d D f U ε hc ho hε hf hmaps
  obtain ⟨r,hr,hU⟩ := (hc.image_of_continuousOn hf).exists_thickening_subset_open ho (Set.image_subset_iff.mpr hmaps)
  let q := min ε r / 2
  have hq : 0 < q := div_pos (lt_min hε hr) (by norm_num)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf) q hq
  refine ⟨δ,hδ,?_⟩
  intro m v F
  dsimp only
  intro hD hmesh
  let S := ⋃ s ∈ F, simplexOn s
  have hi := inte_cont (f ∘ v)
  have hov : ContinuousOn (f ∘ interpolate v) S := hf.comp (inte_cont v).continuousOn hD
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · simp only [image_iUnion, image_on]
  · unfold deform
    have h1 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (interpolate v p.2))
        (Icc (0:ℝ) 1 ×ˢ S) := hov.comp continuous_snd.continuousOn (fun _ h => h.2)
    have h2 := (hi.comp continuous_snd).continuousOn (s := Icc (0:ℝ) 1 ×ˢ S)
    exact (((continuous_const.sub continuous_fst).continuousOn.smul h1).add
      (continuous_fst.continuousOn.smul h2))
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
    have hv (i : Fin m) (his : i ∈ s) : v i ∈ D := by
      rw [← int_single v i]
      refine hD (mem_iUnion₂.mpr ⟨s,hs,single_mem_stdSimplex ℝ i, fun j hj => ?_⟩)
      have hji : j ≠ i := fun h => hj (h.symm ▸ his)
      simp [hji]
    let y := f (interpolate v x)
    have hxy : ‖interpolate (f ∘ v) x - y‖ ≤ q := by
      calc
        _ = ‖∑ i, x i • (f (v i) - y)‖ := by
          rw [show (∑ i, x i • (f (v i) - y)) = interpolate (f ∘ v) x - y by
            simp [interpolate, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hxs.1.2]]
        _ ≤ q := weighted352 x _ hxs.1.1 hxs.1.2 (fun i hxi => by
          have his : i ∈ s := by by_contra h; exact hxi (hxs.2 i h)
          rw [← dist_eq_norm]
          exact (hd _ (hv i his) _ (hD hx) (hmesh s hs x hxs i his)).le)
    have hdist : dist (deform f v (t,x)) y ≤ q := by
      rw [dist_eq_norm, show deform f v (t,x) - y = t • (interpolate (f ∘ v) x - y) by
        simp [deform,y,sub_smul,smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2 |>.trans hxy
    refine ⟨hdist.trans_lt ?_, hU ?_⟩
    · dsimp [q]
      linarith [min_le_left ε r]
    · apply Metric.mem_thickening_iff.mpr
      refine ⟨y, ⟨interpolate v x, hD hx, rfl⟩, hdist.trans_lt ?_⟩
      dsimp [q]
      linarith [min_le_right ε r]
  · intro x hx t
    unfold deform
    dsimp
    rw [← hx, ← add_smul, sub_add_cancel, one_smul]


noncomputable section
def sx (t : ℝ) : ℝ := t * Real.sin (t⁻¹ * Real.pi)^2
def sy (t : ℝ) : ℝ := sx t / ((⌊t⁻¹⌋₊ : ℝ)+1)
lemma sx_bound (t : ℝ) : ‖sx t‖ ≤ ‖t‖ := by
  rw [sx, norm_mul, norm_pow]
  apply mul_le_of_le_one_right (norm_nonneg _) 
  exact pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (t⁻¹ * Real.pi))
lemma sy_bound (t : ℝ) : ‖sy t‖ ≤ ‖sx t‖ := by
  simp only [sy, norm_div, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (⌊t⁻¹⌋₊ : ℝ)+1)]
  apply div_le_self (abs_nonneg _)
  have h : (0 : ℝ) ≤ (⌊t⁻¹⌋₊ : ℝ) := by positivity
  linarith
lemma sx_cont : Continuous sx := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have hv : Tendsto (fun r : ℝ => ‖r‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.norm.continuousAt (x:= (0:ℝ))).tendsto
    have h := squeeze_zero_norm (fun r => sx_bound r) hv
    simpa [ContinuousAt, sx] using h
  · unfold sx
    exact continuousAt_id.mul ((Real.continuous_sin.continuousAt.comp ((continuousAt_inv₀ ht).mul continuousAt_const)).pow 2)
lemma sy_cont_pos : ContinuousOn sy (Ici 0) := by
  intro t ht
  by_cases hz : sx t = 0
  · have hv : Tendsto (fun r : ℝ => ‖sx r‖) (𝓝 t) (𝓝 0) := by
      simpa [hz] using (sx_cont.norm.continuousAt (x:=t)).tendsto
    have h := squeeze_zero_norm (fun r => sy_bound r) hv
    exact (show ContinuousAt sy t from by simpa [ContinuousAt,sy,hz] using h).continuousWithinAt
  · have ht' : 0 < t := lt_of_le_of_ne ht (by intro h; exact hz (by simp [sx,←h]))
    let n := ⌊t⁻¹⌋₊
    have h1 : (n : ℝ) < t⁻¹ := by
      refine lt_of_le_of_ne (Nat.floor_le (inv_nonneg.mpr ht)) ?_
      intro he
      apply hz
      rw [sx, ← he]
      simp [Real.sin_nat_mul_pi]
    have h2 : t⁻¹ < (n : ℝ)+1 := Nat.lt_floor_add_one _
    have E : ∀ᶠ x in 𝓝 t, ⌊x⁻¹⌋₊ = n := by
      have hh := (continuousAt_inv₀ ht'.ne').preimage_mem_nhds (Ioo_mem_nhds h1 h2)
      filter_upwards [hh] with x hx
      exact (Nat.floor_eq_iff (show 0 ≤ x⁻¹ from (Nat.cast_nonneg n).trans hx.1.le)).mpr ⟨hx.1.le,hx.2⟩
    have hc : ContinuousAt (fun x => sx x / ((n : ℝ)+1)) t :=
      sx_cont.continuousAt.div_const _
    have he : sy =ᶠ[𝓝 t] (fun x => sx x / ((n : ℝ)+1)) := E.mono (by intro x hx; simp [sy,hx])
    exact (hc.congr he.symm).continuousWithinAt


open scoped unitInterval
def starPath : C(unitInterval, ℝ × ℝ) where
  toFun t := (sx (2 * t.val / 3), sy (2 * t.val / 3))
  continuous_toFun := by
    have hc : Continuous (fun t : unitInterval => 2 * t.val / 3) := (continuous_const.mul continuous_subtype_val).div_const _
    refine (sx_cont.comp hc).prodMk ?_
    rw [← continuousOn_univ]
    exact sy_cont_pos.comp hc.continuousOn (fun t _ => by
      change 0 ≤ 2 * t.val / 3
      have h := t.property.1
      positivity)
def rayLabel (p : ℝ × ℝ) : ℝ := p.1 / p.2 - 1
lemma star0 : starPath 0 = 0 := by
  simp [starPath,sx,sy]
lemma star_label {t : unitInterval} (ht : starPath t ≠ 0) :
    (starPath t).2 ≠ 0 ∧ rayLabel (starPath t) = (⌊(2 * t.val / 3 : ℝ)⁻¹⌋₊ : ℝ) := by
  let u : ℝ := 2 * t.val / 3
  let b : ℝ := (⌊u⁻¹⌋₊ : ℝ)+1
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hx : sx u ≠ 0 := by
    intro hh
    apply ht
    change (sx u, sy u) = (0,0)
    simp [sy,hh]
  refine ⟨div_ne_zero hx hb, ?_⟩
  change sx u / (sx u / b) - 1 = _
  rw [div_div_cancel₀ hx]
  exact add_sub_cancel_right _ _
lemma star_small : range starPath ⊆ Metric.ball (starPath 0) 2 := by
  rintro _ ⟨t,rfl⟩
  rw [star0,Metric.mem_ball,dist_zero_right,Prod.norm_def]
  apply max_lt
  · refine (sx_bound _).trans_lt ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by have h := t.2.1; positivity)]
    have h := t.2.2
    linarith
  · exact (sy_bound _).trans_lt ((sx_bound _).trans_lt (by
      rw [Real.norm_eq_abs,abs_of_nonneg (by have h := t.2.1; positivity)]
      have h := t.2.2
      linarith))
lemma root_nonzero (n : ℕ) : sx (((n : ℝ)+3/2)⁻¹) ≠ 0 := by
  have hn : 0 < (n : ℝ)+3/2 := by positivity
  unfold sx
  rw [inv_inv]
  refine mul_ne_zero (inv_ne_zero hn.ne') (pow_ne_zero _ ?_)
  intro h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
  have he : (n : ℝ)+3/2 = (k : ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    first | exact hk | exact hk.symm
  have he' : (2 : ℤ) * n + 3 = 2 * k := by exact_mod_cast (show (2:ℝ) * n + 3 = 2 * k by linarith)
  omega

def sampleStar (n : ℕ) : unitInterval :=
  ⟨3 / (2 * ((n : ℝ) + 3/2)), by
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity)).mpr
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith⟩
lemma sample_coord (n : ℕ) :
    2 * (sampleStar n).val / 3 = ((n : ℝ) + 3/2)⁻¹ := by
  have hn : (n : ℝ) + 3/2 ≠ 0 := by positivity
  show 2 * (3 / (2 * ((n : ℝ) + 3/2))) / 3 = _
  field_simp

lemma sample_nz (n : ℕ) : starPath (sampleStar n) ≠ 0 := by
  intro h
  have hh : sx (2 * (sampleStar n).val / 3) = 0 := congrArg Prod.fst h
  rw [sample_coord] at hh
  exact root_nonzero n hh

lemma sample_label (n : ℕ) : rayLabel (starPath (sampleStar n)) = (n : ℝ)+1 := by
  rw [(star_label (sample_nz n)).2, sample_coord, inv_inv]
  have h : ⌊(n : ℝ)+3/2⌋₊ = n+1 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> linarith
  rw [h]
  push_cast
  rfl

lemma puncture352 {m : ℕ} (T : Set (Fin m → ℝ)) (p : Fin m → ℝ) :
    T \ {p} = (⋃ i : Fin m, T ∩ { x | x i < p i }) ∪
      (⋃ i : Fin m, T ∩ { x | p i < x i }) := by
  ext x
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hx,hne⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ p i := by
      by_contra! h
      exact hne (funext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl ⟨i,hx,h⟩
    · exact Or.inr ⟨i,hx,h⟩
  · rintro (⟨i,hx,h⟩ | ⟨i,hx,h⟩)
    · exact ⟨hx, fun he => h.ne (congrFun he i)⟩
    · exact ⟨hx, fun he => h.ne (congrFun he.symm i)⟩

lemma natimage_subsingleton {s : Set ℝ} (h : IsPreconnected s)
    (hs : s ⊆ range (fun n : ℕ => (n : ℝ))) : s.Subsingleton := by
  have ho := isPreconnected_iff_ordConnected.mp h
  suffices H : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → a = b by
    intro a ha b hb
    rcases le_total a b with hl | hl
    · exact H a ha b hb hl
    · exact (H b hb a ha hl).symm
  intro a ha b hb hab
  by_contra hne
  obtain ⟨i,rfl⟩ := hs ha
  obtain ⟨j,rfl⟩ := hs hb
  have hlt : (i : ℝ) < (j : ℝ) := lt_of_le_of_ne hab hne
  have hij : i < j := by exact_mod_cast hlt
  have hm : (i : ℝ)+1/2 ∈ s := ho.out ha hb ⟨by linarith, by
    have hh : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith⟩
  obtain ⟨k,hk⟩ := hs hm
  have hh : (2 : ℤ) * k = 2 * i + 1 := by
    exact_mod_cast (show (2:ℝ) * k = 2*i+1 by linarith)
  omega

lemma poly_finite_label {m : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (hK : K.faces.Finite) (p : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hg : ContinuousOn g (K.space \ {p}))
    (hn : MapsTo g (K.space \ {p}) (range (fun n : ℕ => (n:ℝ)))) :
    (g '' (K.space \ {p})).Finite := by
  classical
  let _ : Fintype K.faces := hK.fintype
  let W : K.faces × Fin m × Bool → Set (Fin m → ℝ) := fun i =>
    convexHull ℝ (i.1.val : Set (Fin m → ℝ)) ∩
      {x | if i.2.2 then x i.2.1 < p i.2.1 else p i.2.1 < x i.2.1}
  have hW : ∀ i, W i ⊆ K.space \ {p} := by
    intro ⟨F,i,b⟩ x ⟨hx,hxp⟩
    refine ⟨?_,?_⟩
    · exact mem_iUnion₂.mpr ⟨F.val,F.property,hx⟩
    · intro he
      have hh : x = p := he
      subst x
      cases b <;> simp at hxp
  have hconv : ∀ i, Convex ℝ (W i) := by
    rintro ⟨F,i,b⟩
    apply (convex_convexHull ℝ _).inter
    cases b
    · change Convex ℝ ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Ioi (p i))
      exact (convex_Ioi (p i)).linear_preimage _
    · change Convex ℝ ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Iio (p i))
      exact (convex_Iio (p i)).linear_preimage _
  have hu : K.space \ {p} = ⋃ i, W i := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxp⟩
      obtain ⟨F,hF,hxc⟩ := mem_iUnion₂.mp hx
      have hx2 : x ∈ convexHull ℝ (F : Set (Fin m → ℝ)) \ {p} := ⟨hxc,hxp⟩
      rw [puncture352] at hx2
      rcases hx2 with h | h
      · obtain ⟨i,hi,hit⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨(⟨F,hF⟩,i,true),hi,hit⟩
      · obtain ⟨i,hi,hit⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨(⟨F,hF⟩,i,false),hi,hit⟩
    · exact iUnion_subset hW
  rw [hu, image_iUnion]
  apply finite_iUnion
  intro i
  apply Set.Subsingleton.finite
  apply natimage_subsingleton ((hconv i).isPreconnected.image g (hg.mono (hW i)))
  rintro z ⟨x,hx,rfl⟩
  exact hn (hW i hx)


lemma star_not_poly : ¬ IsFinitePolyhedron (range starPath) := by
  classical
  rintro ⟨m,K,hK,⟨h⟩⟩
  let zeroS : range starPath := ⟨0,⟨0,star0⟩⟩
  let p : Fin m → ℝ := (h zeroS).val
  let A := K.space \ {p}
  let g : (Fin m → ℝ) → ℝ := fun x => if hx : x ∈ K.space then
    rayLabel (h.symm ⟨x,hx⟩).val else 0
  have liftA : Continuous (fun x : A => h.symm ⟨x.val,x.property.1⟩) :=
    h.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have g_eq (x : A) : g x.val = rayLabel (h.symm ⟨x.val,x.property.1⟩).val := by
    exact dif_pos x.property.1
  have hx0 (x : A) : (h.symm ⟨x.val,x.property.1⟩).val ≠ 0 := by
    intro he
    have hsub : h.symm ⟨x.val,x.property.1⟩ = zeroS := Subtype.ext he
    have heq := congrArg (fun y : range starPath => (h y).val) hsub
    simp only [Homeomorph.apply_symm_apply] at heq
    exact x.property.2 heq
  have hy (x : A) : (h.symm ⟨x.val,x.property.1⟩).val.2 ≠ 0 := by
    obtain ⟨t,ht⟩ := (h.symm ⟨x.val,x.property.1⟩).property
    have ht' : starPath t ≠ 0 := ht ▸ hx0 x
    rw [← ht]
    exact (star_label ht').1
  have hg : ContinuousOn g A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Continuous (fun x : A => (h.symm ⟨x.val,x.property.1⟩).val) :=
      continuous_subtype_val.comp liftA
    have hc : Continuous (fun x : A => rayLabel (h.symm ⟨x.val,x.property.1⟩).val) :=
      ((continuous_fst.comp he).div (continuous_snd.comp he) hy).sub continuous_const
    change Continuous (fun x : A => g x.val)
    rw [funext g_eq]
    exact hc
  have hn : MapsTo g A (range (fun n : ℕ => (n:ℝ))) := by
    intro x hx
    let x' : A := ⟨x,hx⟩
    have he := g_eq x'
    obtain ⟨t,ht⟩ := (h.symm ⟨x,hx.1⟩).property
    have ht' : starPath t ≠ 0 := fun hz => hx0 x' (ht.symm.trans hz)
    change g x = rayLabel (h.symm ⟨x,hx.1⟩).val at he
    rw [he, ← ht]
    exact ⟨_, (star_label ht').2.symm⟩
  have hf := poly_finite_label K hK p g hg hn
  have hinf : (range (fun n : ℕ => (n:ℝ)+1)).Infinite :=
    infinite_range_of_injective (fun a b h => by exact_mod_cast add_right_cancel h)
  apply hinf.not_finite
  apply hf.subset
  rintro r ⟨i,rfl⟩
  let y : range starPath := ⟨starPath (sampleStar i),mem_range_self _⟩
  let z := h y
  have hz : z.val ∈ A := by
    refine ⟨z.property,?_⟩
    intro he
    have hze : z = h zeroS := Subtype.ext he
    have hye : y = zeroS := h.injective hze
    exact sample_nz i (congrArg Subtype.val hye)
  refine ⟨z.val,hz,?_⟩
  have he := g_eq ⟨z.val,hz⟩
  change g z.val = rayLabel (h.symm z).val at he
  rw [he, h.symm_apply_apply]
  exact sample_label i

lemma star_main :
    ∃ curve : C(unitInterval, ℝ × ℝ), curve 0 ≠ curve 1 ∧
      range curve ⊆ Metric.ball (curve 0) 2 ∪ Metric.ball (curve 1) 2 ∧ ¬ IsFinitePolyhedron (range curve) := by
  refine ⟨starPath, ?_, star_small.trans subset_union_left, star_not_poly⟩
  rw [star0, ne_comm]
  have h : sampleStar 0 = 1 := by
    apply Subtype.ext
    norm_num [sampleStar]
  simpa only [h] using sample_nz 0


end
end OMA.S_mo_352243

open OMA.S_mo_352243 in
theorem OMA.solution : type_of% @OMA.S_mo_352243.main := ⟨approx352, star_main⟩
