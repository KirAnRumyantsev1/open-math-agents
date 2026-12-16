import OMAStatements.S_mo_62998

namespace OMA.S_mo_62998
open scoped Manifold ContDiff
noncomputable instance : LieGroup (𝓘(ℝ, PUnit)) ∞ PUnit where
  contMDiff_mul := by
    have H : (fun p : PUnit × PUnit => p.1 * p.2) = fun _ => PUnit.unit := by
      funext p
      exact Subsingleton.elim _ _
    rw [H]
    exact contMDiff_const
  contMDiff_inv := by
    have H : (fun p : PUnit => p⁻¹) = fun _ => PUnit.unit := by
      funext p
      exact Subsingleton.elim _ _
    rw [H]
    exact contMDiff_const
theorem pilot : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro hh
  obtain ⟨α, ha, hc, hu⟩ := hh PUnit PUnit 0 (by simp) (by intro u hu; change (u : PUnit) ≠ (0 : PUnit) at hu; exact False.elim (hu (@Subsingleton.elim PUnit inferInstance u 0))) (by simp)
  have hz : α = 0 := by
    funext x
    ext v
    simpa using ha x v
  subst α
  have hchart (k : ℕ) (p : PUnit) : inChart (0 : Form PUnit PUnit k) p = fun _ => 0 := by
    funext y
    ext v
    rfl
  have he : Exact (0 : Form PUnit PUnit 3) := by
    refine ⟨0, ?_, ?_⟩
    · intro p
      rw [hchart]
      exact contDiffOn_const
    · intro p y hy
      rw [hchart, hchart]
      simp [extDerivWithin]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  obtain ⟨r, hr, huniq⟩ := hu 0 hc
  have h0 := huniq 0 (by simpa using he)
  have h1 := huniq 1 (by simpa using he)
  exact zero_ne_one (h0.trans h1.symm)
end OMA.S_mo_62998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := OMA.S_mo_62998.pilot
