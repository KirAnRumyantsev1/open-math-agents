import OMAStatements.S_mo_187535

open OMA.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  constructor
  · intro X ρ σ τ
    constructor
    · rintro a b ⟨x, hρ, h⟩ c
      rcases h c with hσ | ht
      · exact Or.inl ⟨x, hρ, hσ⟩
      · exact Or.inr ht
    · rintro a b ⟨x, h, hτ⟩ c
      rcases h c with hρ | hσ
      · exact Or.inl hρ
      · exact Or.inr ⟨x, hσ, hτ⟩
  · refine ⟨fun a b => a = false ∧ b = false, fun _ _ => False, fun _ _ => True, ?_⟩
    intro h
    have hbad := h false false ⟨false, ⟨rfl, rfl⟩, fun _ => Or.inr trivial⟩ true
    rcases hbad with ⟨x, hx, hn⟩ | ⟨x, hx, _⟩
    · exact hn
    · exact Bool.noConfusion hx.1
