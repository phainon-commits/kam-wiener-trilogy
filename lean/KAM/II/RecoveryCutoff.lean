import KAM.II.RecoveryUniform

/-! The maximum with the baseline is kept when removing very high carriers.
The restricted set of indices itself may be empty. -/
namespace KAM.II.Recovery
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

noncomputable def limited (v : X → I → Y) (π : X → X) (ok : X → Prop)
    (t ρ : ℝ) (keep : I → Prop) : ℝ :=
  sSup (insert ρ {z : ℝ | ∃ g i, observed π ok t g ∧ keep i ∧ z = score v t g i})

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [Nonempty I]
  {u : X → Y} {π : X →L[ℝ] X} {ok : X → Prop}
  {H : I → X} {v : X → I → Y} {t ρ E C : ℝ}

theorem Tests.cutoff (s : Tests u π ok H v t ρ E) (keep : I → Prop)
    (hi : ∀ g, observed π ok t g → ∀ i, ¬keep i → ‖v g i‖ ≤ ρ+E) :
    limited v π ok t ρ keep ≤ Lambda v π ok t ∧
    Lambda v π ok t ≤ limited v π ok t ρ keep + E := by
  let S := insert ρ {z : ℝ | ∃ g i, observed π ok t g ∧ keep i ∧ z = score v t g i}
  have hb : ∀ z ∈ S, z ≤ Lambda v π ok t := by
    rintro _ (rfl|⟨g,i,hg,_,rfl⟩)
    · exact s.rho_le
    · exact s.le_Lambda hg i
  have hs : BddAbove S := ⟨_,hb⟩
  have hρ : ρ ∈ S := Set.mem_insert _ _
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨csSup_le ⟨ρ,hρ⟩ hb,csSup_le ⟨_,0,i₀,s.zero,rfl⟩ ?_⟩
  rintro _ ⟨g,i,hg,rfl⟩
  by_cases hk : keep i
  · exact (le_csSup hs (Set.mem_insert_of_mem ρ ⟨g,i,hg,hk,rfl⟩)).trans
      (le_add_of_nonneg_right s.error)
  · have ht := s.pos
    have hw : score v t g i ≤ ‖v g i‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
    exact (hw.trans (hi g hg i hk)).trans (add_le_add (le_csSup hs hρ) le_rfl)

theorem uniform_limited (s : Tests u π ok H v t ρ (C*t*ρ))
    (p : ∀ f, feasible π ok t f → Nonempty (TailPath u H v (π f) f t ρ (C*t*ρ)))
    (keep : I → Prop)
    (hi : ∀ g, observed π ok t g → ∀ i, ¬keep i → ‖v g i‖ ≤ ρ+C*t*ρ) :
    t*limited v π ok t ρ keep - 2*C*t^2*ρ ≤ J u π ok t ∧
    J u π ok t ≤ B u π ok t ∧ B u π ok t ≤ t*limited v π ok t ρ keep + 2*C*t^2*ρ := by
  obtain ⟨hl,hm,hu⟩ := uniform s p
  obtain ⟨hc,hd⟩ := s.cutoff keep hi
  refine ⟨?_,hm,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc s.pos.le,mul_nonneg s.pos.le s.error]
  · linarith [mul_le_mul_of_nonneg_left hd s.pos.le]

end KAM.II.Recovery
