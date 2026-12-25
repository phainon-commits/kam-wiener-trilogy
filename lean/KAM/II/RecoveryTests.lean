import KAM.II.RecoveryColumn

/-! Normalized hidden columns. Boundedness of the supremum follows from
testing the zero algorithm and boundedness of the response on the ball. -/
namespace KAM.II.Recovery
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Tests (u : X → Y) (π : X →L[ℝ] X) (ok : X → Prop)
    (H : I → X) (v : X → I → Y) (t ρ E : ℝ) : Prop where
  pos : 0 < t
  base : ok 0
  idem : ∀ f, π (π f) = π f
  contract : ∀ f, ‖π f‖ ≤ ‖f‖
  bdd : ∃ R, ∀ f, feasible π ok t f → ‖u f‖ ≤ R
  rho : ρ = ⨆ i, ‖v 0 i‖
  error : 0 ≤ E
  unit : ∀ i, ‖H i‖ ≤ 1
  hidden : ∀ i, π (H i) = 0
  deriv : ∀ g, observed π ok t g → ∀ i z, z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖) →
    HasDerivWithinAt (fun y : ℝ => u (g+y • H i)) (v (g+z • H i) i)
      (Set.Icc (-(t-‖g‖)) (t-‖g‖)) z
  change : ∀ g, observed π ok t g → ∀ i z, z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖) →
    ‖v (g+z • H i) i - v g i‖ ≤ E

namespace Tests
variable {u : X → Y} {π : X →L[ℝ] X} {ok : X → Prop}
  {H : I → X} {v : X → I → Y} {t ρ E : ℝ}

theorem zero (s : Tests u π ok H v t ρ E) : observed π ok t 0 :=
  ⟨by rw [norm_zero]; exact s.pos.le,s.base,map_zero _⟩

theorem project (s : Tests u π ok H v t ρ E) {f} (hf : feasible π ok t f) :
    observed π ok t (π f) := ⟨(s.contract f).trans hf.1,hf.2,s.idem f⟩

theorem alg_le (s : Tests u π ok H v t ρ E) {A : X → Y} {r : ℝ}
    (ha : ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) :
    ∀ z ∈ scores v π ok t, z ≤ (r+t*E)/t := by
  rintro _ ⟨g,i,hg,rfl⟩
  rw [le_div_iff₀' s.pos]
  exact one_column s.pos hg (s.unit i) (s.hidden i) s.error (s.deriv g hg i) (s.change g hg i) ha

theorem scores_bdd (s : Tests u π ok H v t ρ E) : BddAbove (scores v π ok t) := by
  obtain ⟨R,hR⟩ := s.bdd
  refine ⟨(R+t*E)/t,s.alg_le (A := fun _ => 0) ?_⟩
  intro f hf
  rw [sub_zero]
  exact hR f hf

theorem le_Lambda (s : Tests u π ok H v t ρ E) {g} (hg : observed π ok t g) (i : I) :
    score v t g i ≤ Lambda v π ok t := le_csSup s.scores_bdd ⟨g,i,hg,rfl⟩

theorem zero_le_Lambda (s : Tests u π ok H v t ρ E) (i : I) :
    ‖v 0 i‖ ≤ Lambda v π ok t := by simpa [score] using s.le_Lambda s.zero i

variable [Nonempty I]

theorem rho_le (s : Tests u π ok H v t ρ E) : ρ ≤ Lambda v π ok t := by
  rw [s.rho]
  exact ciSup_le s.zero_le_Lambda

theorem rho_nonneg (s : Tests u π ok H v t ρ E) : 0 ≤ ρ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hb : BddAbove (Set.range fun j => ‖v 0 j‖) := by
    refine ⟨Lambda v π ok t,?_⟩
    rintro _ ⟨j,rfl⟩
    exact s.zero_le_Lambda j
  rw [s.rho]
  exact (norm_nonneg _).trans (le_ciSup hb i)

theorem lower (s : Tests u π ok H v t ρ E) {A : X → Y} {r : ℝ}
    (ha : ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) :
    t*Lambda v π ok t - t*E ≤ r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [sub_le_iff_le_add, ← le_div_iff₀' s.pos]
  exact csSup_le ⟨_,0,i,s.zero,rfl⟩ (s.alg_le ha)

end Tests
end KAM.II.Recovery
