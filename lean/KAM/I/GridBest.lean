import KAM.I.GridSteps

/-! Full-ball minimax and triangle comparison. -/
namespace KAM.I.Grid
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def errors (F P : X → Y) (t : ℝ) : Set ℝ :=
  {e | ∃ x : X, ‖x‖ ≤ t ∧ e = ‖F x - P x‖}

def ballError (F P : X → Y) (t : ℝ) := sSup (errors F P t)

def bestError (m : ℕ) (F : X → Y) (t : ℝ) :=
  sInf {e : ℝ | ∃ P : X → Y, DegreeLE m P ∧ e = ballError F P t}

variable {m : ℕ} {F P T : X → Y} {t M L : ℝ}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem ballError_le (ht : 0 ≤ t) (he : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) :
    ballError F P t ≤ M := by
  apply csSup_le (show (errors F P t).Nonempty from ⟨_,0,by simpa,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact he x hx

theorem DegreeLE.bounded (hp : DegreeLE m P) (t : ℝ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ t → ‖P x‖ ≤ C := by
  obtain ⟨A,hA⟩ := hp
  refine ⟨∑ d ∈ Finset.range (m+1), ‖A d‖ * t^d,?_⟩
  intro x hx
  rw [hA]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  apply ((A d).le_opNorm _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)

theorem error_bdd (hb : ∃ C : ℝ, ∀ x, ‖x‖ ≤ t → ‖F x‖ ≤ C)
    (hp : DegreeLE m P) : BddAbove (errors F P t) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := hp.bounded t
  refine ⟨C+D,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hC x hx) (hD x hx))

theorem fit_bdd (hp : DegreeLE m P) (he : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ t → ‖F x‖ ≤ C := by
  obtain ⟨D,hD⟩ := hp.bounded t
  refine ⟨M+D,?_⟩
  intro x hx
  exact (norm_le_norm_sub_add (F x) (P x)).trans (add_le_add (he x hx) (hD x hx))

theorem best_sandwich (ht : 0 ≤ t) (hp : DegreeLE m P)
    (he : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M)
    (hl : ∀ (T : X → Y) (N : ℝ), DegreeLE m T →
      (∀ x, ‖x‖ ≤ t → ‖F x - T x‖ ≤ N) → L ≤ N) :
    L ≤ bestError m F t ∧ bestError m F t ≤ M := by
  let S := {e : ℝ | ∃ T : X → Y, DegreeLE m T ∧ e = ballError F T t}
  have hP : ballError F P t ∈ S := ⟨P,hp,rfl⟩
  have hL : ∀ e ∈ S, L ≤ e := by
    rintro _ ⟨T,hT,rfl⟩
    apply hl _ _ hT
    intro x hx
    exact le_csSup (error_bdd (fit_bdd hp he) hT) ⟨x,hx,rfl⟩
  exact ⟨le_csInf ⟨_,hP⟩ hL, (csInf_le ⟨L,hL⟩ hP).trans (ballError_le ht he)⟩

theorem triangle (ht : 0 ≤ t) (hp : DegreeLE m P) (hT : DegreeLE m T)
    (he : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) :
    ballError T P t ≤ ballError F T t + M ∧ ballError F T t ≤ ballError T P t + M := by
  constructor
  · apply ballError_le ht
    intro x hx
    have hr : ‖F x - T x‖ ≤ ballError F T t :=
      le_csSup (error_bdd (fit_bdd hp he) hT) ⟨x,hx,rfl⟩
    rw [norm_sub_rev] at hr
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F x) _).trans (add_le_add hr (he x hx))
  · apply ballError_le ht
    intro x hx
    have hr : ‖T x - P x‖ ≤ ballError T P t :=
      le_csSup (error_bdd (hT.bounded t) hp) ⟨x,hx,rfl⟩
    rw [norm_sub_rev] at hr
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P x) _).trans (add_le_add (he x hx) hr)

end
end KAM.I.Grid
