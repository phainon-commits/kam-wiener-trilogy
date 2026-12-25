import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimal recovery on a real ball with an optional restriction on observed data.
Algorithms may be arbitrary functions. No compactness or attainment is assumed. -/
namespace KAM.II.Recovery
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

def feasible (π : X → X) (ok : X → Prop) (t : ℝ) (f : X) : Prop :=
  ‖f‖ ≤ t ∧ ok (π f)

def errors (u : X → Y) (π : X → X) (ok : X → Prop) (t : ℝ) (A : X → Y) : Set ℝ :=
  {e | ∃ f, feasible π ok t f ∧ e = ‖u f - A (π f)‖}

def risk (u : X → Y) (π : X → X) (ok : X → Prop) (t : ℝ) (A : X → Y) :=
  sSup (errors u π ok t A)

/-- Taking the infimum of achievable uniform error bounds avoids assigning
a spurious finite supremum to an algorithm with unbounded errors. -/
def budgets (u : X → Y) (π : X → X) (ok : X → Prop) (t : ℝ) : Set ℝ :=
  {r | ∃ A : X → Y, ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r}

def J (u : X → Y) (π : X → X) (ok : X → Prop) (t : ℝ) :=
  sInf (budgets u π ok t)

def B (u : X → Y) (π : X → X) (ok : X → Prop) (t : ℝ) :=
  risk u π ok t u

variable {u A : X → Y} {π : X → X} {ok : X → Prop} {t r U L : ℝ} {f g : X}

theorem pair_le (hf : feasible π ok t f) (hg : feasible π ok t g) (he : π f = π g)
    (h : ∀ x, feasible π ok t x → ‖u x - A (π x)‖ ≤ r) :
    ‖u f - u g‖ ≤ 2*r := by
  have hg' := h g hg
  rw [← he,norm_sub_rev] at hg'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (π f)) _).trans
    ((add_le_add (h f hf) hg').trans (by rw [two_mul]))

theorem risk_le (hzero : feasible π ok t 0)
    (h : ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) :
    risk u π ok t A ≤ r := by
  apply csSup_le (show (errors u π ok t A).Nonempty from ⟨_,0,hzero,rfl⟩)
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem errors_bdd (h : ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) :
    BddAbove (errors u π ok t A) := by
  refine ⟨r,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem le_risk (hb : BddAbove (errors u π ok t A)) (hf : feasible π ok t f) :
    ‖u f - A (π f)‖ ≤ risk u π ok t A := le_csSup hb ⟨f,hf,rfl⟩

theorem sandwich (hzero : feasible π ok t 0)
    (hup : ∀ f, feasible π ok t f → ‖u f - u (π f)‖ ≤ U)
    (hlo : ∀ (A : X → Y) (r : ℝ), (∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) → L ≤ r) :
    L ≤ J u π ok t ∧ J u π ok t ≤ B u π ok t ∧ B u π ok t ≤ U := by
  have hB : B u π ok t ∈ budgets u π ok t :=
    ⟨u,fun _ hf => le_risk (errors_bdd hup) hf⟩
  have hl : ∀ e ∈ budgets u π ok t, L ≤ e := by
    rintro e ⟨A,ha⟩
    exact hlo A e ha
  exact ⟨le_csInf ⟨_,hB⟩ hl,csInf_le ⟨L,hl⟩ hB,risk_le hzero hup⟩

theorem J_eq_inf_risk (hzero : feasible π ok t 0) (hb : (budgets u π ok t).Nonempty) :
    J u π ok t =
      sInf {e : ℝ | ∃ A : X → Y, BddAbove (errors u π ok t A) ∧ e = risk u π ok t A} := by
  let S := {e : ℝ | ∃ A : X → Y, BddAbove (errors u π ok t A) ∧ e = risk u π ok t A}
  have hs : S ⊆ budgets u π ok t := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨A,fun _ hf => le_risk hA hf⟩
  obtain ⟨r,A,hA⟩ := hb
  have hne : S.Nonempty := ⟨_,A,errors_bdd hA,rfl⟩
  have hl : BddBelow (budgets u π ok t) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,ha⟩
    exact (norm_nonneg _).trans (ha 0 hzero)
  apply le_antisymm (le_csInf hne (fun _ he => csInf_le hl (hs he)))
  apply le_csInf (show (budgets u π ok t).Nonempty from ⟨r,A,hA⟩)
  rintro e ⟨a,ha⟩
  exact (csInf_le (hl.mono hs) (show risk u π ok t a ∈ S from ⟨a,errors_bdd ha,rfl⟩)).trans
    (risk_le hzero ha)

end
end KAM.II.Recovery
