import KAM.Supplement.RiskLimit

/-! Combining central and delayed witnesses without assuming the latter converge. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {d : ℕ → ℝ} {ok : ℕ → X → Prop} {z : ℝ}

/-- Constants need not converge along the delayed sequence.  Only delay values
above the fixed central floor can affect the maximum. -/
def delayTests (ω : ℝ) (p q : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, W < d j →
    ∀ b : X → Prop, b 0 → pairGap ω (p j) (q j) b (d j-ε)

def caps (ω : ℝ) (p q : ℕ → ℕ) (ok : ℕ → X → Prop) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, sampleCap ω (p j) (q j) (ok j) (z+ε)

def testsBelow (ω : ℝ) (p q : ℕ → ℕ) (ok : ℕ → X → Prop) (z : ℝ) : Prop :=
  ∀ x : ℝ, x < z → ∀ᶠ j in atTop, pairGap ω (p j) (q j) (ok j) x

theorem recover_max (hu : transferLaw ω p q d) (hl : lowerLaw ω p q)
    (hd : delayTests ω p q d) (hz : W ≤ z) (ho : ∀ j, ok j 0)
    (hc : caps ω p q ok z) (ht : testsBelow ω p q ok z) :
    asymptoticRisk ω p q ok (fun j => max z (d j)) := by
  apply limit_from_enclosures
  intro ε he
  filter_upwards [hu hz he,hl,hd ε he,hc (ε/4) (by positivity),
    ht (z-ε) (sub_lt_self _ he)] with j hu' hl' hd' hc' ht'
  refine ⟨hl' _ _ (ho j) ?_,hu' _ (ho j) hc'⟩
  rcases le_total (d j) z with h|h
  · rw [max_eq_left h]
    exact ht'
  · by_cases h' : W < d j
    · rw [max_eq_right h]
      exact hd' h' _ (ho j)
    rw [max_eq_left ((le_of_not_gt h').trans hz)]
    exact ht'

theorem recover_const (hu : transferLaw ω p q (fun _ => 0)) (hl : lowerLaw ω p q)
    (hz : W ≤ z) (ho : ∀ j, ok j 0)
    (hc : caps ω p q ok z) (ht : testsBelow ω p q ok z) :
    riskLimit ω p q ok z := by
  have hW : 0 ≤ W := le_trans (by norm_num : (0:ℝ) ≤ 6.85) peak_lower
  have hD : delayTests ω p q (fun _ => 0) :=
    fun _ _ => Eventually.of_forall fun _ hh => (hW.not_gt hh).elim
  have h := recover_max hu hl hD hz ho hc ht
  simp only [max_eq_left (hW.trans hz)] at h
  exact h.const

end KAM.Supplement
