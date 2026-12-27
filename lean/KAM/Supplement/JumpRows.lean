import KAM.Supplement.JumpLog
import KAM.Supplement.JumpTable
import KAM.Supplement.NumReview

/-! Realizations of the six observation classes and a two-site lower bound. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile
variable {hw : Irrational ω} (h : WidePairs hw)

/-- Restricting the observation to the first d multiples attains the bandwidth constant. -/
theorem theorem_initial_multiples (d : ℕ) :
    asymptoticRisk ω h.P h.Q (fun j => initialMultiples (h.P j) d)
      (fun j => max (Zd d) (h.delayRatio j)) := by
  have u := wide_inputs h
  exact recover_max u.transfer u.lower u.delayed (W_le_Zd _) (fun _ => initial_multiples_zero ..)
    (multiples_caps u d) (multiples_tests h d)

/-- The displayed rows for the original delay. All unobserved frequencies remain free. -/
theorem table_limits (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ j in atTop, (m j:ℝ) ≤ (h.P j:ℝ)-C*rad (h.P j)*(h.P j:ℝ)) →
      riskLimit ω h.P h.Q (fun j => band (m j)) W) ∧
    riskLimit ω h.P h.Q (fun j G => Sparse 1 G ∧ band (h.P j-1) G) W ∧
    riskLimit ω h.P h.Q (fun j => band (h.P j-1)) (Zd 1) ∧
    riskLimit ω h.P h.Q (fun _ => Sparse 1) (Zd 1) ∧
    riskLimit ω h.P h.Q (fun j => initialMultiples (h.P j) 2) (Zd 2) ∧
    riskLimit ω h.P h.Q (fun j => early (h.P j) (cut (h.P j))) Profile.K ∧
    riskLimit ω h.P h.Q (fun _ _ => True) Profile.K := by
  have u := wide_inputs h
  have ha := h.ceiling_of_original hd
  obtain ⟨C,hC,ht⟩ := u.far_below
  exact ⟨⟨C,hC,fun m hm => fixed_max_limit ha le_rfl (ht m hm)⟩,
    fixed_max_limit ha le_rfl u.first_single,
    fixed_max_limit ha (W_le_Zd _) u.first_band,
    fixed_max_limit ha (W_le_Zd _) u.both_single.1,
    fixed_max_limit ha (W_le_Zd _) (theorem_initial_multiples h 2),
    fixed_max_limit ha ((W_le_Zd 1).trans (Zd_le_K _)) u.without_multiples,
    u.unrestricted_limit ha⟩

/-- The decimal lower test for the two specified sites is a bound for both physical risks. -/
theorem two_site_gain (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    ∀ᶠ j in atTop,
      (7.23347176157:ℝ) < riskJ ω (h.P j) (h.Q j) (initialMultiples (h.P j) 2) ∧
      (7.23347176157:ℝ) < riskB ω (h.P j) (h.Q j) (initialMultiples (h.P j) 2) := by
  have he := (table_limits h hd).2.2.2.2.1
  have hb : (7.23347176157:ℝ) < Zd 2 :=
    two_mode_witness_interval.1.trans_le single_two_full_chain.2.2.1
  exact (he.1.eventually (lt_mem_nhds hb)).and (he.2.eventually (lt_mem_nhds hb))

end KAM.Supplement
