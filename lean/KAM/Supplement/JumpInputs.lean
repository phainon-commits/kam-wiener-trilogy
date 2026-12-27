import KAM.Supplement.RiskBands
import KAM.Supplement.WideReady
import KAM.Supplement.CapFull

/-! Transport of all estimates from a tail to the original indices. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile

/-- The analytic and arithmetic conclusions used in each recovery argument.
All input sets consist of actual observations. -/
structure JumpInputs (ω : ℝ) (p q : ℕ → ℕ) (a : ℕ → ℝ) : Prop where
  top : Tendsto (fun j => (p j:ℝ)) atTop atTop
  transfer : transferLaw ω p q a
  lower : lowerLaw ω p q
  delayed : delayTests ω p q a
  full : ∀ ok, caps ω p q ok Profile.K
  upper : ∀ s, caps ω p q (fun j => few (p j) s) (Zsharp s)
  sparseLower : ∀ s, testsBelow ω p q (fun _ => Sparse s) (Zsharp s)
  fewLower : ∀ s, testsBelow ω p q (fun j => few (p j) s) (Zsharp s)
  flat : ∀ ok : ℕ → X → Prop, (∀ j, ok j 0) → testsBelow ω p q ok W
  shift : shiftLaw ω p q
  bands : bandLaw ω p q

namespace JumpInputs

variable {p q : ℕ → ℕ} {a : ℕ → ℝ}

/-- A different finite initial segment changes none of the tail conclusions. -/
theorem of_offset {n : ℕ} (h : JumpInputs ω (fun j => p (j+n)) (fun j => q (j+n))
    (fun j => a (j+n))) : JumpInputs ω p q a := by
  refine ⟨(tendsto_add_atTop_iff_nat n).mp h.top,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz ε hε
    exact (WidePairs.drop_eventually_iff n _).mp (h.transfer hz hε)
  · exact (WidePairs.drop_eventually_iff n _).mp h.lower
  · intro ε he
    exact (WidePairs.drop_eventually_iff n _).mp (h.delayed ε he)
  · intro ok ε he
    exact (WidePairs.drop_eventually_iff n _).mp (h.full (fun j => ok (j+n)) ε he)
  · intro s ε he
    exact (WidePairs.drop_eventually_iff n _).mp (h.upper s ε he)
  · intro s z hz
    exact (WidePairs.drop_eventually_iff n _).mp (h.sparseLower s z hz)
  · intro s z hz
    exact (WidePairs.drop_eventually_iff n _).mp (h.fewLower s z hz)
  · intro ok ho z hz
    exact (WidePairs.drop_eventually_iff n _).mp
      (h.flat (fun j => ok (j+n)) (fun j => ho (j+n)) z hz)
  · intro d hd z hz
    obtain ⟨c,K,hc,hk,hs⟩ := h.shift d hd z hz
    exact ⟨c,K,hc,hk,(WidePairs.drop_eventually_iff n _).mp hs⟩
  intro d
  obtain ⟨C,hC,hb⟩ := h.bands d
  exact ⟨C,hC,fun ε he => (WidePairs.drop_eventually_iff n _).mp (hb ε he)⟩

variable (h : JumpInputs ω p q a)
include h

theorem thin : caps ω p q (fun j => few (p j) 0) W := by
  rw [← Zsharp_zero]
  exact h.upper 0

theorem transfer_below_floor (hd : ∀ᶠ j in atTop, a j ≤ W) :
    transferLaw ω p q (fun _ => 0) := by
  intro z hz ε he
  filter_upwards [h.transfer hz he,hd] with j hj hh
  have hz' : 0 ≤ z := le_trans (by norm_num : (0:ℝ) ≤ 6.85) (peak_lower.trans hz)
  rw [max_eq_left hz']
  rwa [max_eq_left (hh.trans hz)] at hj

end JumpInputs

end KAM.Supplement
