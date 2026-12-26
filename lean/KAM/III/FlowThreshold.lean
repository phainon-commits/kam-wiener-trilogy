import KAM.III.FlowParts
import KAM.III.FlowOff
import KAM.III.FlowPowers

/-! Uniform numerical threshold for the transmission estimates. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

def slack : ℝ := 0.000005
def chartRate (p t : ℝ) := topCost*(movement*p^2)*High.gamma p t
def allRate (p t : ℝ) := topCost*(costCurrent*p)*High.gamma p t
def partRate (V p t : ℝ) := offFactor*V*High.gamma p t
def firstRate (p : ℝ) := Slow.constant 2 * p^(0.0484:ℝ)
def secondRate (p : ℝ) := Slow.constant 3 * p^(0.14:ℝ)
def slowScale (p : ℝ) := p^(0.05:ℝ)

structure Threshold (p : ℝ) : Prop where
  bulk : Under p 1000000 slack
  top : Under p topCost slack
  move : Under p movement slack
  all : Under p costCurrent slack
  part : Under p offFactor slack
  inverse : Under p (single c₂) slack
  price : Under p (translateCost c₂) slack
  first : Under p (Slow.constant 2) slack
  second : Under p (Slow.constant 3) slack
  slow : Under p slowFactor slack

theorem threshold_late : ∀ᶠ p : ℝ in atTop, Threshold p := by
  have hs : 0 < slack := by norm_num [slack]
  filter_upwards [Under.late (by norm_num : (0:ℝ) ≤ 1000000) hs,Under.late topCost_pos.le hs,
    Under.late movement_pos.le hs, Under.late costCurrent_pos.le hs, Under.late offFactor_pos.le hs,
    Under.late (single_pos c₂).le hs, Under.late (translateCost_pos c₂).le hs,
    Under.late (Slow.constant_pos 2).le hs, Under.late (Slow.constant_pos 3).le hs,
    Under.late (zero_le_one.trans slowFactor_one) hs] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩

namespace Threshold
variable (d : Threshold p)
include d

theorem one : 1 ≤ p := d.bulk.one
theorem pos : 0 < p := d.bulk.pos
theorem fee (hx : 0 ≤ x) (hl : x ≤ 1000000) : Under p x slack := d.bulk.lower hx hl
theorem two : Under p 2 slack := d.fee (by norm_num) (by norm_num)
theorem four : Under p 4 slack := d.fee (by norm_num) (by norm_num)
theorem curvature : Under p (firstRate p) 0.0485 :=
  (d.first.mul (Under.power d.one 0.0484)).relax (by norm_num [slack])
theorem jerk : Under p (secondRate p) 0.1401 :=
  (d.second.mul (Under.power d.one 0.14)).relax (by norm_num [slack])
theorem loose : Under p (rate p) 0.1401 :=
  (d.slow.mul (Under.power d.one 0.14)).relax (by norm_num [slack])

theorem chart (ht : 0 ≤ t) (ha : t ≤ 1) : Under p (chartRate p t) (-0.5049) :=
  ((d.top.mul (d.move.mul ((Under.base d.one).pow 2))).mul
    (Under.gamma d.one ht ha)).relax (by norm_num [slack])

theorem current (ht : 0 ≤ t) (ha : t ≤ 1) : Under p (allRate p t) (-1.5049) :=
  ((d.top.mul (d.all.mul (Under.base d.one))).mul (Under.gamma d.one ht ha)).relax
    (by norm_num [slack])

theorem off (hV : Under p V 0.5) (ht : 0 ≤ t) (ha : t ≤ 1) :
    Under p (partRate V p t) (-2.0049) :=
  ((d.part.mul hV).mul (Under.gamma d.one ht ha)).relax (by norm_num [slack])

end Threshold
end KAM.III.Flow
