import KAM.III.FlowSourceReal
import KAM.III.FlowConductJet

/-! Six real derivatives of the actual current, with separate bounds on and off the resonant lattice. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

def sixthCost := 2*sourceFiveCost + topCost*costCurrent + offFactor

theorem sixthCost_pos : 0 < sixthCost := by
  have := sourceFiveCost_pos
  have := topCost_pos
  have := costCurrent_pos
  have := offFactor_pos
  unfold sixthCost
  positivity

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g


theorem main_six (x : ℝ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet (keep U Z) 6 x| ≤ frequency U ^ 6 *
      (2*p*(sourceFiveCost*High.gamma p t)+allRate p t) := by
  intro U p Z
  have w := passage_of_stage s b
  have a := s.inputs b g
  have ha := unit_real.plus (a.composed_real (Relative.prefix_real ω f K) g.real).1
  have hZ : RealSeq Z := (ha.times (ha.translated ω)).times ((g.real.translated ω).minus g.real)
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hb := (a.all.project (scaled_pos w.scale) (multiples U)).extra w.scale w.room 2 h₂
  have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
    (a.all.plain w.scale).1 hZ (fifth_step s b g) hb x
  exact hc.trans (component_five (Nat.one_le_cast.mpr w.Upos) b.pos
    (mul_nonneg sourceFiveCost_pos.le (gamma_nn b.pos s.ht.le))
    (a.all.jets w.scale a.start).nn (b.strip_pair (root_P h _) s.hi))

theorem tail_six (x : ℝ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet (Lattice.drop U Z) 6 x| ≤ frequency U ^ 6 * (p*(offFactor*High.gamma p t)) := by
  intro U p Z
  have w := passage_of_stage s b
  have a := s.inputs b g
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hb := a.part.extra w.scale w.room 2 h₂ x
  rw [partRate,mul_comm offFactor,mul_assoc (h.U (j+1):ℝ)] at hb
  exact hb.trans (off_six (Nat.one_le_cast.mpr w.Upos) b.pos
    (mul_nonneg offFactor_pos.le (gamma_nn b.pos s.ht.le))
    (b.strip_pair (root_P h _) s.hi))

theorem current_jets :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    Jets 6 (frequency V) Z (sixthCost*p*High.gamma p t) := by
  intro V p Z
  have w := passage_of_stage s b
  have a := s.inputs b g
  have hv := le_frequency w.scale.le
  have h₁ : allRate p t ≤ sixthCost*p*High.gamma p t := by
    unfold allRate sixthCost
    apply mul_le_mul_of_nonneg_right _ (gamma_nn b.pos s.ht.le)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ b.pos.le
    linarith only [sourceFiveCost_pos,offFactor_pos]
  refine ((a.all.jets w.scale a.start).weaken (w.scale.le.trans hv) h₁).extend ?_
  intro x
  rw [jet_split (U:=h.U (j+1)) (reach_pos s.Lpos) (a.all.plain w.scale).1]
  refine (abs_add_le ..).trans ((add_le_add (main_six s b g x) (tail_six s b g x)).trans ?_)
  unfold allRate sixthCost
  exact le_of_eq (by dsimp [V,p,frequency]; ring)

end KAM.III.Flow
