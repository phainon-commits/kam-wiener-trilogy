import KAM.III.FlowEdgeSix
import KAM.III.FlowBasic

/-! The actual mean-inclusive chart through seven derivatives, and sharp basic jets. -/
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

def seventhCost := 2*turnCost + topCost*movement

theorem seventhCost_pos : 0 < seventhCost := by
  have := turnCost_pos
  have := topCost_pos
  have := movement_pos
  unfold seventhCost
  positivity

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g


theorem fast_jets :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    Jets 7 (frequency U) (keep U ξ) (seventhCost*p^2*High.gamma p t) := by
  intro U p
  have w := passage_of_stage s b
  have a := s.inputs b g
  have hu : (1:ℝ) ≤ U := Nat.one_le_cast.mpr w.Upos
  have hγ := gamma_nn b.pos s.ht.le
  have h₀ := (a.proj.jets a.scale a.start).nn
  have h₁ : 0 ≤ turnCost*p*High.gamma p t :=
    mul_nonneg (mul_nonneg turnCost_pos.le b.pos.le) hγ
  have he : 2*p*(turnCost*p*High.gamma p t)+chartRate p t =
      seventhCost*p^2*High.gamma p t := by unfold chartRate seventhCost; ring
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have h₃ : ((3:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hm := (a.chart.plain a.scale).1
  rw [← he]
  have hl : chartRate p t ≤ 2*p*(turnCost*p*High.gamma p t)+chartRate p t :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) b.pos.le) h₁)
  refine (((a.proj.jets a.scale a.start).weaken
    (w.scale.le.trans (le_frequency w.scale.le)) hl).extend ?_).extend ?_
  · intro x
    have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
      hm g.real (turn_step s b g (by decide : 5 ≤ 6))
      (a.proj.extra w.scale w.room 2 h₂) x
    exact hc.trans (component_five hu b.pos h₁ h₀ (b.strip_pair (root_P h _) s.hi))
  · intro x
    have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
      hm g.real (turn_step s b g (by decide : 6 ≤ 6))
      (a.proj.extra w.scale w.room 3 h₃) x
    exact hc.trans (component_six hu b.pos h₁ h₀ (b.strip_triple (root_P h _) s.hi))

theorem basic_jets (hn : 2 ≤ n) (hn' : n ≤ 5) (x : ℝ) :
    |evalJet (keep (h.U (j+1)) ξ) n x| ≤
      (4*(2*Real.pi)^n*oscillationCost)*t*(h.P (j+1):ℝ)^(((n:ℝ)-r+4)/2) := by
  have w := passage_of_stage s b
  obtain ⟨hl,hh⟩ := h.P_bounds (j+1)
  exact ((s.osc_jet g (by omega) hn').value_le (reach_pos s.Lpos).le x).trans
    (sharp_jet_power w.scale b.pos (by exact_mod_cast hl) (by exact_mod_cast hh) hn s.ht.le)

end KAM.III.Flow
