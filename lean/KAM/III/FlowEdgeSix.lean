import KAM.III.FlowCurrentSix

/-! Six derivatives of the first rotation difference by the real product rule. -/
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

def turnCost := 2^6*16*sixthCost

theorem turnCost_pos : 0 < turnCost := by
  have := sixthCost_pos
  unfold turnCost
  positivity

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g


theorem turn_jets :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    Jets 6 (frequency V) (edge ω ξ) (turnCost*p*High.gamma p t) := by
  intro V p
  have w := passage_of_stage s b
  have a := s.inputs b g
  have ht : spare L < reach L := by rw [reach_eq]; linarith [w.room]
  have hd := a.conduct_jets w.room ht (b.slope_price (root_P h _) s.hi s.ht s.one) ω
  have hr := recip_real a.strip_a a.start (a.composed_real (Relative.prefix_real ω f K) g.real).1
  have hb : RealSeq (conduct ω (slowLift ω K f) ξ) := hr.times (hr.translated ω)
  have he := hd.product (current_jets s b g) (w.scale.le.trans (le_frequency w.scale.le))
    (reach_pos s.Lpos) ((a.full_coefficient ω).plain w.scale).1 (a.all.plain w.scale).1 hb
  rw [conduct_cancel a.start ω (a.chart.plain w.scale).1 a.strip_a] at he
  rw [turnCost,show 2^6*16*sixthCost*p*High.gamma p t =
    2^6*(16*(sixthCost*p*High.gamma p t)) by ring]
  exact he

theorem turn_step (hn : n ≤ 6) (x : ℝ) :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    |evalJet ξ n (x+ω)-evalJet ξ n x| ≤ frequency V ^ n * (turnCost*p*High.gamma p t) := by
  intro V p
  have a := s.inputs b g
  rw [← evalJet_edge (a.chart.plain a.scale).1 (reach_pos s.Lpos)]
  exact turn_jets s b g n hn x

end KAM.III.Flow
