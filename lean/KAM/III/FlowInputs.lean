import KAM.III.FlowRoom
import KAM.III.FlowTransfer

/-! All strip, weight and smallness conditions for the true two-prefix chart. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

abbrev slowLift (ω : ℝ) (K : ℕ) (f : X) := Relative.prefixLift ω f K

abbrev ChartData (U : ℕ) (p t : ℝ) (K L : ℕ) (u ξ Z : Strip.Seq) :=
  Entry u ξ Z U (reach L) (Slow.width K) (slowScale p) (earlyCost p)
    (chartRate p t) (allRate p t) (partRate U p t) (firstRate p) (secondRate p)

theorem Stage.inputs (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ) :
    let u := slowLift ω K f
    ChartData (h.U (j+1)) (h.P (j+1)) t K L u ξ (current ω u ξ) := by
  let p := (h.P (j+1):ℝ)
  have hp := b.pos
  have hm := passage_of_stage s b
  have a := s.anchor g.low
  have hD : Bound (weight (Slow.width K)) (D (slowLift ω K f)) (1/8) := by
    have he : Slow.width K = 8*radius K := by unfold radius; ring
    rw [he]
    exact strip a.deriv (a.small.trans (by norm_num))
  have hjet (i : ℕ) {δ : ℝ} (hi : Slow.budget i δ) :
      Bound (weight (Slow.width K)) (Slow.jet i (slowLift ω K f)) (Slow.constant i * p^δ) := by
    obtain ⟨hj,hb⟩ := Slow.slow_moment h s.reg j (s.force_small g.low) s.Ku hi
    have hi' := Slow.constant_pos i
    exact strip hj (hb.trans (mul_le_of_le_one_right (by positivity) (g.low.trans s.one)))
  exact ⟨hm.Upos,(reach_pos s.Lpos).le,Real.rpow_pos_of_pos hp _,Real.rpow_pos_of_pos hp _,
    s.chart_moment g,s.current_moment g,s.off_moment g hm.long,hD,
    hjet 2 (δ:=0.0484) (by simpa using Slow.budget_two),
    hjet 3 (δ:=0.14) (by simpa using Slow.budget_three),
    b.room s.Kpos s.lo s.Ku (root_P h _) (b.chart s.ht.le s.one),b.slope_budget⟩

theorem Stage.true_box (s : Stage h C t j K L) (g : Link ω t K L f ξ) :
    Box (Flow.spare L) (radius K) ξ := by
  apply (g.box s).down (spare_pos s.Lpos).le
  rw [radius_eq,reach_eq]
  linarith [spare_pos s.Lpos]

end KAM.III.Flow
