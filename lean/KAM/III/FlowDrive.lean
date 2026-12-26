import KAM.III.FlowFlight

/-! Moving a high force through the actual finite solution. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


theorem Stage.high_change (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) (z : ℂ) (hz : z ∈ tube (radius L)) :
    ‖highEval ω K f z-highEval ω K g z‖ ≤ 2*drive*unitStep S f g := by
  let p := (h.P (j+1):ℝ)
  let v := Newton.lift (axis ω r 0 f) z
  let v' := Newton.lift (axis ω r 0 g) z
  let w := unitStep S f g
  have hp : 0 < p := zero_lt_one.trans_le s.big
  have hw : 0 ≤ w := step_nn hs f g
  have hl := s.Lpos
  have hh : v ∈ tube (2/L) :=
    le_trans (show |v.im| ≤ 1/L from x.height s hz)
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity))
  have hfg : proj L (f-g) = f-g := by rw [map_sub,x.finite,y.finite]
  have hcost : ‖eval (Jet.unpack r (f-g)) v‖ ≤ drive*w :=
    (((force_of_proj r hfg).1 _).eval_bound hh).trans
      ((force_bound hl hfg hs ha).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right force_le_drive hw))
  have hb : ‖v-v'‖ ≤ movement*p^2*w := by
    unfold v v' Newton.lift
    rw [add_sub_add_left_eq_sub]
    have hA := (x.solution s).mem
    have hB := (y.solution s).mem
    rw [← hA.eval_sub hB (le_trans hz (radius_gap hl).le)]
    obtain ⟨hm,hcost'⟩ := s.travel x y hs ha
    have h₀ : radius L ≤ Slow.width L :=
      (le_add_of_nonneg_right (radius_pos hl).le).trans (radius_le hl)
    exact (hm.eval_bound (le_trans hz h₀)).trans (hcost'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold movement; linarith [High.costD_pos 0]) (sq_nonneg p)) hw))
  have hv : ‖eval (Jet.unpack r (g-proj K g)) v-eval (Jet.unpack r (g-proj K g)) v'‖ ≤ drive*w := by
    have hc := slopeCost_pos
    have hm := movement_pos
    have hH := zero_lt_one.trans_le s.Hpos
    have ht := gamma_nn hp s.ht.le
    refine (y.high_lip s (x.height s hz) (y.height s hz)).trans
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
    have hq := mul_le_of_le_one_right (show 0 ≤ slopeCost*movement*w by positivity) s.high_small
    have hr := mul_nonneg forceCost_pos.le hw
    change slopeCost * (High.H p * High.gamma p t) * (movement*p^2*w) ≤ drive*w
    unfold drive
    linarith only [hq,hr]
  have he' : highEval ω K f z =
      eval (Jet.unpack r (f-g)) v + eval (Jet.unpack r (g-proj K g)) v := by
    have ha' := (force_of_proj r hfg).1 (2/L)
    have hb' := (force_of_proj r (band_support s.lo y.finite)).1 (2/L)
    rw [← ha'.eval_add hb' hh,← map_add,show f-g+(g-proj K g) = f-proj K f by rw [he]; abel]
    rfl
  rw [he',add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add hcost hv).trans_eq (by unfold w; ring))

end KAM.III.Flow
