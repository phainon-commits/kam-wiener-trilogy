import KAM.III.FlowLink

/-! Source comparison at the two physical lifts. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


theorem Stage.travel (s : Stage h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L g ζ)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let v := axis ω r 0 f-axis ω r 0 g
    Mem (Slow.width L) v ∧ size (Slow.width L) v ≤
      High.costD 0*(h.P (j+1):ℝ)^2*unitStep S f g :=
  axis_displacement h s.reg (j+1) s.Lpos s.hi x.finite y.finite
    (by linarith [s.small,x.low,y.low,norm_sub_le f g]) hs ha

theorem Stage.charts (s : Stage h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L g ζ)
    (he : proj K f = proj K g) (hs : 1 ≤ S) (ha : Away S (f-g)) :
    size (Slow.width L) (ξ-ζ) ≤ movement*(h.P (j+1):ℝ)^2*unitStep S f g := by
  have a := Relative.prefix_solution s.reg hw (s.force_small x.low) s.Kpos
  have hb : Slow.width L + radius K ≤ (1/32:ℝ)/K := by
    have hh := Relative.width_anti s.Kpos s.lo
    unfold radius
    linarith [Relative.width_pos s.Kpos, Relative.width_spare s.Kpos s.lo]
  obtain ⟨hu,hu'⟩ := a.deriv.restrict hb
  have hd := x.chart.dist (y.path_at s he).chart (Relative.width_pos s.Lpos).le
    (a.mem.restrict hb).1 hu (hu'.trans (a.small.trans (by norm_num))) x.mem y.mem x.small y.small
  exact hd.trans ((mul_le_mul_of_nonneg_left (s.travel x y hs ha).2
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold movement; ring))

theorem Stage.high_small (s : Stage h C t j K L) :
    High.H (h.P (j+1)) * High.gamma (h.P (j+1)) t * (h.P (j+1):ℝ)^2 ≤ 1 := by
  let p := (h.P (j+1):ℝ)
  have hp : 1 ≤ p := s.big
  have hp' := zero_lt_one.trans_le hp
  have hH : 0 < High.H p := zero_lt_one.trans_le s.Hpos
  unfold High.gamma
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity : 0 ≤ (High.H p)^(-r)) s.one) hH.le) (sq_nonneg p)).trans ?_
  unfold High.H
  rw [← Real.rpow_mul hp'.le,← Real.rpow_two,← Real.rpow_add hp',← Real.rpow_add hp']
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [r])

theorem band_support (hl : K ≤ L) (hp : proj L f = f) : proj L (f-proj K f) = f-proj K f := by
  rw [map_sub,hp,proj_embed hl]

theorem Stage.band_away (s : Stage h C t j K L) (f : X) :
    Away (High.H (h.P (j+1))) (f-proj K f) :=
  away_sub (Wiener.proj_idem _ _).symm s.Kl

theorem Link.high_bound (x : Link ω t K L f ξ) (s : Stage h C t j K L)
    {z : ℂ} (hz : z ∈ tube (radius L)) :
    ‖highEval ω K f z‖ ≤ drive*High.gamma (h.P (j+1)) t := by
  have hl := s.Lpos
  have hh : Newton.lift (axis ω r 0 f) z ∈ tube (2/(L:ℝ)) :=
    le_trans (show |(Newton.lift (axis ω r 0 f) z).im| ≤ 1/L from x.height s hz)
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity))
  have hp := band_support s.lo x.finite
  have hb := force_bound hl hp s.Hpos (s.band_away f)
  have h₀ := forceCost_pos
  have h₁ := zero_lt_one.trans_le s.Hpos
  exact (((force_of_proj r hp).1 _).eval_bound hh).trans (hb.trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right force_le_drive (by positivity))
      ((high_norm _ f).trans x.low) (norm_nonneg _) (by have := drive_pos; positivity)).trans_eq
       (by unfold High.gamma; ring)))

theorem Link.high_lip (y : Link ω t K L g ζ) (s : Stage h C t j K L)
    {z z' : ℂ} (hz : z ∈ tube (1/(L:ℝ))) (hz' : z' ∈ tube (1/(L:ℝ))) :
    ‖eval (Jet.unpack r (g-proj K g)) z-eval (Jet.unpack r (g-proj K g)) z'‖ ≤
      slopeCost * (High.H (h.P (j+1)) * High.gamma (h.P (j+1)) t) * ‖z-z'‖ := by
  have hl := s.Lpos
  have hh : 1/(L:ℝ) < 2/(L:ℝ) := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hp := band_support s.lo y.finite
  obtain ⟨hm,hb⟩ := slope_bound hl hp s.Hpos (s.band_away g)
  refine increment (tube_convex _) (fun u hu => ((force_of_proj r hp).1 _).hasDeriv
    (lt_of_le_of_lt hu hh)) ?_ hz' hz
  intro u hu
  have h₀ := slopeCost_pos
  have h₁ := zero_lt_one.trans_le s.Hpos
  refine (hm.eval_bound (le_trans hu hh.le)).trans (hb.trans
    ((mul_le_mul_of_nonneg_left ((high_norm _ g).trans y.low) (by positivity)).trans_eq ?_))
  rw [sub_eq_add_neg,Real.rpow_add h₁,Real.rpow_one,High.gamma]
  ring

end KAM.III.Flow
