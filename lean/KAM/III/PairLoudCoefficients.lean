import KAM.III.PairLoudFastEdges

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem initial_tendsto : Tendsto (j : ProfileIndex hw A → ℕ) (scales hw A) atTop :=
  map_comap_le

theorem scalar_c (hA : 1 ≤ A) : Scalar (fun i : ProfileIndex hw A => i.p.cells.c) (-e) := by
  refine ⟨4*(2:ℝ)^mu,by positivity,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [i.lift.center]
  obtain ⟨_,_,hp,hh⟩ := (blocks i.j).center_basic_bounds i.loud A hA
  rw [abs_of_pos hp,show -e=mu-1 by unfold e; ring]
  exact hh

theorem scalar_complement (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => 1-i.p.cells.c*i.p.cells.B) 0 := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [initial_tendsto (hw:=hw) (A:=A) |>.eventually (center_small_eventually A hA)]
    with i h
  rw [i.lift.center,Real.rpow_zero,mul_one]
  obtain ⟨_,_,hh,hh'⟩ := h i.loud
  exact abs_le.mpr ⟨by linarith only [hh'],by linarith only [hh]⟩

theorem scalar_κ (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => i.p.tune.κ) (dExponent-1-mu-χ) := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  exact ⟨16*(2:ℝ)^(e+dExponent)/A,by positivity,Eventually.of_forall fun i => i.lift.κscale⟩

theorem scalar_ratio_complement :
    Scalar (fun i : ProfileIndex hw A => 1-i.p.tune.ratio) 0 := by
  refine ⟨1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [abs_of_pos (sub_pos.mpr i.p.tune.Ratiosmall),Real.rpow_zero,mul_one]
  linarith only [i.p.tune.Ratiopos]

theorem scalar_height :
    Scalar (fun i : ProfileIndex hw A => i.p.height) (2*dExponent) := by
  obtain ⟨C,hC,h⟩ := D_power (hw:=hw) (A:=A)
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [h,pos (hw:=hw) (A:=A)] with i hi hUi
  have hp := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow,show (i.u^dExponent)^2=i.u^(2*dExponent) by
    rw [← Real.rpow_two,← Real.rpow_mul hUi.le,mul_comm dExponent]] at hp
  exact i.lift.heightBound.trans hp

theorem scalar_C₃ (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => i.p.tune.C₃) (dExponent-1-mu-χ-2*a) := by
  have h₁ := (scalar_κ (hw:=hw) hA).mul pos (scalar_ratio_complement (hw:=hw) (A:=A))
  have h₂ := h₁.mul pos ((b_power (hw:=hw) (A:=A)).mul pos b_power)
  have h₃ := h₂.mul pos (ScalarPower.constant (l:=scales hw A) (U:=u) (1/6:ℝ))
  convert h₃ using 1
  · funext i
    unfold Tuning.C₃
    ring
  · ring

theorem scalar_outer_B (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => i.p.tune.b*i.p.cells.c/(2*i.p.cells.B)) fB.height := by
  have h := (((b_power (hw:=hw) (A:=A)).mul pos (scalar_c hA)).mul pos inverse_B_power).mul pos
    (ScalarPower.constant (l:=scales hw A) (U:=u) (1/2:ℝ))
  convert h using 1
  · funext i
    rw [div_eq_mul_inv,mul_inv]
    ring
  · unfold fB
    ring

theorem scalar_outer_D (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => i.p.tune.b*(1-i.p.cells.c*i.p.cells.B)/(2*(i.p.cells.D:ℝ)^2)) fD.height := by
  have hD := (inverse_D_power (hw:=hw) (A:=A)).mul pos inverse_D_power
  have h := (((b_power (hw:=hw) (A:=A)).mul pos (scalar_complement hA)).mul pos hD).mul pos
    (ScalarPower.constant (l:=scales hw A) (U:=u) (1/2:ℝ))
  convert h using 1
  · funext i
    rw [div_eq_mul_inv,mul_inv,← inv_pow,pow_two]
    ring
  · unfold fD
    ring

theorem scalar_height_div :
    Scalar (fun i : ProfileIndex hw A => i.p.height/i.p.tune.L) pureHeight.height := by
  simpa only [pureHeight,div_eq_mul_inv,sub_eq_add_neg] using
    (scalar_height (hw:=hw) (A:=A)).mul pos inverse_L_power

theorem scalar_inner_cube :
    Scalar (fun i : ProfileIndex hw A => -(i.p.tune.m)^2/i.p.tune.L) innerMask.height := by
  have h := ((m_power (hw:=hw) (A:=A)).mul pos m_power).mul pos inverse_L_power
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,h.mono ?_⟩
  intro i hi
  dsimp only at hi ⊢
  rw [i.p.alignm,div_eq_mul_inv,abs_mul,abs_neg,pow_two]
  suffices mu+mu+-lengthPower=innerMask.height by
    rw [← this]
    simpa only [abs_mul,mul_assoc] using hi
  unfold innerMask
  ring

end ProfileIndex
end KAM.III.History.LoudPhase
