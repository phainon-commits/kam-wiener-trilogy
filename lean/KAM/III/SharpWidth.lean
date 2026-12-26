import KAM.III.SharpSlope

/-! One bandwidth works at all hidden intermediates, with arbitrary observation budget. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def spanFactor : ℝ := 4*Bands.D 1+1

def widthCost (P : ℕ) (m : ℝ) := spanFactor*(m+(P:ℝ)^(-0.0005:ℝ))

theorem span_ge : 1 ≤ spanFactor := by unfold spanFactor; linarith [Bands.D_pos 1]

theorem width_ge {m : ℝ} (hm : 0 ≤ m) :
    (P:ℝ)^(-0.0005:ℝ) ≤ widthCost P m := by
  unfold widthCost
  exact (le_add_of_nonneg_left hm).trans (le_mul_of_one_le_left (by positivity) span_ge)

theorem width_pos (hp : 0 < P) {m : ℝ} (hm : 0 ≤ m) : 0 < widthCost P m :=
  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _).trans_le (width_ge hm)

theorem narrow_slope (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L) :
    size 0 (D (axis ω r 0 f)) ≤ widthCost P ‖proj N f‖/4 := by
  obtain ⟨ha,hb⟩ := wide_slope h reg hf ht he hp hP hN
  have h₁ := Bands.D_pos 1
  have hc := (ha.restrict (by unfold wide; positivity : 0 ≤ wide L)).2.trans hb
  apply hc.trans
  have hd := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp : 1 ≤ (P:ℝ))
    (by norm_num : (-0.01:ℝ) ≤ -0.0005)
  unfold debt widthCost spanFactor
  linarith only [mul_le_mul_of_nonneg_left hd h₁.le,norm_nonneg (proj N f),
    Real.rpow_nonneg (Nat.cast_nonneg P) (-0.0005:ℝ)]

theorem outside_bill {m l : ℝ} (hp : 0 < P) (hm : 0 ≤ m) (hl : 0 < l) :
    (3*l/P)*(2*(8*(Bands.D 2*(P:ℝ)^(0.495:ℝ))/(widthCost P m^2*l))) ≤
      48*Bands.D 2*(P:ℝ)^(-0.504:ℝ) := by
  have hδ := width_pos hp hm
  have hc := Bands.D_pos 2
  have hp' : (0:ℝ) < P := by positivity
  have hh := pow_le_pow_left₀ (by positivity) (width_ge (P:=P) hm) 2
  refine le_trans (b := (3*l/P)*(2*(8*(Bands.D 2*(P:ℝ)^(0.495:ℝ))/
    (((P:ℝ)^(-0.0005:ℝ))^2*l)))) ?_ ?_
  · gcongr
  have he : (P:ℝ)^(-0.504:ℝ) * ((P:ℝ)^(-0.0005:ℝ))^2 * P = (P:ℝ)^(0.495:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp',← Real.rpow_add_one hp'.ne']
    norm_num
  rw [← he]
  field_simp
  norm_num

end KAM.III.Sharp
