import KAM.III.PairHistoryFuture

noncomputable section
namespace KAM.III.History
open Filter Topology

def Block.k (b : Block) : ℕ := ⌊kStar (b.P.curr:ℝ)+1/2⌋₊
def Block.t (b : Block) : ℝ := (b.P.curr:ℝ)^(-(0.004:ℝ))

theorem Block.Q_bounds (b : Block) :
    (b.P.curr:ℝ)^(1.72:ℝ)/2 ≤ b.Q.curr ∧ (b.Q.curr:ℝ) ≤ 2*(b.P.curr:ℝ)^(1.72:ℝ) := by
  let p := (b.P.curr:ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp₀ := zero_lt_one.trans_le hp
  have hl : 1 ≤ p^(18/25:ℝ) := Real.one_le_rpow hp (by norm_num)
  obtain ⟨h₁,h₂⟩ := KAM.II.Jump.digit_floor_bounds _ hl
  have hPow : p^(18/25:ℝ)*p = p^(1.72:ℝ) := by
    calc
      _ = p^(18/25:ℝ)*p^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp₀]; norm_num
  have hu₁ := mul_le_mul_of_nonneg_right h₁ hp₀.le
  rw [div_mul_eq_mul_div,hPow] at hu₁
  have hu₂ := mul_le_mul_of_nonneg_right h₂ hp₀.le
  rw [hPow] at hu₂
  have hu : (b.U.curr:ℝ) ≤ p := Nat.cast_le.mpr b.P_valid.2
  have hp' : p ≤ p^(1.72:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ) ≤ 1.72)
  have hfloor := floorDigit_exact (b.P_valid.1.trans_le b.P_valid.2) (by norm_num : (0:ℝ)≤18/25)
  change p^(1.72:ℝ)/2 ≤ ((floorDigit b.P.curr (18/25)*b.P.curr+b.U.curr:ℕ):ℝ) ∧
    ((floorDigit b.P.curr (18/25)*b.P.curr+b.U.curr:ℕ):ℝ) ≤ 2*p^(1.72:ℝ)
  rw [hfloor,Nat.cast_add,Nat.cast_mul]
  change p^(1.72:ℝ)/2 ≤ (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+b.U.curr ∧
    (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+b.U.curr ≤ 2*p^(1.72:ℝ)
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) b.U.curr]

theorem Block.k_bounds (b : Block) : kStar b.P.curr/2 ≤ b.k ∧ (b.k:ℝ) ≤ 2*kStar b.P.curr := by
  have hp : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hh : 1 ≤ kStar (b.P.curr:ℝ) := Real.one_le_rpow hp (by norm_num [alpha])
  have h₁ := Nat.lt_floor_add_one (kStar (b.P.curr:ℝ)+1/2)
  have h₂ := Nat.floor_le (show 0 ≤ kStar (b.P.curr:ℝ)+1/2 by linarith)
  unfold Block.k
  constructor <;> linarith

theorem blocks_P_tendsto : Tendsto (fun j => ((blocks j).P.curr:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.cast_le.mpr (blocks j).P_valid.2) blocks_U_tendsto

theorem blocks_t_zero : Tendsto (fun j => (blocks j).t) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp blocks_P_tendsto

theorem cubic_bracket_eventually :
    ∀ᶠ j in atTop, (blocks j).P.curr ≤ (blocks j).k ∧ 8*(blocks j).k < (blocks j).Q.curr := by
  have ht₁ := (tendsto_rpow_atTop (show 0<alpha-1 by norm_num [alpha])).comp blocks_P_tendsto
  have ht₂ := (tendsto_rpow_atTop (show 0<(1.72:ℝ)-alpha by norm_num [alpha])).comp blocks_P_tendsto
  filter_upwards [tendsto_atTop.mp ht₁ 2,tendsto_atTop.mp ht₂ 33] with j h₁ h₂
  let b := blocks j
  let p := (b.P.curr:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  change 2 ≤ p^(alpha-1) at h₁
  change 33 ≤ p^((1.72:ℝ)-alpha) at h₂
  have hP := mul_le_mul_of_nonneg_left h₁ hp.le
  have hpow : p*p^(alpha-1)=p^alpha := by
    calc
      _ = p^(1:ℝ)*p^(alpha-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp,show (1:ℝ)+(alpha-1)=alpha by ring]
  rw [hpow] at hP
  have hQ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hp.le alpha)
  rw [← Real.rpow_add hp,show alpha+((1.72:ℝ)-alpha)=1.72 by ring] at hQ
  have hpositive := kStar_pos hp
  have hb₁ := b.k_bounds.1
  have hb₂ := b.k_bounds.2
  have hb₃ := b.Q_bounds.1
  change kStar p/2 ≤ b.k at hb₁
  change (b.k:ℝ) ≤ 2*kStar p at hb₂
  change p^(1.72:ℝ)/2 ≤ b.Q.curr at hb₃
  refine ⟨?_,?_⟩
  · have hh : p ≤ b.k := by unfold kStar at hb₁; linarith only [hP,hb₁]
    exact Nat.cast_le.mp (show ((blocks j).P.curr:ℝ) ≤ (blocks j).k from hh)
  · exact_mod_cast (show 8*(b.k:ℝ) < b.Q.curr by unfold kStar at hb₂ hpositive; linarith only [hQ,hb₂,hb₃,hpositive])

end KAM.III.History
