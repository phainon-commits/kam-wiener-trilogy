import KAM.III.PairCubicLaw
import KAM.III.SlowMain
import KAM.III.HighPrefix

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow

structure Realization {ω : ℝ} (hw : Irrational ω) : Prop where
  initial : CF.den hw 1=1
  recurrence : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i
  before : ∀ j, (blocks j).before =
    ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩

variable {ω : ℝ} {hw : Irrational ω} (h : Realization hw)

include h

theorem Realization.data : Assumptions ω 2 1 r 0 :=
  ⟨hw,by norm_num,by norm_num,history_dioph hw h.initial h.recurrence h.before,
    by norm_num [r],le_rfl,by norm_num [r]⟩

omit h in
theorem realized : ∃ ω : ℝ, ∃ hw : Irrational ω, Realization hw := by
  obtain ⟨ω,hw,hi,hr,hb⟩ := history_realized
  exact ⟨ω,hw,⟨hi,hr,hb⟩⟩

theorem Realization.U (j : ℕ) : (blocks j).U.curr = CF.den hw (uIndex j) :=
  congrArg DenState.curr (block_U hw h.recurrence h.before j)

theorem Realization.P (j : ℕ) : (blocks j).P.curr = CF.den hw (uIndex j+1) :=
  (block_PQ hw h.recurrence h.before j).1

theorem Realization.Q (j : ℕ) : (blocks j).Q.curr = CF.den hw (uIndex j+2) :=
  (block_PQ hw h.recurrence h.before j).2

theorem Realization.previous (j : ℕ) :
    (blocks j).before.curr = CF.den hw (words j).length := congrArg DenState.curr (h.before j)

omit h in
theorem Realization.quiet_one (j i : ℕ) (hq : (blocks j).loud=false)
    (hi : (words j).length ≤ i) (hi' : i < uIndex j) : historyDigit i=1 := by
  let b := blocks j
  have hU : uIndex j=(words j).length+b.wait := by simp [uIndex,Block.toU,b,hq]
  rw [hU] at hi'
  have he : (words j).length+(i-(words j).length)=i := Nat.add_sub_of_le hi
  rw [← he,wait_digit j _ (by change i-(words j).length < b.wait; omega)]

theorem Realization.quiet_ordinary (j i : ℕ) (hq : (blocks j).loud=false)
    (hi : (words j).length ≤ i) (hi' : i < uIndex j) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ) := by
  have hn : 1 ≤ i := by have := words_length j; omega
  have hh := h.recurrence (i-1)
  rw [show i-1+2=i+1 by omega,show i-1+1=i by omega,Realization.quiet_one j i hq hi hi',one_mul] at hh
  rw [hh,Nat.cast_add,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))

theorem Realization.past_moment_quiet (j i : ℕ) (hq : (blocks j).loud=false)
    (hi : i < uIndex j) {d δ : ℝ} (hb : budget d δ)
    (hd : d=1 ∨ 0.01 ≤ δ) :
    (CF.den hw (i+1):ℝ)^2 ≤ 16*((blocks j).P.curr:ℝ)^δ*(CF.den hw i:ℝ)^(r-d) := by
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let q := (CF.den hw i:ℝ)
  let y := (CF.den hw (i+1):ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hq₁ : 1 ≤ q := Fixed.Pge hw i
  have hq₀ := zero_lt_one.trans_le hq₁
  have hy : 0 ≤ y := by positivity
  by_cases he : (words j).length ≤ i
  · apply ordinary_power hp hq₁ hy hb _ (h.quiet_ordinary j i hq he hi)
    have hh : q ≤ b.U.curr := by rw [h.U j]; exact Nat.cast_le.mpr (den_mono hw hi.le)
    exact (pow_le_pow_left₀ hq₀.le hh 2).trans b.P_ge_square
  rcases hd with rfl|hd
  · have hcap : y ≤ 2*q^(2:ℝ) := by
      rcases Nat.eq_zero_or_pos i with rfl|hi₀
      · unfold y q
        rw [CF.den_zero,h.initial]
        norm_num
      · exact history_step_bound hw h.recurrence h.before hi₀
    have hq' : q^(4:ℝ) ≤ q^(r-1) := Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num [r])
    have hδ : 1 ≤ p^δ := Real.one_le_rpow hp hb.2.2.1
    calc
      y^2 ≤ (2*q^(2:ℝ))^2 := pow_le_pow_left₀ hy hcap 2
      _ = 4*q^(4:ℝ) := by rw [show (4:ℝ)=2+2 by norm_num,Real.rpow_add hq₀,Real.rpow_two]; ring
      _ ≤ (16*p^δ)*q^(r-1) :=
        mul_le_mul (by linarith only [hδ] : (4:ℝ) ≤ 16*p^δ) hq' (by positivity) (by positivity)
  · have hy' : y ≤ p^(0.005:ℝ) := calc
      y ≤ (b.before.curr:ℝ) := by
        rw [h.previous j]
        exact Nat.cast_le.mpr (den_mono hw (Nat.succ_le_of_lt (lt_of_not_ge he)))
      _ ≤ _ := b.previous_bound
    have hpow := pow_le_pow_left₀ hy hy' 2
    rw [← Real.rpow_two (p^(0.005:ℝ)),← Real.rpow_mul (zero_le_one.trans hp),
      show (0.005:ℝ)*2=0.01 by norm_num] at hpow
    have h₂ := Real.rpow_le_rpow_of_exponent_le hp hd
    have h₃ : 1 ≤ q^(r-d) := Real.one_le_rpow hq₁ (by linarith only [hb.2.1,show 4≤r by norm_num [r]])
    calc
      y^2 ≤ p^δ := hpow.trans h₂
      _ ≤ 16*p^δ := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃

end KAM.III.History
