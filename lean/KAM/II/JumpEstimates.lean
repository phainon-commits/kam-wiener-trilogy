import KAM.II.JumpSchedule
import KAM.I.ConvergentBest

noncomputable section
namespace KAM.II.Jump
open I I.Strip

theorem digit_floor_bounds (x : ℝ) (hx : 1 ≤ x) :
    x/2 ≤ (⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ) ≤ x := by
  have h₁ : (1:ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx)
  have h₂ := Nat.lt_floor_add_one x
  exact ⟨by linarith, Nat.floor_le (zero_le_one.trans hx)⟩

theorem successor_on_jump (β A : ℝ) (hβ : 1 < β) (n : ℕ)
    (hn : Ready β A (trajectory β A n)) :
    ((trajectory β A n).curr:ℝ)^β/2 ≤ (trajectory β A (n+1)).curr ∧
      ((trajectory β A (n+1)).curr:ℝ) ≤ 2*((trajectory β A n).curr:ℝ)^β := by
  let p := (trajectory β A n).curr
  let v := (trajectory β A n).prev
  have hp : (1:ℝ) ≤ p := Nat.one_le_cast.mpr (by have := trajectory_lower β A n; dsimp [p]; omega)
  have hp' : (0:ℝ) < p := zero_lt_one.trans_le hp
  have hv : (v:ℝ) ≤ p := Nat.cast_le.mpr (trajectory_order β A n).2.2.2.le
  have hP : (1:ℝ) ≤ (p:ℝ)^(β-1) := Real.one_le_rpow hp (by linarith)
  obtain ⟨hl,hu⟩ := digit_floor_bounds _ hP
  have hD : jumpDigit β A (trajectory β A n) = ⌊(p:ℝ)^(β-1)⌋₊ := by
    rw [jumpDigit,if_pos hn,max_eq_right (Nat.floor_pos.mpr hP)]
  have hQ : ((trajectory β A (n+1)).curr:ℝ) = (⌊(p:ℝ)^(β-1)⌋₊:ℝ)*p+v := by
    rw [trajectory,jumpStep_curr,hD]
    push_cast
    rfl
  have hR : (p:ℝ)^(β-1)*(p:ℝ) = (p:ℝ)^β := by
    calc
      _ = (p:ℝ)^(β-1)*(p:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp',sub_add_cancel]
  have hlarge : (p:ℝ) ≤ (p:ℝ)^β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp hβ.le
  have hlow : ((p:ℝ)^(β-1)/2)*(p:ℝ) ≤ (⌊(p:ℝ)^(β-1)⌋₊:ℝ)*p :=
    mul_le_mul_of_nonneg_right hl hp'.le
  have hhigh : (⌊(p:ℝ)^(β-1)⌋₊:ℝ)*(p:ℝ) ≤ (p:ℝ)^(β-1)*p :=
    mul_le_mul_of_nonneg_right hu hp'.le
  rw [div_mul_eq_mul_div,hR] at hlow
  rw [hR] at hhigh
  rw [hQ]
  refine ⟨hlow.trans (le_add_of_nonneg_right (Nat.cast_nonneg v)),?_⟩
  linarith

theorem successor_off_jump (β A : ℝ) (n : ℕ) (hn : ¬Ready β A (trajectory β A n)) :
    ((trajectory β A (n+1)).curr:ℝ) ≤ 2*((trajectory β A n).curr:ℝ) := by
  rw [trajectory,jumpStep_curr,jumpDigit,if_neg hn,one_mul,Nat.cast_add,two_mul]
  have h : ((trajectory β A n).prev:ℝ) ≤ (trajectory β A n).curr :=
    Nat.cast_le.mpr (trajectory_order β A n).2.2.2.le
  linarith only [h]

theorem successor_all (β A : ℝ) (hβ : 1 < β) (n : ℕ) :
    ((trajectory β A (n+1)).curr:ℝ) ≤ 2*((trajectory β A n).curr:ℝ)^β := by
  by_cases hn : Ready β A (trajectory β A n)
  · exact (successor_on_jump β A hβ n hn).2
  · have hp : (1:ℝ) ≤ (trajectory β A n).curr :=
      Nat.one_le_cast.mpr (by have := trajectory_lower β A n; omega)
    have hlarge := Real.rpow_le_rpow_of_exponent_le hp hβ.le
    rw [Real.rpow_one] at hlarge
    exact (successor_off_jump β A n hn).trans (mul_le_mul_of_nonneg_left hlarge (by norm_num))

theorem tail_after_jump (β A : ℝ) (hβ : 1 < β) (hA : 2*β < A)
    (n : ℕ) (hn : Ready β A (trajectory β A n)) {j : ℕ} (hj : n+1 ≤ j) :
    ((trajectory β A j).curr:ℝ)^(-A)*((trajectory β A (j+1)).curr:ℝ)^2 ≤
      4*((trajectory β A (n+1)).curr:ℝ)^(2-A) := by
  let p := (trajectory β A j).curr
  let q := (trajectory β A (n+1)).curr
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr
    ((trajectory_order β A j).2.2.1.trans (trajectory_order β A j).2.2.2)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr
    ((trajectory_order β A (n+1)).2.2.1.trans (trajectory_order β A (n+1)).2.2.2)
  have hl : q ≤ (trajectory β A j).last := by
    unfold q
    rw [← trajectory_last_eq β A n hn]
    exact monotone_nat_of_le_succ (trajectory_last β A) hj
  have hpq : q ≤ p := trajectory_strict β A |>.monotone hj
  by_cases hJ : Ready β A (trajectory β A j)
  · have h := (successor_on_jump β A hβ j hJ).2
    have hpow : (p:ℝ)^(2*β-A) ≤ (q:ℝ)^(2-A) :=
      hJ.2.trans (Real.rpow_le_rpow_of_nonpos hq (Nat.cast_le.mpr hl) (by linarith))
    calc
      _ ≤ (p:ℝ)^(-A)*(2*(p:ℝ)^β)^2 := by gcongr
      _ = 4*(p:ℝ)^(2*β-A) := by
        rw [show (2*(p:ℝ)^β)^2 = 4*(p:ℝ)^(β+β) by
          rw [mul_pow,pow_two ((p:ℝ)^β),← Real.rpow_add hp]; norm_num]
        rw [mul_left_comm,← Real.rpow_add hp]
        congr 2
        ring
      _ ≤ _ := by gcongr
  · have h := successor_off_jump β A j hJ
    calc
      _ ≤ (p:ℝ)^(-A)*(2*(p:ℝ))^2 := by gcongr
      _ = 4*(p:ℝ)^(2-A) := by
        rw [show (2*(p:ℝ))^2 = 4*(p:ℝ)^(2:ℝ) by rw [Real.rpow_two]; ring,
          mul_left_comm, ← Real.rpow_add hp]
        congr 2; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hq (Nat.cast_le.mpr hpq) (by linarith)) (by norm_num)

theorem schedule_realized (β A : ℝ) :
    ∃ ω : ℝ, ∃ hω : Irrational ω, 0 < ω ∧ ω < 1 ∧
      ∀ n : ℕ, CF.den hω n = (trajectory β A n).prev ∧
        CF.den hω (n+1) = (trajectory β A n).curr := by
  obtain ⟨ω,hw,hp,hq,_,_,hD,hR⟩ := realizes_digits (jumpDigits β A) (jumpDigits_pos β A)
  refine ⟨ω,hw,hp,hq,?_⟩
  intro n
  induction n with
  | zero => exact ⟨CF.den_zero hw, hD⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show n+1+1=n+2 by omega,hR n,ih.1,ih.2]
    rfl

end KAM.II.Jump



