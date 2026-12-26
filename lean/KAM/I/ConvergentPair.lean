import KAM.I.Arithmetic

/-! Consecutive regular continued fractions computed by Euclidean division
of the signed errors. We retain the possible initial pair (1,1) until
we form the half-open denominator intervals. -/
noncomputable section
namespace KAM.I.CF

structure Pair (ω : ℝ) where
  p : ℤ
  q : ℕ
  P : ℤ
  Q : ℕ
  ε : ℤ
  x : ℝ
  y : ℝ
  hq : 1 ≤ q
  hQ : q ≤ Q
  sign : |ε| = 1
  hy : 0 < y
  hyx : y < x
  left : (ε:ℝ)*(q*ω-p) = x
  right : (ε:ℝ)*(P-Q*ω) = y
  det : Q*x+q*y=1

variable {ω : ℝ}

def firstTail (ω : ℝ) : ℝ := 1 / (ω - ⌊ω⌋)

def first (hω : Irrational ω) : Pair ω := by
  let r := ω - (⌊ω⌋:ℝ)
  have hr : 0 < r := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (hω.ne_int _).symm)
  have hr' : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  let a := ⌊firstTail ω⌋₊
  have ha : 1 ≤ a := Nat.floor_pos.mpr ((one_le_div hr).mpr hr'.le)
  have h₁ : (a:ℝ)*r ≤ 1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 1/r))
  have h₂ : 1 < ((a:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  let b := (a:ℤ)*⌊ω⌋+1
  have hb : (b:ℝ)-(a:ℝ)*ω = 1-a*r := by
    unfold b r
    push_cast
    ring
  have hp : 0 < 1-(a:ℝ)*r := by
    apply lt_of_le_of_ne (sub_nonneg.mpr h₁)
    intro he
    have he' : (a:ℝ)*ω = b := by linarith
    exact (hω.natCast_mul (by omega : a ≠ 0)).ne_int b he'
  refine ⟨⌊ω⌋,1,b,a,1,r,1-(a:ℝ)*r,le_rfl,ha,by norm_num,hp,
    by linarith,?_,?_,?_⟩
  · simp [r]
  · simpa using hb
  · push_cast
    ring

namespace Pair

variable (u : Pair ω)

theorem xp : 0 < u.x := u.hy.trans u.hyx

theorem qpos : 0 < (u.q:ℝ) := by exact_mod_cast u.hq
theorem Qpos : 0 < (u.Q:ℝ) := by exact_mod_cast u.hq.trans u.hQ

theorem esign : |(u.ε:ℝ)| = 1 := by exact_mod_cast u.sign

def tail : ℝ := u.x / u.y
def digit : ℕ := ⌊u.tail⌋₊

theorem digit_pos : 1 ≤ u.digit :=
  Nat.floor_pos.mpr ((one_le_div u.hy).mpr u.hyx.le)

theorem digit_low : u.digit * u.y ≤ u.x :=
  (le_div_iff₀ u.hy).mp (Nat.floor_le (div_pos u.xp u.hy).le)

theorem digit_high : u.x < ((u.digit:ℝ)+1)*u.y :=
  (div_lt_iff₀ u.hy).mp (Nat.lt_floor_add_one _)

def step (hω : Irrational ω) : Pair ω := by
  let a := u.digit
  let p : ℤ := a * u.P + u.p
  let q : ℕ := a * u.Q + u.q
  have hq : u.Q < q := by
    have hm : u.Q ≤ a * u.Q := Nat.le_mul_of_pos_left _ u.digit_pos
    unfold q
    have := u.hq
    omega
  have he : ((-u.ε:ℤ):ℝ)*((p:ℝ)-q*ω) = u.x-a*u.y := by
    unfold p q
    push_cast
    rw [← u.left, ← u.right]
    ring
  have hp : 0 < u.x-a*u.y := by
    apply lt_of_le_of_ne (sub_nonneg.mpr u.digit_low)
    intro hz
    have hn := (hω.natCast_mul (show q ≠ 0 by omega)).ne_int p
    have hs : ((-u.ε:ℤ):ℝ) ≠ 0 := by
      rw [Int.cast_neg]
      exact neg_ne_zero.mpr (abs_pos.mp (by rw [u.esign]; norm_num))
    exact mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm hn)) (he.trans hz.symm)
  refine ⟨u.P,u.Q,p,q,-u.ε,u.y,u.x-a*u.y,u.hq.trans u.hQ,hq.le,
    by rw [abs_neg,u.sign],hp,?_,?_,he,?_⟩
  · have h : u.x < ((a:ℝ)+1)*u.y := u.digit_high
    linarith
  · rw [Int.cast_neg, ← u.right]; ring
  · unfold q
    push_cast
    linear_combination u.det

theorem step_strict (hω : Irrational ω) : u.Q < (u.step hω).Q := by
  change u.Q < u.digit * u.Q + u.q
  have hh : u.Q ≤ u.digit * u.Q := Nat.le_mul_of_pos_left _ u.digit_pos
  have := u.hq
  omega

theorem tail_step (hω : Irrational ω) :
    (u.step hω).tail = 1/(u.tail-⌊u.tail⌋₊) := by
  change u.y / (u.x-u.digit*u.y) = 1/(u.x/u.y-(u.digit:ℝ))
  rw [div_sub' u.hy.ne', one_div, inv_div, mul_comm u.y]

end Pair

def pair (hω : Irrational ω) : ℕ → Pair ω
  | 0 => first hω
  | n+1 => (pair hω n).step hω

def den (hω : Irrational ω) (n : ℕ) : ℕ := (pair hω n).q
def num (hω : Irrational ω) (n : ℕ) : ℤ := (pair hω n).p

@[simp] theorem den_zero (hω : Irrational ω) : den hω 0 = 1 := rfl
@[simp] theorem num_zero (hω : Irrational ω) : num hω 0 = ⌊ω⌋ := rfl
theorem den_succ (hω : Irrational ω) (n : ℕ) : den hω (n+1) = (pair hω n).Q := rfl
theorem num_succ (hω : Irrational ω) (n : ℕ) : num hω (n+1) = (pair hω n).P := rfl

theorem regular_recurrence (hω : Irrational ω) :
    den hω 1 = ⌊firstTail ω⌋₊ ∧
    num hω 1 = ⌊firstTail ω⌋₊ * ⌊ω⌋ + 1 ∧
    ∀ n, (pair hω (n+1)).tail = 1/((pair hω n).tail-⌊(pair hω n).tail⌋₊) ∧
      den hω (n+2) = ⌊(pair hω n).tail⌋₊ * den hω (n+1) + den hω n ∧
      num hω (n+2) = ⌊(pair hω n).tail⌋₊ * num hω (n+1) + num hω n :=
  ⟨rfl,rfl,fun n => ⟨(pair hω n).tail_step hω,rfl,rfl⟩⟩

theorem first_tail_step (hω : Irrational ω) :
    (pair hω 0).tail = 1 / (firstTail ω-⌊firstTail ω⌋₊) := by
  have hr : 0 < ω - (⌊ω⌋:ℝ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (hω.ne_int _).symm)
  let a := ⌊firstTail ω⌋₊
  change (ω-(⌊ω⌋:ℝ)) / (1-a*(ω-(⌊ω⌋:ℝ))) = 1 / (1/(ω-(⌊ω⌋:ℝ))-(a:ℝ))
  rw [div_sub' hr.ne', one_div, inv_div, mul_comm _ (a:ℝ)]

end KAM.I.CF
