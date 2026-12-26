import KAM.III.FlowUniform

/-! Pointwise power bounds with an explicit allowance for fixed factors. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter

structure Under (p x a : ℝ) : Prop where
  one : 1 ≤ p
  nn : 0 ≤ x
  le : x ≤ p^a

namespace Under

variable {p x y a b c : ℝ}

theorem pos (h : Under p x a) : 0 < p := zero_lt_one.trans_le h.one
theorem relax (h : Under p x a) (hb : a ≤ b) : Under p x b :=
  ⟨h.one,h.nn,h.le.trans (Real.rpow_le_rpow_of_exponent_le h.one hb)⟩

theorem lower (h : Under p x a) (hy : 0 ≤ y) (hl : y ≤ x) : Under p y a :=
  ⟨h.one,hy,hl.trans h.le⟩

theorem mul (h : Under p x a) (g : Under p y b) : Under p (x*y) (a+b) :=
  ⟨h.one,mul_nonneg h.nn g.nn,by
    rw [Real.rpow_add h.pos]
    exact mul_le_mul h.le g.le g.nn (Real.rpow_nonneg h.pos.le _)⟩

theorem power (hp : 1 ≤ p) (a : ℝ) : Under p (p^a) a :=
  ⟨hp,Real.rpow_nonneg (zero_le_one.trans hp) _, le_rfl⟩

theorem base (hp : 1 ≤ p) : Under p p 1 :=
  ⟨hp,zero_le_one.trans hp,by rw [Real.rpow_one]⟩

theorem div (h : Under p x a) (b : ℝ) : Under p (x/p^b) (a-b) := by
  rw [div_eq_mul_inv,← Real.rpow_neg h.pos.le,sub_eq_add_neg]
  exact h.mul (power h.one _)

theorem pow (h : Under p x a) (n : ℕ) : Under p (x^n) (a*n) := by
  refine ⟨h.one,pow_nonneg h.nn _,?_⟩
  rw [Real.rpow_mul h.pos.le,Real.rpow_natCast]
  exact pow_le_pow_left₀ h.nn h.le _

theorem plus (h : Under p x a) (g : Under p y b) (hc : Under p 2 c) :
    Under p (x+y) (c + max a b) := by
  apply (hc.mul (power h.one (max a b))).lower (add_nonneg h.nn g.nn)
  rw [two_mul]
  exact add_le_add (h.relax (le_max_left _ b)).le (g.relax (le_max_right a _)).le

theorem small (h : Under p x a) (ha : a ≤ 0) : x ≤ 1 :=
  h.le.trans (Real.rpow_le_one_of_one_le_of_nonpos h.one ha)

theorem late (hx : 0 ≤ x) (ha : 0 < a) : ∀ᶠ p : ℝ in atTop, Under p x a := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ha).eventually
    (eventually_ge_atTop x)] with p h₁ h₂ using ⟨h₁,hx,h₂⟩

theorem gamma (hp : 1 ≤ p) (ht : 0 ≤ x) (ht' : x ≤ 1) :
    Under p (High.gamma p x) (-2.5049499) := by
  have h₀ := zero_lt_one.trans_le hp
  refine ⟨hp,gamma_nn h₀ ht,?_⟩
  rw [High.gamma,High.H,← Real.rpow_mul h₀.le,
    show (0.49999:ℝ) * -r = -2.5049499 by norm_num [r]]
  exact mul_le_of_le_one_left (by positivity) ht'

theorem pair {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
    Under (h.P j) (h.U j) 0.5 := by
  refine ⟨Nat.one_le_cast.mpr (SparsePairs.den_pos hw _),Nat.cast_nonneg _,?_⟩
  rw [show (0.5:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  exact Real.le_sqrt (by positivity) (by positivity) |>.mpr (by exact_mod_cast (h.P_bounds j).1)

end Under
end KAM.III.Flow
