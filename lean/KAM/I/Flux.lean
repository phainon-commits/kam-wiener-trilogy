import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Flux and cancellation for an inverse change of parameter.
No derivative of the force occurs. -/

namespace KAM.I.Flux

section
variable {K : Type*} [Field K]

def defect (ω : K) (F h : K → K) (x : K) : K :=
  h (x + ω) + h (x - ω) - 2 * h x - F (h x)

def balance (ω : K) (a w : K → K) (y : K) : K :=
  a (y + ω) * (w (y + ω) - w y) + a (y - ω) * (w (y - ω) - w y)

/-- The constant in the first-order flux disappears on taking its difference.
The final gauge is arbitrary. -/
theorem balance_of_differences {ω c : K} {a w z E : K → K}
    (ha : ∀ x, a x ≠ 0)
    (hz : ∀ x, z x - z (x - ω) = -(a x * E x))
    (hw : ∀ x, w (x + ω) - w x = (z x + c) / (a x * a (x + ω)))
    (m y : K) : balance ω a (fun x => w x - m) y = -E y := by
  have hp := (eq_div_iff (mul_ne_zero (ha _) (ha _))).mp (hw y)
  have hm := (eq_div_iff (mul_ne_zero (ha _) (ha _))).mp (hw (y - ω))
  rw [sub_add_cancel] at hm
  apply mul_left_cancel₀ (ha y)
  unfold balance
  linear_combination hp - hm + hz y

def delta (φ : K → K) (x s : K) := φ (x + s) - (φ x + s)

theorem delta_eq {φ w : K → K} (hi : ∀ x, φ x - w (φ x) = x) (x s : K) :
    delta φ x s = w (φ x + s + delta φ x s) - w (φ x) := by
  unfold delta
  rw [add_sub_cancel]
  linear_combination hi (x + s) - hi x

def rem (f : K → K) (x d b : K) : K := f (x + d) - f x - b * d

/-- One common denominator for the two translation errors. -/
theorem cancellation {φ w h F a : K → K} {ω : K} (hi : ∀ x, φ x - w (φ x) = x)
    (hb : ∀ y, balance ω a w y = -defect ω F h y) (x b : K) :
    (1-b) * defect ω F (h ∘ φ) x =
      -b * defect ω F h (φ x) +
      a (φ x + ω) * rem w (φ x + ω) (delta φ x ω) b +
      a (φ x - ω) * rem w (φ x - ω) (delta φ x (-ω)) b +
      (1-b) * (rem h (φ x + ω) (delta φ x ω) (a (φ x + ω)) +
        rem h (φ x - ω) (delta φ x (-ω)) (a (φ x - ω))) := by
  have he := hb (φ x)
  unfold balance defect at he
  simp only [defect, Function.comp_apply, rem, delta, ← sub_eq_add_neg, add_sub_cancel]
  simp only [sub_eq_add_neg] at he ⊢
  have hp := hi (x + ω)
  have hm := hi (x + -ω)
  have h0 := hi x
  linear_combination he + a (φ x + ω) * (hp - h0) + a (φ x + -ω) * (hm - h0)

end

end KAM.I.Flux
