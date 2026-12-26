import KAM.III.FlowOrbit
import KAM.I.ConvergentBest

/-! A real difference quotient recovers a derivative on the fast lattice with a controlled Taylor error. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

open scoped ComplexConjugate
open Filter

variable {F G H : ℝ → ℝ} {x δ : ℝ}

theorem tangent (hf : ∀ t, HasDerivAt F (G t) t) (hg : ∀ t, HasDerivAt G (H t) t)
    (hB : ∀ t, |H t| ≤ b) (hd : δ ≠ 0) (hA : |F (x+δ)-F x| ≤ a) :
    |G x| ≤ a/|δ| + b*|δ| := by
  let J := fun y => F y - G x * y
  have hJ (t : ℝ) : HasDerivAt J (G t-G x) t := by
    simpa only [mul_one] using! (hf t).sub ((hasDerivAt_id' t).const_mul (G x))
  have hb := (abs_nonneg _).trans (hB x)
  have hr (t : ℝ) (ht : t ∈ Metric.closedBall x |δ|) : ‖G t-G x‖ ≤ b*|δ| := by
    have hs : |t-x| ≤ |δ| := by simpa [Real.dist_eq] using ht
    rw [Real.norm_eq_abs]
    exact (History.Flux.displacement_lipschitz hg hB _ _).trans
      (mul_le_mul_of_nonneg_left hs hb)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=J) (f':=fun t => G t-G x) (fun t _ => (hJ t).hasDerivWithinAt) hr
    (convex_closedBall x |δ|) (Metric.mem_closedBall_self (abs_nonneg _))
    (show x+δ ∈ Metric.closedBall x |δ| by simp)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left] at h
  have he : |G x| * |δ| ≤ a + b * |δ| * |δ| := by
    rw [← abs_mul, show G x*δ = F (x+δ)-F x-(J (x+δ)-J x) by unfold J; ring]
    exact (abs_sub ..).trans (add_le_add hA h)
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr hd)).mp
  rw [add_mul,div_mul_cancel₀ _ (abs_pos.mpr hd).ne']
  exact he

def cellError (u : CF.Pair ω) := ω-(u.p:ℝ)/u.q

theorem cell_error (u : CF.Pair ω) : |cellError u| = u.x/u.q := by
  have hh := congrArg (fun r : ℝ => |r|) u.left
  change |(u.ε:ℝ)*(_-_)| = |u.x| at hh
  rw [abs_mul,abs_of_pos u.xp,show |(u.ε:ℝ)|=1 by exact_mod_cast u.sign,one_mul] at hh
  rw [cellError, ← hh,← abs_of_pos u.qpos,← abs_div,abs_of_pos u.qpos]
  congr 1
  have h := u.qpos
  field_simp

theorem shift_gain (u : CF.Pair ω)
    (hf : ∀ t, HasDerivAt F (G t) t) (hg : ∀ t, HasDerivAt G (H t) t)
    (hB : ∀ t, |H t| ≤ b) (hA : ∀ t, |F (t+ω)-F t| ≤ a)
    (hF : Function.Periodic F (1/u.q)) (x : ℝ) :
    |G x| ≤ 2*u.q*u.Q*a + b/(u.q*u.Q:ℝ) := by
  have hh : F (x+cellError u) = F (x+ω) := by
    rw [cellError,← add_sub_assoc,← mul_one_div]
    simpa only [zsmul_eq_mul] using hF.sub_zsmul_eq (x:=x+ω) u.p
  have hq := u.qpos
  have hQ := u.Qpos
  have hx := u.xp
  have hd : cellError u ≠ 0 := abs_pos.mp (by rw [cell_error]; positivity)
  have he : |F (x+cellError u)-F x| ≤ a := by rw [hh]; exact hA x
  refine (tangent hf hg hB hd he).trans ?_
  rw [cell_error]
  have ha := (abs_nonneg _).trans he
  have hb := (abs_nonneg _).trans (hB x)
  have hl : 1 ≤ 2*(u.Q:ℝ)*u.x := by
    have hq' : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
    nlinarith only [u.x_lower,mul_le_mul_of_nonneg_right hq' hx.le]
  refine add_le_add ?_ ?_
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hl ha]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left u.x_upper.le hb]

end KAM.III.Lattice
