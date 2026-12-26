import KAM.I.NewtonTube

/-! Relative flux of two physical prefixes on the same complex strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

variable {ρ M N B : ℝ} {u a b c : ℂ → ℂ} {x y d e : ℂ}

theorem tube_add {r R : ℝ} (hx : x ∈ tube r) (hd : ‖d‖ ≤ R) :
    x+d ∈ tube (r+R) := by
  exact (abs_add_le (x.im) (d.im)).trans (add_le_add hx ((Complex.abs_im_le_norm _).trans hd))

structure C3 (u a b c : ℂ → ℂ) (ρ M N : ℝ) : Prop where
  first : ∀ z ∈ tube (4*ρ), HasDerivAt u (a z) z
  second : ∀ z ∈ tube (4*ρ), HasDerivAt a (b z) z
  third : ∀ z ∈ tube (4*ρ), HasDerivAt b (c z) z
  nn : 0 ≤ M
  pos : 0 ≤ N
  curvature : ∀ z ∈ tube (4*ρ), ‖b z‖ ≤ M
  jerk : ∀ z ∈ tube (4*ρ), ‖c z‖ ≤ N

theorem in4 (hx : x ∈ tube (2*ρ)) : x ∈ tube (4*ρ) := by
  change |x.im| ≤ 2*ρ at hx
  exact hx.trans (by linarith [abs_nonneg (x.im)])

theorem add4 (hx : x ∈ tube (2*ρ)) (hd : ‖d‖ ≤ 2*ρ) :
    x+d ∈ tube (4*ρ) := by
  rw [show (4:ℝ)*ρ = 2*ρ+2*ρ by ring]
  exact tube_add hx hd

theorem C3.rem_bound (h : C3 u a b c ρ M N)
    (hx : x ∈ tube (2*ρ)) (hd : ‖d‖ ≤ 2*ρ) (hb : ‖d‖ ≤ B) :
    ‖rem u x d (a x)‖ ≤ M*B^2 := by
  have hh := taylor (tube_convex _) h.first h.second h.curvature h.nn (in4 hx) (add4 hx hd)
    (show ‖a x-a x‖ ≤ 0 by simp)
  rw [add_zero,mul_assoc,← pow_two] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) h.nn)

theorem C3.rem_base (h : C3 u a b c ρ M N)
    (hx : x ∈ tube (2*ρ)) (hy : y ∈ tube (2*ρ)) (hd : ‖d‖ ≤ 2*ρ) (hb : ‖d‖ ≤ B) :
    ‖rem u x d (a x) - rem u y d (a y)‖ ≤ N*B^2*‖x-y‖ := by
  have hs (z) (hz : z ∈ tube (2*ρ)) :
      HasDerivAt (fun w => rem u w d (a w)) (rem a z d (b z)) z := by
    have he := (((h.first _ (add4 hz hd)).comp z ((hasDerivAt_id' z).add_const d)).sub
      (h.first z (in4 hz))).sub ((h.second z (in4 hz)).mul_const d)
    simp only [mul_one] at he
    exact he
  have ht (z) (hz : z ∈ tube (2*ρ)) : ‖rem a z d (b z)‖ ≤ N*B^2 := by
    have hh := taylor (tube_convex _) h.second h.third h.jerk h.pos (in4 hz) (add4 hz hd)
      (show ‖b z-b z‖ ≤ 0 by simp)
    rw [add_zero,mul_assoc,← pow_two] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) h.pos)
  exact increment (tube_convex _) hs ht hy hx

theorem C3.rem_edge (h : C3 u a b c ρ M N)
    (hx : x ∈ tube (2*ρ)) (hd : ‖d‖ ≤ 2*ρ) (he : ‖e‖ ≤ 2*ρ)
    (hb : ‖d‖ ≤ B) (hb' : ‖e‖ ≤ B) :
    ‖rem u x d (a x) - rem u x e (a x)‖ ≤ 3*M*B*‖d-e‖ := by
  have hz := add4 hx he
  have hm := increment (tube_convex _) h.second h.curvature (in4 hx) hz
  rw [add_sub_cancel_left] at hm
  have hh := taylor (tube_convex _) h.first h.second h.curvature h.nn hz
    (show x+e+(d-e) ∈ tube (4*ρ) by rw [show x+e+(d-e)=x+d by ring]; exact add4 hx hd) hm
  have hq : rem u (x+e) (d-e) (a x) = rem u x d (a x) - rem u x e (a x) := by
    unfold rem
    rw [show x+e+(d-e)=x+d by ring]
    ring
  rw [hq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← mul_add,show 3*M*B=M*(B+B+B) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add ((norm_sub_le ..).trans (add_le_add hb hb')) hb') h.nn

theorem C3.rem_change (h : C3 u a b c ρ M N)
    (hx : x ∈ tube (2*ρ)) (hy : y ∈ tube (2*ρ))
    (hd : ‖d‖ ≤ 2*ρ) (he : ‖e‖ ≤ 2*ρ) (hb : ‖d‖ ≤ B) (hb' : ‖e‖ ≤ B) :
    ‖rem u x d (a x) - rem u y e (a y)‖ ≤ 3*M*B*‖d-e‖ + N*B^2*‖x-y‖ :=
  by
    rw [← sub_add_sub_cancel (rem u x d (a x)) (rem u x e (a x)) (rem u y e (a y))]
    exact (norm_add_le _ _).trans (add_le_add (h.rem_edge hx hd he hb hb') (h.rem_base hx hy he hb'))

end KAM.III.Flow
