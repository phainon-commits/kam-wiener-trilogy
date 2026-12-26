import KAM.III.PairLoudPowerInverse

noncomputable section
namespace KAM.III.History.Loud
open Set

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem small_profile_injective (n : ℕ) {v : E → ℝ} {B : ℝ} (ν : E)
    (hv : IteratedBudget (n+1) B v) (hsmall : B*‖ν‖ ≤ 1/2) :
    Function.Injective (fun x => x+v x • ν) := by
  have hd := hv.1.differentiable (by norm_cast)
  have hNorm (x : E) : ‖fderiv ℝ v x‖ ≤ B := by
    have h := hv.2 1 (by omega) x
    rwa [norm_iteratedFDeriv_one] at h
  have hLine (x : E) (t : ℝ) :
      |v (x+t • ν)-v x| ≤ |t|/2 := by
    have hh (q : ℝ) : HasDerivAt (fun t => v (x+t • ν)) (fderiv ℝ v (x+q • ν) ν) q := by
      apply (hd _).hasFDerivAt.comp_hasDerivAt q
      simpa only [id_eq,one_smul] using ((hasDerivAt_id q).smul_const ν |>.const_add x)
    have H := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hh x).hasDerivWithinAt)
      (fun q _ => (((fderiv ℝ v _).le_opNorm ν).trans
        (mul_le_mul_of_nonneg_right (hNorm _) (norm_nonneg _))).trans hsmall)
      (mem_univ (0:ℝ)) (mem_univ t)
    simpa only [Real.norm_eq_abs,zero_smul,add_zero,sub_zero,div_eq_mul_inv,one_div,one_mul,mul_comm] using H
  intro x y hEq
  have hEq' : y=x+(v x-v y) • ν := by
    change x+v x • ν = y+v y • ν at hEq
    rw [sub_smul, ← add_sub_assoc, hEq, add_sub_cancel_right]
  have H := hLine x (v x-v y)
  rw [← hEq',abs_sub_comm (v y) (v x)] at H
  have hV : v x=v y :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [H]) (abs_nonneg _)))
  rw [hV,sub_self,zero_smul,add_zero] at hEq'
  exact hEq'.symm

theorem inverse_shift_left_of_budget (n : ℕ) {v s : E → ℝ} {B : ℝ} (ν : E)
    (hv : IteratedBudget (n+1) B v) (hsmall : B*‖ν‖ ≤ 1/2)
    (hs : ∀ x, s x = -v (inverseShift ν s x)) (x : E) :
    (x+v x • ν)+s (x+v x • ν) • ν=x := by
  let T (x : E) := x+v x • ν
  have hInj := small_profile_injective n ν hv hsmall
  have hRight (x : E) : T (inverseShift ν s x)=x := by
    unfold T inverseShift
    have h := hs x
    unfold inverseShift at h
    rw [show v (x+s x • ν)= -s x by linarith only [h],neg_smul]
    abel
  exact hInj (hRight (T x))

end
end KAM.III.History.Loud
