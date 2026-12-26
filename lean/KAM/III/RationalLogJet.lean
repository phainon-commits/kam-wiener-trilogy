import KAM.III.RationalChordGeometry

noncomputable section
namespace KAM.III
open Set

theorem rational_quadratic_from_lipschitz_deriv {f d : ℝ → ℝ} {u s M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, |d x-d u| ≤ M* |x-u|) :
    |f (u+s)-f u-d u*s| ≤ M*s^2 := by
  let F := fun x => f x-d u*(x-u)
  have hF (x : ℝ) : HasDerivAt F (d x-d u) x := by
    have H := (hf x).sub (((hasDerivAt_id x).sub_const u).const_mul (d u))
    change HasDerivAt F (d x-d u*1) x at H
    simpa only [mul_one] using H
  have hB (x : ℝ) (hx : x ∈ Icc (min u (u+s)) (max u (u+s))) :
      |d x-d u| ≤ M* |s| := by
    refine (hd x).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact abs_le.mpr ⟨by linarith [(le_min (show u-|s| ≤ u by linarith [abs_nonneg s])
      (show u-|s| ≤ u+s by linarith [neg_le_abs s])).trans hx.1],
      by linarith [hx.2.trans (max_le (show u ≤ u+|s| by linarith [abs_nonneg s])
      (show u+s ≤ u+|s| by linarith [le_abs_self s]))]⟩
  have hTotal : |F (u+s)-F u| ≤ M*s^2 := by
    rcases le_total u (u+s) with h|h
    · have H := signed_secant h (fun t _ => hF t) (fun t ht =>
        abs_le.mp (hB t ⟨(min_le_left _ _).trans ht.1,ht.2.trans (le_max_right _ _)⟩))
      have H' : |F (u+s)-F u| ≤ M* |s| *(u+s-u) := abs_le.mpr ⟨by linarith [H.1],H.2⟩
      refine H'.trans_eq ?_
      rw [abs_of_nonneg (show 0 ≤ s by linarith)]
      ring
    · have H := signed_secant h (fun t _ => hF t) (fun t ht =>
        abs_le.mp (hB t ⟨(min_le_right _ _).trans ht.1,ht.2.trans (le_max_left _ _)⟩))
      have H' : |F u-F (u+s)| ≤ M* |s| *(u-(u+s)) := abs_le.mpr ⟨by linarith [H.1],H.2⟩
      rw [abs_sub_comm (F (u+s)) (F u)]
      refine H'.trans_eq ?_
      rw [abs_of_nonpos (show s ≤ 0 by linarith)]
      ring
  change |f (u+s)-d u*((u+s)-u)-(f u-d u*(u-u))| ≤ M*s^2 at hTotal
  have he : f (u+s)-d u*((u+s)-u)-(f u-d u*(u-u))=f (u+s)-f u-d u*s := by ring
  rwa [he] at hTotal

theorem rational_log_jet {ψ' ψ'' ψ''' : ℝ → ℝ}
    (h₀ : ∀ x, 0 < ψ' x) (h₁ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (h₂ : ∀ x, HasDerivAt ψ'' (ψ''' x) x) (x : ℝ) :
    HasDerivAt (fun y => Real.log (ψ' y)) (ψ'' x/ψ' x) x ∧
      HasDerivAt (fun y => ψ'' y/ψ' y)
        ((ψ''' x*ψ' x-(ψ'' x)^2)/(ψ' x)^2) x := by
  refine ⟨(h₁ x).log (h₀ x).ne',?_⟩
  have H := (h₂ x).div (h₁ x) (h₀ x).ne'
  change HasDerivAt (fun y => ψ'' y/ψ' y)
    ((ψ''' x*ψ' x-ψ'' x*ψ'' x)/(ψ' x)^2) x at H
  simpa only [pow_two] using H

end KAM.III
