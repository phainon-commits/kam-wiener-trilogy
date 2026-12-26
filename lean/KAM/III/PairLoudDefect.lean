import KAM.III.PairLoudPowers

/-! Algebraic part of the two edge cancellations in the physical force. -/
noncomputable section
namespace KAM.III.History.Loud

/-- The defect is the sum of two Taylor remainders and two linear edges. -/
theorem defect_balance {D D₀ ap am dp dm rp rm : ℝ}
    (h : D=D₀+ap*dp+am*dm+rp+rm) :
    D-D₀=am*(dp+dm)+(ap-am)*dp+rp+rm := by rw [h]; ring

/-- The first-order correction for each of the two slow frequencies removes
the corresponding contribution of the same signed fast edge. -/
theorem force_cancellation {D D₀ Δv RD RB S Δd Jd Jb E Ap Am dp dm d rp rm : ℝ}
    {eD eB eS : ℝ}
    (hD : RD=-Jd*d+eD) (hB : RB=-Jb*d+eB) (hS : S=eS)
    (hDelta : dp+dm=Δd) (hΔ : Δd=Δv+RD+RB+S)
    (hDeriv : Ap-Am=Jd+Jb+E)
    (h : D=D₀+Ap*dp+Am*dm+rp+rm) :
    D-D₀-Δv=(Am-1)*Δd+(Ap-Am)*(dp-d)+E*d+(eD+eB+eS)+(rp+rm) := by
  rw [defect_balance h]
  linear_combination d*hDeriv + Am*hDelta + hΔ + hD + hB + hS

theorem force_remainder {D D₀ Δv Δd Jp Am dp d rp rm eD eB eS E : ℝ}
    {S₁ S₂ S₃ S₄ S₅ S₆ T₁ T₂ T₃ T₄ T₅ : ℝ}
    (h : D-D₀-Δv=(Am-1)*Δd+Jp*(dp-d)+E*d+(eD+eB+eS)+(rp+rm))
    (h₁ : |Am-1| ≤ S₁) (h₂ : |Δd| ≤ S₂) (h₃ : |Jp| ≤ S₃) (h₄ : |dp-d| ≤ S₄)
    (h₅ : |E| ≤ S₅) (h₆ : |d| ≤ S₆)
    (h₇ : |eD| ≤ T₁) (h₈ : |eB| ≤ T₂) (h₉ : |eS| ≤ T₃)
    (h₁₀ : |rp| ≤ T₄) (h₁₁ : |rm| ≤ T₅) :
    |D-D₀-Δv| ≤ S₁*S₂+S₃*S₄+S₅*S₆+(T₁+T₂+T₃)+(T₄+T₅) := by
  rw [h]
  have hb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  apply (abs_add_le ..).trans
  refine add_le_add ?_ ((abs_add_le ..).trans (add_le_add h₁₀ h₁₁))
  apply (abs_add_le ..).trans
  refine add_le_add ?_ ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₇ h₈)) h₉))
  apply (abs_add_le ..).trans
  exact add_le_add ((abs_add_le ..).trans (add_le_add (hb h₁ h₂) (hb h₃ h₄))) (hb h₅ h₆)

theorem inner_shift {z sd su w : ℝ} (f : ℝ → ℝ) :
    f (z+sd+w+su)+f (z-sd+w-su)-2*f z =
      (f (z+sd)+f (z-sd)-2*f z) +
      ((f (z+sd+w+su)-f (z+sd))+(f (z-sd+w-su)-f (z-sd))) := by ring

/-- A pure second difference with a mixed fast argument. The mixed terms
retain their signs, and both primary increments are subtracted exactly. -/
theorem shift_cross {E : Type*} [AddCommGroup E] (f : E → E → ℝ) (x y a b : E) :
    f (x+a) (y+b)+f (x-a) (y-b)-2*f x y =
      (f (x+a) y+f (x-a) y-2*f x y) +
      (f x (y+b)+f x (y-b)-2*f x y) +
      (f (x+a) (y+b)-f (x+a) y-f x (y+b)+f x y) +
      (f (x-a) (y-b)-f (x-a) y-f x (y-b)+f x y) := by ring

end KAM.III.History.Loud
