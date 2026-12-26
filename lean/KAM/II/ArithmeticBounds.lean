import KAM.II.ArithmeticCommon

/-! Uniform comparisons with the true nonlinear minimax and plug-in errors. -/
noncomputable section
namespace KAM.II
open I I.Strip Transfer
open Wiener (X)

variable {ω τ γ C r s t U D : ℝ} {N q : ℕ} {ok : X → Prop}

def ComparisonAt (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t B x y : ℝ) : Prop :=
  t*x ≤ B*actualJ ω r s N ok t ∧ actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ B*(t*y)

def allCost (τ γ r s : ℝ) := 2*arithmeticUpper τ γ r s (largestFactor τ γ r s)

theorem allCost_pos (τ γ r s : ℝ) : 0 < allCost τ γ r s :=
  mul_pos zero_lt_two (zero_lt_one.trans_le
    (arithmeticUpper_ge τ γ r s (largestFactor_pos ..)).1)

def boundCost (τ γ r s U D : ℝ) :=
  max (max (2*singletonLower γ r s D) (2*arithmeticUpper τ γ r s U))
    (max (projectionCost γ r s D) (max (allCost τ γ r s)
      (allCost τ γ r s*(1+Real.sqrt ((γ⁻¹)^2)))))

theorem boundCost_ge (τ γ r s U D : ℝ) :
    2*singletonLower γ r s D ≤ boundCost τ γ r s U D ∧
    2*arithmeticUpper τ γ r s U ≤ boundCost τ γ r s U D ∧
    projectionCost γ r s D ≤ boundCost τ γ r s U D ∧
    allCost τ γ r s ≤ boundCost τ γ r s U D ∧
    allCost τ γ r s*(1+Real.sqrt ((γ⁻¹)^2)) ≤ boundCost τ γ r s U D :=
  ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
   le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
   le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩

theorem boundCost_pos (τ γ r s U D : ℝ) : 0 < boundCost τ γ r s U D :=
  (allCost_pos ..).trans_le (boundCost_ge ..).2.2.2.1

namespace ArithmeticRegime
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem assemble {B L H V W : ℝ} (ho : ok 0) (hl : 0 < L) (hL : L ≤ B) (hH : H ≤ B)
    (hx : t*w.envelope (r-s) t V ≤ L*actualJ ω r s N ok t)
    (hy : actualB ω r s N ok t ≤ H*(t*w.envelope (r-s) t W)) :
    ComparisonAt ω r s N ok t B (w.envelope (r-s) t V) (w.envelope (r-s) t W) := by
  have hJ := pos_of_mul_pos_right ((mul_pos a.pos (w.envelope_pos a.data t V)).trans_le hx) hl.le
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right hL hJ.le),(a.costs w ho).2.1,
    hy.trans (mul_le_mul_of_nonneg_right hH (mul_pos a.pos (w.envelope_pos a.data t W)).le)⟩

theorem single_bound (hq : 0 < q) (hn : q ≤ N) :
    let E := w.envelope (r-s) t (singletonWeight ω r w.P q)
    ComparisonAt ω r s N (OneMode q) t (boundCost τ γ r s U D) E E := by
  obtain ⟨h₁,h₂,_⟩ := boundCost_ge τ γ r s U D
  exact a.assemble w (oneMode_zero q)
    (mul_pos zero_lt_two (zero_lt_one.trans_le (singletonLower_ge γ r s a.pick).1)) h₁ h₂
    (a.single_lower w (oneMode_zero q) hq hn (half_mode t hq))
    (a.reduce_upper w (oneMode_zero q) (a.lambda_one w hq))

theorem sparse :
    let E := w.envelope (r-s) t (singleMaximum ω r w.P N)
    ComparisonAt ω r s N (Sparse 1) t (boundCost τ γ r s U D) E E := by
  obtain ⟨h₁,h₂,_⟩ := boundCost_ge τ γ r s U D
  exact a.assemble w (sparse_zero 1)
    (mul_pos zero_lt_two (zero_lt_one.trans_le (singletonLower_ge γ r s a.pick).1)) h₁ h₂
    (a.lower_family w fun _ h => h)
    (a.reduce_upper w (sparse_zero 1) (a.lambda_sparse w))

theorem largest_bound (ho : ok 0) :
    actualB ω r s N ok t ≤ allCost τ γ r s * (t*w.envelope (r-s) t (w.curvature r)) :=
  a.reduce_upper w ho (a.lambda_all w ho)

theorem unrestricted (ho : ∀ g, Sparse 1 g → ok g) :
    ComparisonAt ω r s N ok t (boundCost τ γ r s U D)
      (w.envelope (r-s) t (singleMaximum ω r w.P N))
      (w.envelope (r-s) t (w.curvature r)) := by
  obtain ⟨h₁,_,_,h₄,_⟩ := boundCost_ge τ γ r s U D
  have hz := ho 0 (sparse_zero 1)
  exact a.assemble w hz
    (mul_pos zero_lt_two (zero_lt_one.trans_le (singletonLower_ge γ r s a.pick).1)) h₁ h₄
    (a.lower_family w ho) (a.largest_bound w hz)

theorem base_bound (ho : ∀ g, Sparse 1 g → ok g) :
    ComparisonAt ω r s N ok t (boundCost τ γ r s U D)
      (w.envelope (r-s) t (w.baseWeight r)) (w.envelope (r-s) t (w.curvature r)) := by
  obtain ⟨_,_,h₃,h₄,_⟩ := boundCost_ge τ γ r s U D
  have hz := ho 0 (sparse_zero 1)
  exact a.assemble w hz (projectionCost_pos γ r s a.pick) h₃ h₄
    (a.base w ho).1 (a.largest_bound w hz)

theorem smooth (ho : ∀ g, Sparse 1 g → ok g) (hr : 2*τ+2 ≤ r) :
    let E := w.envelope (r-s) t 1
    ComparisonAt ω r s N ok t (boundCost τ γ r s U D) E E := by
  obtain ⟨_,_,h₃,_,h₅⟩ := boundCost_ge τ γ r s U D
  have hz := ho 0 (sparse_zero 1)
  apply a.assemble w hz (projectionCost_pos γ r s a.pick) h₃ h₅
  · exact (mul_le_mul_of_nonneg_left (w.envelope_mono _ a.pos.le (w.baseWeight_ge r))
      a.pos.le).trans (a.base w ho).1
  refine (a.largest_bound w hz).trans ?_
  rw [mul_assoc (allCost ..),mul_left_comm (1+_)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w.smooth_one a.data a.pos.le hr)
    a.pos.le) (allCost_pos ..).le

end ArithmeticRegime
end KAM.II
