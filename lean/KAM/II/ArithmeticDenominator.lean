import KAM.II.GcdReduce
import KAM.II.ArithmeticBase

/-! Exact finite lists of convergents for the two envelopes.
A zero modulus evaluates the unweighted curvature since gcd(q,0) = q.
Only the final occurrence of a denominator contributes. -/
noncomputable section
namespace KAM.II
open I I.Strip

variable {ω τ γ r s t : ℝ} {N P i : ℕ}

def strictRow (hw : Irrational ω) (r : ℝ) (P N j : ℕ) :=
  if CF.den hw j < CF.den hw (j+1) then denominatorRow hw r P N j else 0

def strictMaximum (hw : Irrational ω) (r : ℝ) (P N : ℕ) :=
  ⨆ j : Fin (N+1), strictRow hw r P N j.val

namespace GcdReduce

theorem strict_in (hw : Irrational ω) (r : ℝ) (P : ℕ) (hi : i ≤ N) :
    strictRow hw r P N i ≤ strictMaximum hw r P N :=
  le_ciSup (Set.finite_range (fun j : Fin (N+1) => strictRow hw r P N j.val)).bddAbove
    ⟨i,Nat.lt_succ_of_le hi⟩

theorem strict_nonneg (hw : Irrational ω) (r : ℝ) (P N : ℕ) :
    0 ≤ strictMaximum hw r P N := by
  apply le_trans _ (strict_in hw r P (Nat.zero_le N))
  unfold strictRow
  split
  · exact row_nonneg ..
  exact le_rfl

theorem prune (hw : Irrational ω) (r : ℝ) (P N : ℕ) :
    strictMaximum hw r P N = denominatorMaximum hw r P N := by
  apply le_antisymm
  · apply ciSup_le
    intro j
    unfold strictRow
    split
    · exact row_in hw r P (Nat.le_of_lt_succ j.isLt)
    exact nonneg hw r P N
  apply ciSup_le
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  rcases (den_mono hw (Nat.le_succ j.val)).eq_or_lt with he|he
  · by_cases hi : CF.den hw j.val ≤ N
    · have hnext : CF.den hw (j.val+1) ≤ N := he.symm.le.trans hi
      have hidx := (CF.den_gt hw j.val).trans_le hnext
      have hs : CF.den hw (j.val+1) < CF.den hw (j.val+1+1) :=
        (CF.pair hw j.val).step_strict hw
      apply le_trans _ (strict_in hw r P hidx)
      rw [strictRow,if_pos hs,denominatorRow,if_pos hi,denominatorRow,if_pos hnext,he]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change (CF.den hw j.val:ℝ)^(-r)*(CF.den hw (j.val+1):ℝ)^2 ≤
        (CF.den hw (j.val+1):ℝ)^(-r)*(CF.den hw (j.val+1+1):ℝ)^2
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hs.le) _) (by positivity)
    rw [denominatorRow,if_neg hi]
    exact strict_nonneg hw r P N
  simpa only [strictRow,if_pos he] using strict_in hw r P hj

theorem curvature_list (a : Assumptions ω τ γ r s) (w : Window ω N) :
    w.curvature r ≤ strictMaximum a.irr r 0 w.P ∧
    strictMaximum a.irr r 0 w.P ≤ (2*Real.pi)^2*w.curvature r := by
  rw [prune]
  constructor
  · obtain ⟨_,n,he⟩ := w.genuine
    have hp : w.P = CF.den a.irr n := congrArg CF.Pair.q he
    apply (Fixed.compare_cap a w a.irr n he).1.trans
    apply ciSup_le
    intro i
    rw [Fixed.weight_D]
    have hi : CF.den a.irr i.val ≤ w.P := by
      rw [hp]
      exact den_mono a.irr (Nat.le_of_lt_succ i.isLt)
    simpa only [Nat.gcd_zero_right,Fixed.P] using row_le a.irr r 0 hi
  simpa only [singleMaximum,singletonWeight,Nat.gcd_zero_right,Window.curvature] using
    upper a.irr r 0 w.P

theorem curvature_envelope (a : Assumptions ω τ γ r s) (w : Window ω N) (ht : 0 < t) :
    w.envelope (r-s) t (w.curvature r) ≤
        w.envelope (r-s) t (strictMaximum a.irr r 0 w.P) ∧
    w.envelope (r-s) t (strictMaximum a.irr r 0 w.P) ≤
        (1+2*Real.pi)*w.envelope (r-s) t (w.curvature r) := by
  obtain ⟨h₁,h₂⟩ := curvature_list a w
  exact ⟨w.envelope_mono _ ht.le h₁,by simpa only [Real.sqrt_sq (by positivity :
    (0:ℝ) ≤ 2*Real.pi)] using w.envelope_factor a ht.le (sq_nonneg _) h₂⟩

end GcdReduce
end KAM.II
