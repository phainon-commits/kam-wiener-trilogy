import KAM.I.JetReflection
import KAM.I.LiftUnique

/-! Nonresonance for the test at an arbitrary irrational rotation. -/
namespace KAM.I.Jet
open Strip

theorem wave_ne_one {ω : ℝ} (hω : Irrational ω) (i : ℤ) (hi : i ≠ 0) :
    wave i ω ≠ 1 := by
  intro h
  rw [wave,mode,mul_right_comm,← Complex.ofReal_mul] at h
  have he := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re,Complex.one_re] at he
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp he
  apply (hω.intCast_mul hi).ne_int k
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  linarith

theorem divisor_ne_zero {ω : ℝ} (hω : Irrational ω) (i : ℤ) (hi : i ≠ 0) :
    divisor ω i ≠ 0 := by
  intro he
  have hp : wave i ω * wave i (-(ω:ℂ)) = 1 := by
    rw [← wave_translate,add_neg_cancel,wave_zero]
  have hs : (wave i ω - 1)^2 = 0 := by
    calc
      _ = wave i ω * divisor ω i + (1-wave i ω * wave i (-(ω:ℂ))) := by unfold divisor; ring
      _ = 0 := by rw [he,hp]; ring
  exact wave_ne_one hω i hi (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))

theorem recurrence_unique {ω : ℝ} (hω : Irrational ω) {s : Finset ℤ} {f : Seq}
    {a b : Coeffs} {n m : ℕ} (ha : Recurrence ω s f n a) (hb : Recurrence ω s f m b)
    (hza : ∀ j, a j 0 = 0) (hzb : ∀ j, b j 0 = 0)
    (j : ℕ) (hj : j ≤ n) (hk : j ≤ m) : a j = b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact ha.zero.trans hb.zero.symm
    | succ j =>
      funext i
      by_cases hi : i = 0
      · subst i
        rw [hza,hzb]
      apply mul_left_cancel₀ (divisor_ne_zero hω i hi)
      have h := composition_congr s f (a := a) (b := b)
        (Nat.lt_of_succ_le hj) (Nat.lt_of_succ_le hk)
        (fun i hi => ih i (by omega) (by omega) (by omega))
      rw [ha.step _ (by omega) i hi,hb.step _ (by omega) i hi,h]

end KAM.I.Jet
