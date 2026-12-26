import KAM.III.ProfilePowers
import KAM.I.StripPower

/-! Wiener coefficients of the logarithmic argument, before identifying it on the circle. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip
open scoped ComplexConjugate

def logScale (n : ℕ) : ℂ := (-1:ℂ)^(n+2) / ((n+1:ℕ):ℂ)
def logTerm (u : Seq) (n : ℕ) : Seq := logScale n • positivePower u n
def logSeq (u : Seq) : Seq := series (logTerm u)

theorem logScale_bound (n : ℕ) : ‖logScale n‖ ≤ 1 := by
  unfold logScale
  simp only [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
  exact (div_le_one₀ (by positivity)).2 (by exact_mod_cast Nat.succ_pos n)

theorem logTerm_mem {u : Seq} (hu : Mem 0 u) (n : ℕ) : Mem 0 (logTerm u n) :=
  ((positivePower_mem hu n).scale (logScale n)).1

theorem logTerm_summable {u : Seq} (hu : Mem 0 u) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (h : size 0 u ≤ ρ) : Summable (fun n => size 0 (logTerm u n)) := by
  have hs := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hρ hρ')
  refine hs.of_nonneg_of_le (fun n => size_nonneg _ _) (fun n => ?_)
  rw [logTerm,((positivePower_mem hu n).scale (logScale n)).2]
  simpa only [one_mul] using mul_le_mul (logScale_bound n)
    (positivePower_size hu hρ h n) (size_nonneg _ _) zero_le_one

theorem logSeq_mem {u : Seq} (hu : Mem 0 u) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (h : size 0 u ≤ ρ) : Mem 0 (logSeq u) :=
  (series_bound (logTerm_mem hu) (logTerm_summable hu hρ hρ' h)).1

def logMoment (ρ : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)+1)^3*ρ^n

theorem logMoment_summable {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*ρ^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (k:=3)
    (show ‖ρ‖ < 1 by simpa [Real.norm_eq_abs,abs_of_pos hρ] using hρ')
  have h' := (((summable_nat_add_iff 1).2 h).div_const ρ)
  refine h'.congr fun n => ?_
  push_cast
  rw [pow_succ ρ n]
  field_simp [hρ.ne']

theorem logSeq_decay {u : Seq} (hu : Mem 0 u) {ρ C : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hC : 0 ≤ C) (h : size 0 u ≤ ρ) (hdec : ∀ k : ℤ, |(k:ℝ)|^2*‖u k‖ ≤ C) (k : ℤ) :
    |(k:ℝ)|^2*‖logSeq u k‖ ≤ C*logMoment ρ := by
  have hc := series_columns (logTerm_mem hu) (logTerm_summable hu hρ.le hρ' h) k
  have hp (n : ℕ) : |(k:ℝ)|^2*‖logTerm u n k‖ ≤ C*(((n:ℝ)+1)^3*ρ^n) := by
    have hh := mul_le_mul_of_nonneg_right (logScale_bound n) (norm_nonneg (positivePower u n k))
    calc
      _ ≤ |(k:ℝ)|^2*‖positivePower u n k‖ := by
        simp only [logTerm,Pi.smul_apply,smul_eq_mul,norm_mul]
        exact mul_le_mul_of_nonneg_left (hh.trans_eq (one_mul _)) (sq_nonneg _)
      _ ≤ _ := (power_decay hu hρ.le hC h hdec n k).trans_eq (by ring)
  unfold logSeq series logMoment
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hc) (sq_nonneg _)).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left]
  exact (hc.mul_left _).tsum_le_tsum hp ((logMoment_summable hρ hρ').mul_left C)

theorem eval_positivePower {u : Seq} (hu : Mem 0 u) (x : ℝ) (n : ℕ) :
    eval (positivePower u n) x = (eval u x)^(n+1) := by
  induction n with
  | zero => simp [positivePower]
  | succ n ih =>
    rw [positivePower,hu.eval_conv (positivePower_mem hu n) (z:=x) (by simp),
      ih,pow_succ (eval u x) (n+1),mul_comm (eval u x)]

end KAM.III.Profile
