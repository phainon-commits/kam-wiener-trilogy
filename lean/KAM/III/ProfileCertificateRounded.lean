import KAM.III.ProfileCertificateReciprocal
import KAM.III.ProfilePowers
import KAM.I.StripDifference

/-! Validation of rounded convolution powers in the Wiener norm. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def powerError (ρ : ℝ) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ρ*powerError ρ R n+R n

theorem rounded_power_wiener {N : ℕ} {q : Seq} (hq : Mem 0 q) {ρ : ℝ} (hρ : size 0 q ≤ ρ)
    (a : ℕ → Seq) (ha : ∀ n, Mem 0 (a n)) (h0 : a 0 = spike 0 1)
    (R : ℕ → ℝ) (hR : ∀ n, n+1 < N → size 0 (a (n+1)-conv (a n) q) ≤ R n) (n : ℕ) (hn : n < N) :
    size 0 (power q n-a n) ≤ powerError ρ R n := by
  induction n with
  | zero => rw [h0,power,sub_self,size_zero,powerError]
  | succ n ih =>
    let v := power q n-a n
    let e := conv (a n) q-a (n+1)
    have hv : Mem 0 v := (((hq.power_bound le_rfl n).1).sub (ha n)).1
    have hA : Mem 0 (conv (a n) q) := ((ha n).product hq le_rfl).1
    have he : Mem 0 e := (hA.sub (ha (n+1))).1
    have hde : power q (n+1)-a (n+1) = conv v q+e := by
      dsimp [power,v,e]
      rw [(hq.power_bound le_rfl n).1.sub_conv (ha n) hq le_rfl]
      abel
    have harr : size 0 e ≤ R n := by
      unfold e
      have he' := ((ha (n+1)).sub hA).1.scale (-1)
      rw [neg_one_smul,neg_sub,norm_neg,norm_one,one_mul] at he'
      exact he'.2.le.trans (hR n hn)
    rw [hde,powerError]
    have h := ((hv.product hq le_rfl).1.add he).2
    have hv' := (hv.product hq le_rfl).2
    have hi := ih (by omega)
    have hc := mul_le_mul hi hρ (size_nonneg _ _) ((size_nonneg _ _).trans hi)
    nlinarith only [h,hv',harr,hc]

theorem coefficient_le_wiener {q : Seq} (hq : Mem 0 q) (j : ℤ) : ‖q j‖ ≤ size 0 q := by
  rw [← l1_eq_size]
  exact (hq.abs_summable le_rfl).le_tsum j (fun k _ => norm_nonneg _)

theorem rounded_power_real_coeff {N : ℕ} {q : Seq} (hq : Mem 0 q) {ρ : ℝ} (hρ : size 0 q ≤ ρ)
    (a : ℕ → Seq) (ha : ∀ n, Mem 0 (a n)) (h0 : a 0 = spike 0 1)
    (R : ℕ → ℝ) (hR : ∀ n, n+1 < N → size 0 (a (n+1)-conv (a n) q) ≤ R n) (n : ℕ) (hn : n < N) (j : ℤ) :
    |(power q n j).re-(a n j).re| ≤ powerError ρ R n := by
  have hh := coefficient_le_wiener (((hq.power_bound le_rfl n).1.sub (ha n)).1) j
  have hc := Complex.abs_re_le_norm ((power q n-a n) j)
  rw [Pi.sub_apply,Complex.sub_re] at hc
  exact (hc.trans hh).trans (rounded_power_wiener hq hρ a ha h0 R hR n hn)

theorem rounded_reciprocal_certificate (N : ℕ)
    (a : ℕ → Seq) (ha : ∀ n, Mem 0 (a n)) (h0 : a 0 = spike 0 1)
    (hρ : size 0 reciprocalInputSeq ≤ multiplierDeviation)
    (R : ℕ → ℝ) (hR : ∀ n, n+1 < N → size 0 (a (n+1)-conv (a n) reciprocalInputSeq) ≤ R n) :
    multiplierReciprocalIntegral ≤
      (∑ n ∈ Finset.range N, ((a n 0).re+powerError multiplierDeviation R n))+
        multiplierDeviation^N/(1-multiplierDeviation) := by
  refine (multiplier_reciprocal_truncation N).trans (add_le_add ?_ le_rfl)
  apply Finset.sum_le_sum
  intro n hn
  have h := (abs_le.mp (rounded_power_real_coeff reciprocalInput_mem hρ a ha h0 R hR n (Finset.mem_range.mp hn) 0)).2
  linarith only [h]

end KAM.III.Profile.Certificate


