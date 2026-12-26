import KAM.III.SharpPick

/-! Rescaling the retained progression into a real mean-zero profile. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem scaled_wave (P : ℕ) (n : ℤ) (x : ℝ) :
    wave n (↑((P:ℝ)*x)) = wave (n*(P:ℤ)) x := by
  unfold wave mode
  rw [Int.cast_mul,Int.cast_natCast]
  push_cast
  congr 1
  ring

theorem profile_val (hp : 0 < P) (L : ℕ) (hr : RealSeq F) (x : ℝ) :
    (profile P L F hr).val ((P:ℝ)*x) = 2*Real.pi*(L:ℝ)*(eval (picked P F) x).re := by
  have he : eval (profile P L F hr).seq (↑((P:ℝ)*x)) =
      ((2*Real.pi*(L:ℝ):ℝ):ℂ)*eval (picked P F) x := by
    unfold eval
    rw [tsum_eq_sum (s:=resonantBand (depth P))
      (fun n hn => by rw [profile_eq,if_neg hn,zero_mul])]
    rw [tsum_eq_sum (s:=rows P) (fun n hn => by rw [picked,if_neg hn,zero_mul])]
    rw [rows,Finset.sum_image (inj_rows hp).injOn,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [profile_eq,if_pos hn,profileSeq,scaled_wave,picked,
      if_pos (rows_iff.mpr ⟨n,hn,rfl⟩),mul_assoc]
  rw [Phase.val,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem profile_error (hp : 0 < P) (L : ℕ) (hr : RealSeq F)
    (ha : Bound (away P) F A) (x : ℝ) :
    |2*Real.pi*(L:ℝ)*(eval F x).re - (profile P L F hr).val ((P:ℝ)*x)| ≤
      2*Real.pi*(L:ℝ)*A := by
  rw [profile_val hp,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(L:ℝ))]
  exact mul_le_mul_of_nonneg_left (pick_away ha x) (by positivity)

end KAM.III.Sharp
