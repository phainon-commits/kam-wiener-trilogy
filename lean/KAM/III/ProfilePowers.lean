import KAM.III.Profile

/-! Decay of the powers used in the argument of the maximizing dual phase. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

def positivePower (u : Seq) : ℕ → Seq
  | 0 => u
  | n+1 => conv u (positivePower u n)

theorem positivePower_mem {u : Seq} (hu : Mem 0 u) (n : ℕ) : Mem 0 (positivePower u n) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact (hu.product ih le_rfl).1

theorem positivePower_size {u : Seq} (hu : Mem 0 u) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : size 0 u ≤ ρ) (n : ℕ) : size 0 (positivePower u n) ≤ ρ^(n+1) := by
  induction n with
  | zero => simpa only [positivePower,zero_add,pow_one] using h
  | succ n ih =>
    refine ((hu.product (positivePower_mem hu n) le_rfl).2).trans ?_
    rw [pow_succ,mul_comm (ρ^(n+1))]
    refine mul_le_mul h ih ?_ hρ
    exact tsum_nonneg (fun _ => mul_nonneg (weight_pos _ _).le (norm_nonneg _))

theorem l1_eq_size (f : Seq) : (∑' j, ‖f j‖) = size 0 f := by
  unfold size KAM.I.Strip.mass weight
  simp

theorem power_decay {u : Seq} (hu : Mem 0 u) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (h : size 0 u ≤ ρ) (hdec : ∀ k : ℤ, |(k:ℝ)|^2 * ‖u k‖ ≤ C) (n : ℕ) (k : ℤ) :
    |(k:ℝ)|^2 * ‖positivePower u n k‖ ≤ C*((n:ℝ)+1)^3*ρ^n := by
  induction n generalizing k with
  | zero => simpa only [positivePower,Nat.cast_zero,zero_add,one_pow,pow_zero,mul_one] using hdec k
  | succ n ih =>
    let q := positivePower u n
    let N := (n:ℝ)+1
    let D := N+1
    have hN : 0 < N := by dsimp [N]; positivity
    have hD : 0 < D := by dsimp [D]; positivity
    have Hq := positivePower_mem hu n
    have hqsum : (∑' i, ‖q (k-i)‖) ≤ ρ^(n+1) := by
      let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addLeft k)
      change (∑' i, ‖q (e i)‖) ≤ _
      rw [e.tsum_eq (fun j => ‖q j‖),l1_eq_size]
      exact positivePower_size hu hρ h n
    have husum : (∑' i, ‖u i‖) ≤ ρ := (l1_eq_size _).trans_le h
    have hprod := (weighted_conv (f:=u) (g:=q) (weight_pos 0) (weight_add le_rfl)
      hu.summable Hq.summable).1 k
    have hpoint (i : ℤ) : |(k:ℝ)|^2 * ‖u i*q (k-i)‖ ≤
        C*D^2 * ‖q (k-i)‖ + C*D^2*N*ρ^n*‖u i‖ := by
      rcases le_total |(k:ℝ)| (D*|(i:ℝ)|) with hki|hki
      · have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hki 2)
          (norm_nonneg (u i*q (k-i)))
        rw [norm_mul,mul_pow] at hs
        have hD' := mul_le_mul_of_nonneg_left (hdec i)
          (show 0 ≤ D^2*‖q (k-i)‖ by positivity)
        have hn : 0 ≤ C*D^2*N*ρ^n*‖u i‖ := by positivity
        rw [norm_mul]
        nlinarith only [hs,hD',hn]
      · have hTri : |(k:ℝ)| ≤ |(i:ℝ)|+|((k-i:ℤ):ℝ)| := by
          push_cast
          have hh := abs_add_le (i:ℝ) ((k:ℝ)-i)
          simpa only [show (i:ℝ)+((k:ℝ)-i) = (k:ℝ) by ring] using hh
        have hm : N*|(k:ℝ)| ≤ D*|((k-i:ℤ):ℝ)| := by
          have hTri' := mul_le_mul_of_nonneg_left hTri hD.le
          dsimp [D] at *
          nlinarith only [hTri',hki]
        have hs := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (show 0 ≤ N*|(k:ℝ)| by positivity) hm 2)
          (norm_nonneg (u i*q (k-i)))
        rw [norm_mul,mul_pow,mul_pow] at hs
        have hC' : |((k-i:ℤ):ℝ)|^2*‖q (k-i)‖ ≤ C*N^3*ρ^n := ih (k-i)
        have hterm := mul_le_mul_of_nonneg_left hC' (show 0 ≤ D^2*‖u i‖ by positivity)
        have hh : N^2 * (|(k:ℝ)|^2*‖u i*q (k-i)‖) ≤
            N^2 * (C*D^2*N*ρ^n*‖u i‖) := by
          rw [norm_mul]
          nlinarith only [hs,hterm]
        exact ((mul_le_mul_iff_right₀ (sq_pos_of_pos hN)).1 hh).trans
          (le_add_of_nonneg_left (by positivity))
    have hu' : Summable (fun i => ‖u i‖) := hu.abs_summable le_rfl
    have hqabs : Summable (fun i => ‖q i‖) := Hq.abs_summable le_rfl
    have hq' : Summable (fun i => ‖q (k-i)‖) :=
      hqabs.comp_injective (fun (i j : ℤ) (he : k-i=k-j) => by omega)
    have hLeft : Summable (fun i => C*D^2*‖q (k-i)‖) := hq'.mul_left (C*D^2)
    have hRight : Summable (fun i => C*D^2*N*ρ^n*‖u i‖) := hu'.mul_left (C*D^2*N*ρ^n)
    have hsum : (∑' i, |(k:ℝ)|^2*‖u i*q (k-i)‖) ≤
        (∑' i, (C*D^2*‖q (k-i)‖ + C*D^2*N*ρ^n*‖u i‖)) :=
      (hprod.mul_left (|(k:ℝ)|^2)).tsum_le_tsum hpoint (hLeft.add hRight)
    have h₁ := mul_le_mul_of_nonneg_left hqsum (show 0 ≤ C*D^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left husum (show 0 ≤ C*D^2*N*ρ^n by positivity)
    change |(k:ℝ)|^2*‖conv u q k‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hprod) (sq_nonneg _)).trans ?_
    rw [← tsum_mul_left]
    refine hsum.trans ?_
    rw [Summable.tsum_add hLeft hRight,tsum_mul_left,tsum_mul_left]
    refine (add_le_add h₁ h₂).trans_eq ?_
    dsimp [D,N]
    push_cast
    rw [pow_succ]
    ring

end KAM.III.Profile
