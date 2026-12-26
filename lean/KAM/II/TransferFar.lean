import KAM.II.TransferHalo

/-! Decay outside the source band by absorption in a weighted supremum.
Only the derivative and its second Fourier moment enter this proof. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

variable {n : ℕ}

theorem carrier_row (hu : Mem σ u) (hreal : RealSeq u) (hs : 0 ≤ σ) (n : ℕ) (i : ℤ) :
    ‖carrier (n:ℤ) u i‖ ≤ 1 := by
  obtain ⟨hm,ht⟩ := carrier_axis hu hreal hs n
  have hg : Mem |(0:ℝ)| (carrier (n:ℤ) u) := by rwa [abs_zero]
  have he (x : ℝ) : ‖eval (carrier (n:ℤ) u) (x+(0:ℝ)*Complex.I)‖ ≤ 1 := by
    simp [ht]
  have hh := line_energy hg he {i}
  simp only [Finset.sum_singleton,line,Complex.ofReal_zero,zero_mul,wave_zero,mul_one] at hh
  exact le_of_sq_le_sq hh zero_le_one

theorem central_weight (hr : 0 ≤ ρ) (hn : ρ*L ≤ 1) {i : ℤ} (hi : |(i:ℝ)| ≤ 2*L) :
    weight ρ i ≤ Real.exp (4*Real.pi) := by
  apply Real.exp_le_exp.mpr
  have hq : ρ * |(i:ℝ)| ≤ 2 := by linarith [mul_le_mul_of_nonneg_left hi hr]
  linarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
theorem carrier_halo (hr : 0 ≤ ρ) (hs : ρ < σ) (hu : Mem σ u) (hd : Mem σ (D u))
    (hreal : RealSeq u) (hn : 0 < n) (hw : ρ*n ≤ 1)
    (hm : Total ρ P M (D u)) (hc : M ≤ 1/40) (i : ℤ) :
    halo n P i * mass ρ (carrier (n:ℤ) u) i ≤ Real.exp (4*Real.pi) := by
  let F := carrier (n:ℤ) u
  let Y := ⨆ k, halo n P k * mass ρ F k
  have hv := mem_carrier hu (hr.trans hs.le) (n:ℤ)
  have hb := halo_bound hs hv n P
  have hh (k : ℤ) : halo n P k * mass ρ F k ≤ Y := le_ciSup hb k
  have hy : 0 ≤ Y := (mul_nonneg (zero_le_one.trans (halo_ge _ _ _))
    (mass_nonneg _ _ _)).trans (hh i)
  apply (hh i).trans
  by_contra! ht
  have hh' : Y ≤ max (Real.exp (4*Real.pi)) (Y/2) := by
    apply ciSup_le
    intro k
    by_cases hk : |(k:ℝ)-n| ≤ (n:ℝ)/20
    · apply le_max_of_le_left
      have he : halo n P k = 1 := by
        simp [halo,excess,max_eq_right (show |(k:ℝ)-n|-n/20 ≤ 0 by linarith)]
      rw [he,one_mul,mass]
      have hi : |(k:ℝ)| ≤ 2*n := by
        rw [abs_le] at hk ⊢
        constructor <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact (mul_le_of_le_one_right (weight_pos _ _).le
        (carrier_row hu hreal (hr.trans hs.le) n k)).trans (central_weight hr hw hi)
    apply le_max_of_le_right
    have h₀ : 0 ≤ halo n P k := zero_le_one.trans (halo_ge _ _ _)
    have h₁ := (halo_conv hr hm (hv.restrict hs.le).1 hy hh k).trans
      (mul_le_mul_of_nonneg_right hc hy)
    have he := transport_identity (hr.trans_lt hs) hu hd (n:ℤ) k
    rw [Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] at he
    have h₂ : |(k:ℝ)-n| * (halo n P k * mass ρ F k) =
        n * (halo n P k * mass ρ (conv (D u) F) k) := by
      unfold mass F
      linear_combination (halo n P k * weight ρ k) * he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (not_le.mp hk).le
      (mul_nonneg h₀ (mass_nonneg ρ F k))
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)]
  exact (not_lt_of_ge hh') (max_lt ht (by linarith [Real.exp_pos (4*Real.pi)]))

end KAM.II.Transfer
