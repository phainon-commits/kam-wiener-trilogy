import KAM.II.TransferMoment
import KAM.II.ColumnTransport

/-! A weighted Fourier recurrence gives two powers of off-band decay.
The flat region accommodates every source frequency within L/20. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

def excess (L : ℝ) (i : ℤ) := max (|(i:ℝ)-L|-L/20) 0

def halo (L P : ℝ) (i : ℤ) := 1+(excess L i/P)^2

theorem halo_ge (L P : ℝ) (i : ℤ) : 1 ≤ halo L P i :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem halo_move (L P : ℝ) (i j : ℤ) :
    halo L P i ≤ extra P j * halo L P (i-j) := by
  have h (k : ℤ) : 0 ≤ excess L k := le_max_right _ _
  have he : excess L i ≤ |(j:ℝ)| + excess L (i-j) := by
    refine max_le ?_ (add_nonneg (abs_nonneg _) (h _))
    have hj := (le_max_left (|(↑(i-j:ℤ):ℝ)-L|-L/20) (0:ℝ))
    rw [Int.cast_sub] at hj
    have ht := abs_add_le (j:ℝ) ((i:ℝ)-j-L)
    rw [show (j:ℝ)+((i:ℝ)-j-L) = i-L by ring] at ht
    unfold excess
    rw [Int.cast_sub]
    linarith
  have hh := pow_le_pow_left₀ (h _) he 2
  have hk : (excess L i)^2 ≤ 2*((j:ℝ)^2 + (excess L (i-j))^2) := by
    nlinarith [sq_nonneg (|(j:ℝ)|-excess L (i-j)),sq_abs (j:ℝ)]
  have ht : (excess L i/P)^2 ≤ 2*(((j:ℝ)/P)^2+(excess L (i-j)/P)^2) := by
    rw [div_pow,div_pow,div_pow,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk (sq_nonneg _)
  unfold halo extra
  nlinarith only [ht,mul_nonneg (sq_nonneg ((j:ℝ)/P)) (sq_nonneg (excess L (i-j)/P))]

theorem halo_tail (hL : 0 < L) (hp : 0 < P) {i : ℤ} (hi : L/10 < |(i:ℝ)-L|) :
    1 ≤ 400 * (P/L)^2 * halo L P i := by
  have he : L/20 ≤ excess L i := le_trans (by linarith : L/20 ≤ |(i:ℝ)-L|-L/20)
    (le_max_left _ _)
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ L/20) he 2
  unfold halo
  rw [div_pow,div_pow]
  field_simp
  linarith [sq_nonneg P]

theorem halo_bound (hp : ρ < σ) (hf : Mem σ x) (L P : ℝ) :
    BddAbove (Set.range fun i => halo L P i * mass ρ x i) := by
  obtain ⟨M,hM⟩ := total_shrink hp hf P
  refine ⟨M * halo L P 0,Set.forall_mem_range.mpr ?_⟩
  intro i
  have hi := halo_move L P i i
  rw [sub_self] at hi
  have hh := (hM.1.le_tsum i (fun j _ => mul_nonneg (W_pos _ _ _).le (norm_nonneg _))).trans hM.2
  rw [W,mul_assoc] at hh
  refine (mul_le_mul_of_nonneg_right hi (mass_nonneg ρ x i)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (zero_le_one.trans (halo_ge _ _ _))

theorem halo_conv (hr : 0 ≤ ρ) (h : Total ρ P M x) (hy : Mem ρ y)
    (hb : 0 ≤ N) (hv : ∀ k, halo L P k * mass ρ y k ≤ N) (i : ℤ) :
    halo L P i * mass ρ (conv x y) i ≤ M*N := by
  have ht := (weighted_conv (weight_pos ρ) (weight_add hr)
    h.strip.1.summable hy.summable).1 i
  have hm : 0 ≤ halo L P i * weight ρ i :=
    mul_nonneg (zero_le_one.trans (halo_ge _ _ _)) (weight_pos _ _).le
  rw [mass,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) hm).trans
  rw [← tsum_mul_left]
  refine ((ht.mul_left _).tsum_le_tsum ?_ (h.1.mul_right N)).trans
    (tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right h.2 hb))
  intro j
  have hi := weight_add hr j (i-j)
  rw [add_sub_cancel] at hi
  have hs := mul_le_mul (halo_move L P i j) hi (weight_pos _ _).le
    (mul_nonneg (by unfold extra; positivity) (zero_le_one.trans (halo_ge _ _ _)))
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right hs (mul_nonneg (norm_nonneg (x j))
    (norm_nonneg (y (i-j))))).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv (i-j))
    (mul_nonneg (W_pos ρ P j).le (norm_nonneg (x j))))
  unfold W mass
  apply le_of_eq
  ring

end KAM.II.Transfer
