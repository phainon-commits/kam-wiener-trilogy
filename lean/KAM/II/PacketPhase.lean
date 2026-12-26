import KAM.II.PacketAverage

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory

def residueConst : ℝ := (15/16) * 3 * packetConst

theorem residueConst_pos : 0 < residueConst := by
  unfold residueConst
  have := packetConst_pos
  positivity

/-- Fourier mass of a periodic exponential along an arbitrary residue class.
The bound only needs a uniform bound on the second derivative of the phase. -/
theorem phase_residue_bound (ψ d dd : ℝ → ℝ) (K : ℝ) (M : ℕ) (b : ℤ)
    (hM : 0 < M) (hK : 0 ≤ K) (hp : ∀ x, HasDerivAt ψ (d x) x)
    (hd : ∀ x, HasDerivAt d (dd x) x) (hdd : Continuous dd)
    (hcurv : ∀ x, |dd x| ≤ K) (hper : Function.Periodic (fun x => waveR (ψ x)) 1) :
    Summable (fun n : ℤ => ‖packetFourier ψ (b+(M:ℤ)*n)‖) ∧
      (∑' n : ℤ, ‖packetFourier ψ (b+(M:ℤ)*n)‖) ≤
        residueConst * (1+Real.sqrt K/(M:ℝ)) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hN : 0 < (M:ℝ)+Real.sqrt K := by positivity
  let l : ℝ := 1/((M:ℝ)+Real.sqrt K)
  have hl : 0 < l := one_div_pos.mpr hN
  have hML : (M:ℝ)*l ≤ 1 := by
    change (M:ℝ)*(1/((M:ℝ)+Real.sqrt K)) ≤ 1
    rw [mul_one_div, div_le_one₀ hN]
    linarith [Real.sqrt_nonneg K]
  have hKL : K*l^2 ≤ 1 := by
    rw [← Real.sq_sqrt hK, ← mul_pow]
    have h : 0 ≤ Real.sqrt K*l := by positivity
    have h' : Real.sqrt K*l ≤ 1 := by
      change Real.sqrt K*(1/((M:ℝ)+Real.sqrt K)) ≤ 1
      rw [mul_one_div, div_le_one₀ hN]
      linarith
    nlinarith [mul_nonneg h (sub_nonneg.mpr h')]
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)
  have hf (n : ℤ) : Continuous (fun x => centeredRow l ψ x (b+(M:ℤ)*n)) :=
    centered_continuous l ψ hc _
  have hscale : 0 < (16*l/15 : ℝ) := by positivity
  have hfin (S : Finset ℤ) :
      ∑ n ∈ S, ‖packetFourier ψ (b+(M:ℤ)*n)‖ ≤
        residueConst * (1+Real.sqrt K/(M:ℝ)) := by
    have hsum : (16*l/15) * (∑ n ∈ S, ‖packetFourier ψ (b+(M:ℤ)*n)‖) ≤
        3*packetConst/(M:ℝ) := by
      calc
        _ = ∑ n ∈ S, ‖∫ x in (0:ℝ)..1, centeredRow l ψ x (b+(M:ℤ)*n)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [centered_average l hl ψ hc hper, norm_smul, Real.norm_of_nonneg hscale.le]
        _ ≤ ∑ n ∈ S, ∫ x in (0:ℝ)..1, ‖centeredRow l ψ x (b+(M:ℤ)*n)‖ :=
          Finset.sum_le_sum (fun n _ =>
            intervalIntegral.norm_integral_le_integral_norm zero_le_one)
        _ = ∫ x in (0:ℝ)..1, ∑ n ∈ S, ‖centeredRow l ψ x (b+(M:ℤ)*n)‖ := by
          rw [intervalIntegral.integral_finsetSum]
          exact fun n _ => (hf n).norm.intervalIntegrable _ _
        _ ≤ ∫ _x in (0:ℝ)..1, 3*packetConst/(M:ℝ) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · apply Continuous.intervalIntegrable
            exact continuous_finsetSum _ (fun n _ => (hf n).norm)
          · exact continuous_const.intervalIntegrable _ _
          · exact fun x _ => centered_sum l hl M hM b K hK hML hKL ψ d dd hp hd hdd hcurv x S
        _ = _ := by simp
    calc
      _ ≤ (3*packetConst/(M:ℝ))/(16*l/15) := (le_div_iff₀ hscale).2
        (by rw [mul_comm]; exact hsum)
      _ = _ := by
        dsimp [residueConst, l]
        field_simp [hM'.ne',hN.ne']
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin⟩

end KAM.II.Packet


