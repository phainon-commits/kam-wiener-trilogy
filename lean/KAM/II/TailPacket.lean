import KAM.II.TailEnergy
import KAM.II.PacketWeight

/-! Only one derivative is needed to restrict a large absolute
Fourier sum to an interval of carriers. -/
noncomputable section
namespace KAM.II.Packet
open I.Strip

variable {ψ d : ℝ → ℝ} {b D : ℝ}

theorem outside_weight (hb : 1 ≤ b) (S : Finset ℤ)
    (hs : ∀ i ∈ S, b < |(i:ℝ)|) :
    (∑ i ∈ S, (|(i:ℝ)|⁻¹)^2) ≤ 12/b := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hw,hu⟩ := weight_summable (1/b) (by positivity) ((div_le_one hb').mpr hb)
  have ht := (hw.sum_le_tsum S (fun i _ => weight_nonneg _ i)).trans hu
  calc
    _ ≤ ∑ i ∈ S, (4/b^2)*weight (1/b) i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp := hs i hi
      have hx := hb'.trans hp
      have he : b^2*(1+1/b*|(i:ℝ)|)^2 ≤ 4*|(i:ℝ)|^2 := by
        rw [← mul_pow,mul_add,mul_one,← mul_assoc,mul_one_div_cancel hb'.ne',one_mul]
        exact (pow_le_pow_left₀ (by positivity) (by linarith : b+|(i:ℝ)| ≤ 2*|(i:ℝ)|) 2).trans_eq
          (by ring)
      rw [weight,inv_pow,← one_div,div_mul_div_comm,mul_one,div_le_div_iff₀
        (by positivity) (by positivity),one_mul]
      exact he
    _ ≤ 4/b^2*(3/(1/b)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp;ring

theorem tail_finite (hd : ∀ x, HasDerivAt ψ (d x) x) (hc : Continuous d)
    (hp : Function.Periodic (fun x => waveR (ψ x)) 1)
    (hu : ∀ x, |d x| ≤ D) (hb : 1 ≤ b) (S : Finset ℤ)
    (hs : ∀ i ∈ S, b < |(i:ℝ)|) :
    (∑ i ∈ S, ‖packetFourier ψ i‖) ≤ Real.sqrt (12/b)*D := by
  have hx := (abs_nonneg _).trans (hu 0)
  let F := fun i : ℤ => |(i:ℝ)|⁻¹
  let G := fun i : ℤ => |(i:ℝ)| * ‖packetFourier ψ i‖
  have he : ∑ i ∈ S, ‖packetFourier ψ i‖ = ∑ i ∈ S, F i * G i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht := (zero_lt_one.trans_le hb).trans (hs i hi)
    unfold F G
    rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  rw [he]
  apply (Real.sum_mul_le_sqrt_mul_sqrt S F G).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (outside_weight hb S hs))
    ((Real.sqrt_le_sqrt (slope_energy hd hc hp hu S)).trans_eq (Real.sqrt_sq hx))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end KAM.II.Packet
