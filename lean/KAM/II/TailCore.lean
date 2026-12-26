import KAM.II.TailPacket
import KAM.I.WienerProject

/-! A cutoff directly in integer indices. -/
noncomputable section
namespace KAM.II.Packet
open I.Wiener (indices)

theorem tail_core {ψ d : ℝ → ℝ} {D b : ℝ}
    (hd : ∀ x, HasDerivAt ψ (d x) x) (hc : Continuous d)
    (hp : Function.Periodic (fun x => waveR (ψ x)) 1)
    (hu : ∀ x, |d x| ≤ D) (hb : 1 ≤ b) :
    (∑' i : ℤ, ‖packetFourier ψ i‖) ≤
      (∑ i ∈ indices ⌊b⌋₊, ‖packetFourier ψ i‖) + Real.sqrt (12/b)*D := by
  have hb' := zero_le_one.trans hb
  refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) ?_
  intro S
  rw [← Finset.sum_inter_add_sum_sdiff S (indices ⌊b⌋₊)]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => norm_nonneg _))
  apply tail_finite hd hc hp hu hb
  intro i hi
  have hx := (Finset.mem_sdiff.mp hi).2
  rw [I.Wiener.mem_indices,not_le] at hx
  have he : (i.natAbs:ℝ) = |(i:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [← he]
  exact (Nat.floor_lt hb').mp hx

end KAM.II.Packet
