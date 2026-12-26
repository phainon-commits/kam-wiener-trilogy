import KAM.II.TransferData
import Mathlib.Data.Int.ModEq

/-! Summing a periodic square majorant against an arbitrary shift of
the carrier. The summation uses only the largest residue mass. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip
variable {ω M C : ℝ} {P Q L : ℕ} {F : Strip.Seq} {d : ℤ → ℝ}


theorem residue_part (hf : Mem 0 F) (h : ResidueBound P F M) (s : Finset ℤ) (b : ℤ) :
    ∑ i ∈ s, (if i % (P:ℤ) = b % (P:ℤ) then ‖F i‖ else 0) ≤ M := by
  let f := fun i : ℤ => if i % (P:ℤ) = b % (P:ℤ) then ‖F i‖ else 0
  have hn (i) : 0 ≤ f i := by unfold f; split <;> positivity
  have hu : Summable f := Summable.of_nonneg_of_le hn
    (fun i => by unfold f; split <;> simp) (hf.abs_summable le_rfl)
  exact (hu.sum_le_tsum s (fun i _ => hn i)).trans (h b)

theorem residue_positive (hf : Mem 0 F) (h : ResidueBound P F M) : 0 ≤ M := by
  simpa using (residue_part hf h ∅ 0)

theorem residue_weight (hp : 0 < P) (hf : Mem 0 F) (h : ResidueBound P F M)
    (hd : ∀ i, d (i % (P:ℤ)) = d i) (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, (d (i+j))^2 * ‖F i‖ ≤
      (∑ a ∈ Finset.range P, (d a)^2) * M := by
  let b := fun a : ℕ => (a:ℤ)-j
  let v := fun i : ℤ => fun a : ℕ =>
    (d a)^2 * (if i % (P:ℤ) = b a % (P:ℤ) then ‖F i‖ else 0)
  have he (i : ℤ) : (d (i+j))^2 * ‖F i‖ ≤ ∑ a ∈ Finset.range P, v i a := by
    let k := (i+j) % (P:ℤ)
    have hk : 0 ≤ k := Int.emod_nonneg _ (by positivity)
    have hl : k < P := Int.emod_lt_of_pos _ (by positivity)
    have hmem : k.toNat ∈ Finset.range P := Finset.mem_range.mpr (by omega)
    have he : i ≡ b k.toNat [ZMOD (P:ℤ)] := by
      unfold b
      rw [Int.toNat_of_nonneg hk,Int.modEq_iff_dvd]
      have hm : i+j ≡ k [ZMOD (P:ℤ)] := by
        change k = k % (P:ℤ)
        exact (Int.emod_eq_of_lt hk hl).symm
      rw [show k-j-i = k-(i+j) by ring]
      exact Int.modEq_iff_dvd.mp hm
    have hv : v i k.toNat = (d (i+j))^2 * ‖F i‖ := by
      unfold v
      rw [if_pos (show i % (P:ℤ) = b k.toNat % (P:ℤ) from he),
        Int.toNat_of_nonneg hk,show d k = d (i+j) from hd _]
    rw [← hv]
    exact Finset.single_le_sum (f := v i) (fun a _ => by unfold v; split <;> positivity) hmem
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  unfold v
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (residue_part hf h s (b a)) (sq_nonneg _)

def otherResidue (P : ℕ) (d : ℤ → ℝ) (i : ℤ) := if (P:ℤ) ∣ i then 0 else d i

theorem other_period (h : ResidueCost ω P Q L C d) (i : ℤ) :
    otherResidue P d (i % (P:ℤ)) = otherResidue P d i := by
  simp only [otherResidue,h.period,Int.dvd_iff_emod_eq_zero,Int.emod_emod]

theorem other_sum (h : ResidueCost ω P Q L C d) :
    (∑ i ∈ Finset.range P, (otherResidue P d i)^2) ≤ C * (P:ℝ)^2 := by
  refine le_trans ?_ h.other
  apply Finset.sum_le_sum
  intro a _
  unfold otherResidue
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  split
  · norm_num; positivity
  exact le_rfl

end KAM.II.Transfer
