import KAM.II.TransferData
import Mathlib.Order.Interval.Finset.Nat

/-! Counting the pairs of output rows and carrier indices.
Use the first floor(k/P) multiples of P strictly above 2k. -/
noncomputable section
namespace KAM.II.Pick

def rows (P k : ℕ) :=
  (Finset.range (k/P)).image (fun n => (2*k/P+1+n)*P)

def carriers (g k : ℕ) := (Finset.Icc k (4*k)).filter (fun L => g ∣ L)

variable {P k g i L : ℕ}

theorem rows_card (hp : 0 < P) (k : ℕ) : (rows P k).card = k/P := by
  unfold rows
  rw [Finset.card_image_of_injective _ (by
    intro i j he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hp he)),Finset.card_range]

theorem mem_rows (hp : 0 < P) (hi : i ∈ rows P k) :
    2*k ≤ i ∧ i ≤ 3*k ∧ P ∣ i := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
  rw [Finset.mem_range] at hn
  have hl : 2*k < (2*k/P+1)*P := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hu := (Nat.mul_le_mul_right P (show 1+n ≤ k/P by omega)).trans (Nat.div_mul_le_self k P)
  have hd := Nat.div_mul_le_self (2*k) P
  rw [Nat.add_mul 1] at hu
  refine ⟨?_,?_,dvd_mul_left _ _⟩ <;> rw [Nat.add_mul,Nat.add_mul] <;>
    rw [Nat.add_mul] at hl <;> omega

theorem many (hp : 0 < P) (hk : P ≤ k) : k ≤ 2 * (rows P k).card * P := by
  rw [rows_card hp, Nat.mul_assoc]
  have h₁ : 1 ≤ k/P := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hk)
  have h₂ : k < (k/P+1)*P := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul] at h₂
  have h₃ := Nat.mul_le_mul_right P h₁
  omega

theorem mem_carriers : L ∈ carriers g k ↔ k ≤ L ∧ L ≤ 4*k ∧ g ∣ L := by
  simp only [carriers,Finset.mem_filter,Finset.mem_Icc,and_assoc]

theorem few (hg : 0 < g) (hk : g ≤ k) : (carriers g k).card * g ≤ 5*k := by
  have hu : carriers g k ⊆ (Finset.range (4*k/g+1)).image (fun n => n*g) := by
    intro i hi
    obtain ⟨_,ht,d,hd⟩ := mem_carriers.mp hi
    refine Finset.mem_image.mpr ⟨d,?_,(mul_comm ..).trans hd.symm⟩
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hg,mul_comm,← hd]
    exact ht
  have he := (Finset.card_le_card hu).trans Finset.card_image_le
  rw [Finset.card_range] at he
  apply (Nat.mul_le_mul_right g he).trans
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self (4*k) g
  omega

theorem carrier_exists (hg : 0 < g) (hk : g ≤ k) : (carriers g k).Nonempty := by
  refine ⟨(k/g+1)*g,mem_carriers.mpr ⟨?_,?_,dvd_mul_left _ _⟩⟩
  · exact ((Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)).le
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self k g
  omega

end KAM.II.Pick
