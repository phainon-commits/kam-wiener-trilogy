import KAM.II.TransferCore

/-! A bound for the projected mass valid outside the transfer range. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip
variable {ω M C : ℝ} {P Q L : ℕ} {F : Strip.Seq} {d : ℤ → ℝ}


theorem selected_image (hp : 0 < P) {i : ℤ} (hi : selected P L i) :
    i ∈ (Finset.range (2*L/P+1)).image (fun j : ℕ => (P:ℤ)*j) := by
  obtain ⟨ha,j,hj⟩ := hi
  have h₀ : 0 ≤ i := by
    have h₁ : 0 ≤ (i:ℝ) := by linarith [(abs_le.mp ha).1, Nat.cast_nonneg (α:=ℝ) L]
    exact_mod_cast h₁
  have h₂ : i ≤ 2*(L:ℤ) := by
    have h₁ : (i:ℝ) ≤ 2*L := by linarith [(abs_le.mp ha).2, Nat.cast_nonneg (α:=ℝ) L]
    exact_mod_cast h₁
  have h₃ : 0 ≤ j := by
    rw [hj] at h₀
    exact nonneg_of_mul_nonneg_right h₀ (show (0:ℤ) < P by positivity)
  apply Finset.mem_image.mpr
  refine ⟨j.toNat,?_,by rw [Int.toNat_of_nonneg h₃,hj]⟩
  rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp,mul_comm]
  have h₄ : (P:ℤ)*↑j.toNat ≤ 2*(L:ℤ) := by rw [Int.toNat_of_nonneg h₃,← hj]; exact h₂
  exact_mod_cast h₄

theorem projected_count (hp : 0 < P) (L : ℕ) (h : ∀ i, ‖F i‖ ≤ 1) :
    projectedMass P L F ≤ 2*(L:ℝ)/P+1 := by
  let s := (Finset.range (2*L/P+1)).image (fun j : ℕ => (P:ℤ)*j)
  have hz (i : ℤ) (hi : i ∉ s) : pick P L F i = 0 := by
    rw [pick,if_neg (fun hm => hi (selected_image hp hm))]
  change (∑' i, pick P L F i) ≤ _
  rw [tsum_eq_sum hz]
  refine (Finset.sum_le_sum (s := s) (fun i _ => (pick_le P L F i).trans (h i))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hs : s.card ≤ 2*L/P+1 := by
    unfold s
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  apply (Nat.cast_le.mpr hs : (s.card:ℝ) ≤ ((2*L/P+1:ℕ):ℝ)).trans
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (2*L) P

end KAM.II.Transfer
