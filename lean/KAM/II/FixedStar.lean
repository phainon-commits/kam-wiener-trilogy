import KAM.II.FixedBase

/-! The successor tail is bounded using the actual chord at each
denominator. Supremum arguments do not assume attainment at infinity. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

theorem D_le_cap (r : ℝ) (h : i ≤ n) : D hw r i ≤ cap hw r n :=
  le_ciSup (Set.finite_range (fun j : Fin (n+1) => D hw r j.val)).bddAbove
    (⟨i,Nat.lt_succ_of_le h⟩ : Fin (n+1))

theorem cap_ge (r : ℝ) (n : ℕ) : 1 ≤ cap hw r n := by
  apply le_trans _ (D_le_cap hw r (Nat.zero_le n))
  have h := one_le_pow₀ (Qge hw 0) (n := 2)
  simpa [D,P] using h

theorem cap_attained (r : ℝ) (n : ℕ) : ∃ i ≤ n, cap hw r n = D hw r i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1)))
    (fun j => D hw r j.val) Finset.univ_nonempty
  have he := Nat.le_of_lt_succ i.isLt
  exact ⟨i.val,he,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ j))
    (D_le_cap hw r he)⟩

theorem T_le_cap (r : ℝ) (n : ℕ) : T hw r n ≤ cap hw r n :=
  max_le (cap_ge hw r n) (D_le_cap hw r le_rfl)

theorem strict {i : ℕ} (hi : 0 < i) :
    (CF.pair hw i).q < (CF.pair hw i).Q := by
  cases i with
  | zero => omega
  | succ j => exact (CF.pair hw j).step_strict hw

theorem star_le {B : ℝ} (h : ∀ j, n < j → (CF.pair hw j).W A ≤ B) :
    star hw A n ≤ B := by
  let _ : Nonempty {j : ℕ // n < j} := ⟨⟨n+1,Nat.lt_succ_self n⟩⟩
  exact ciSup_le fun j => h j.val j.property

theorem le_star (hb : BddAbove (Set.range (K ω A))) (hi : n < i) :
    (CF.pair hw i).W A ≤ star hw A n := by
  obtain ⟨B,hB⟩ := hb
  have hm : BddAbove (Set.range (fun j : {j : ℕ // n < j} =>
      (CF.pair hw j.val).W A)) := by
    refine ⟨(2*Real.pi)^2 * B,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ((CF.pair hw j.val).W_le_K (strict hw (Nat.zero_lt_of_lt j.property)) A).trans
      (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self _)) (sq_nonneg _))
  exact le_ciSup hm ⟨i,hi⟩

theorem star_pos (hb : BddAbove (Set.range (K ω A))) (n : ℕ) : 0 < star hw A n :=
  ((CF.pair hw (n+1)).W_pos A).trans_le (le_star hw hb (Nat.lt_succ_self n))

theorem star_floor (hb : BddAbove (Set.range (K ω A))) (n : ℕ) :
    Q hw n ^ (2-A) ≤ star hw A n := by
  rw [sub_eq_add_neg,Real.rpow_add (Qpos hw n),Real.rpow_two,mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Qpos hw n).le
    (PQ hw (n+1)) 2) (Real.rpow_nonneg (Qpos hw n).le _)).trans
    (le_star hw hb (Nat.lt_succ_self n))

theorem W_D (r s : ℝ) (n : ℕ) :
    (CF.pair hw n).W (r-s) = D hw r n * P hw n ^ (s-2) := by
  change P hw n ^ (-(r-s)) * Q hw n ^ 2 = _
  rw [D,mul_right_comm,← Real.rpow_add (Ppos hw n)]
  ring_nf

end Fixed
end KAM.II
