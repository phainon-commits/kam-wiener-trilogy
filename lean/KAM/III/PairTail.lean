import KAM.III.PairPrevious
import KAM.II.FixedStar

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.I.Strip
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem index_mono : Monotone h.index := monotone_nat_of_le_succ fun j =>
  (Nat.le_add_right _ 2).trans (h.separated j)

include h

theorem denW_global (i : ℕ) :
    (CF.pair hw i).W r ≤ 4*(CF.den hw i:ℝ)^(4-r) := by
  let p : ℝ := CF.den hw i
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw i)
  change p^(-r)*(CF.den hw (i+1):ℝ)^2 ≤ _
  calc
    _ ≤ p^(-r)*(2*p^(2:ℝ))^2 := by
      gcongr
      exact h.successor_cap i
    _ = 4*p^(4-r) := by
      rw [show (2*p^(2:ℝ))^2 = 4*p^(4:ℝ) by
        rw [Real.rpow_two,show (4:ℝ)=2+2 by norm_num,Real.rpow_add hp,Real.rpow_two]
        ring]
      rw [mul_left_comm,← Real.rpow_add hp]
      congr 2
      ring
    _ = _ := rfl

theorem ordinary_successor (i : ℕ) (hi : 1 ≤ i)
    (ho : ∀ j, i ≠ h.index j ∧ i ≠ h.index j+1) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ) := by
  rw [h.ordinary i hi ho,Nat.cast_add,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.sub_le i 1)))

theorem denW_ordinary (i : ℕ) (hi : 1 ≤ i)
    (ho : ∀ j, i ≠ h.index j ∧ i ≠ h.index j+1) :
    (CF.pair hw i).W r ≤ 4*(CF.den hw i:ℝ)^(2-r) := by
  let p : ℝ := CF.den hw i
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw i)
  change p^(-r)*(CF.den hw (i+1):ℝ)^2 ≤ _
  calc
    _ ≤ p^(-r)*(2*p)^2 := by
      gcongr
      exact h.ordinary_successor i hi ho
    _ = 4*p^(2-r) := by
      rw [show (2*p)^2 = 4*p^(2:ℝ) by rw [Real.rpow_two]; ring,
        mul_left_comm, ← Real.rpow_add hp]
      congr 2
      ring
    _ = _ := rfl

theorem tail_after_Q (j i : ℕ) (hi : h.index j+2 ≤ i) :
    (CF.pair hw i).W r ≤ 4*(h.Q j:ℝ)^(2-r) := by
  by_cases he : ∃ a, i=h.index a ∨ i=h.index a+1
  · obtain ⟨a,ha⟩ := he
    have hja : j+1 ≤ a := by
      by_contra! ht
      have hm := h.index_mono (show a ≤ j by omega)
      omega
    have hm : (h.U (j+1):ℝ) ≤ CF.den hw i := by
      refine Nat.cast_le.mpr (KAM.II.den_mono hw ?_)
      have hh := h.index_mono hja
      omega
    have hp : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr (den_pos hw _)
    refine (h.denW_global i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (Real.rpow_le_rpow_of_nonpos hp hm (by norm_num [r])).trans (h.delay_eq j)
  · refine (h.denW_ordinary i (by omega)
      (fun a => ⟨fun hh => he ⟨a,Or.inl hh⟩,fun hh => he ⟨a,Or.inr hh⟩⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (den_pos hw (h.index j+2))) (Nat.cast_le.mpr (KAM.II.den_mono hw hi))
      (by norm_num [r])) (by norm_num)

theorem star_P (j : ℕ) : (h.Q j:ℝ)^(2-r) ≤ KAM.II.Fixed.star hw r (h.index j+1) ∧
    KAM.II.Fixed.star hw r (h.index j+1) ≤ 4*(h.Q j:ℝ)^(2-r) := by
  have hb := h.data.bdd
  have hb' : BddAbove (Set.range (K ω r)) := by simpa using hb
  refine ⟨KAM.II.Fixed.star_floor hw hb' _, KAM.II.Fixed.star_le hw ?_⟩
  intro i hi
  exact h.tail_after_Q j i (by omega)

theorem star_U (j : ℕ) :
    (CF.pair hw (h.index j+1)).W r ≤ KAM.II.Fixed.star hw r (h.index j) ∧
      KAM.II.Fixed.star hw r (h.index j) ≤ 4*(CF.pair hw (h.index j+1)).W r := by
  have hb : BddAbove (Set.range (K ω r)) := by simpa using h.data.bdd
  have hfloor := KAM.II.Fixed.star_floor hw hb (h.index j+1)
  have hP : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  have hQ : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  have hpq : (h.P j:ℝ) ≤ h.Q j := Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.le_succ _))
  have hW : (h.Q j:ℝ)^(2-r) ≤ (CF.pair hw (h.index j+1)).W r := by
    change (h.Q j:ℝ)^(2-r) ≤ (h.P j:ℝ)^(-r)*(h.Q j:ℝ)^2
    rw [sub_eq_add_neg, Real.rpow_add hQ, Real.rpow_two, mul_comm ((h.Q j:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hP hpq (by norm_num [r])) (sq_nonneg _)
  refine ⟨KAM.II.Fixed.le_star hw hb (Nat.lt_succ_self _),KAM.II.Fixed.star_le hw ?_⟩
  intro i hi
  by_cases he : i=h.index j+1
  · subst i
    exact le_mul_of_one_le_left ((CF.pair hw (h.index j+1)).W_pos r).le (by norm_num)
  · exact (h.tail_after_Q j i (by omega)).trans (mul_le_mul_of_nonneg_left hW (by norm_num))

end KAM.III.SparsePairs

