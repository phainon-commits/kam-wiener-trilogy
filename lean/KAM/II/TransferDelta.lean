import KAM.II.TransferDiagonal
import KAM.II.TransferScalar

/-! Exact remainder after either choice of main term. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem uncovered (fine : Bool) (s : Finset ℤ) (hs : ∀ i ∈ s, ¬ retain fine P L i) :
    ∑ i ∈ s, row ω (tiny L) B i 0 ≤
      (front C * spill fine Q L M + 2*back J) * (centralScale P Q L)^2 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => mainShift L i 0)]
  have ha := h.discarded fine (s.filter (fun i => mainShift L i 0))
    (fun i hi => hs i (Finset.mem_filter.mp hi).1) (fun i hi => (Finset.mem_filter.mp hi).2)
  have hb := h.remote_sum (s.filter (fun i => ¬ mainShift L i 0)) 0
    (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [show W (thin L) (P:ℝ) 0 = 2 by simp [W,extra]] at hb
  exact (add_le_add ha hb).trans_eq (by unfold back; ring)

theorem diagonal_error (fine : Bool) :
    let v := shiftTerm ω B 0 - diagonal ω P L B fine
    Mem (tiny L) v ∧ size (tiny L) v ≤
      (front C * spill fine Q L M + 2*back J) * (centralScale P Q L)^2 := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, mass (tiny L) (shiftTerm ω B 0 - diagonal ω P L B fine) i ≤
      (front C * spill fine Q L M + 2*back J) * (centralScale P Q L)^2 := by
    apply le_trans _ (h.uncovered fine (s.filter (fun i => ¬ retain fine P L i))
      (fun i hi => (Finset.mem_filter.mp hi).2))
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases he : retain fine P L i
    · simp [mass,diagonal,he]
    rw [if_pos he,show mass (tiny L) (shiftTerm ω B 0 - diagonal ω P L B fine) i =
      mass (tiny L) (shiftTerm ω B 0) i by simp [mass,diagonal,he],shift_row,sub_zero]
  have hh := summable_of_sum_le (mass_nonneg _ _) hb
  exact ⟨hh,hh.tsum_le_of_sum_le hb⟩

end Frame

def middle (ω : ℝ) (b B : Strip.Seq) :=
  inverse false ω (adjusted b (inverse true ω B))

def correction (ω : ℝ) (b B : Strip.Seq) :=
  (-conv b (inverse true ω B) 0 / b 0) • inverse false ω b

theorem middle_split (hb : Mem 0 b) (hz : Mem 0 (inverse true ω B)) :
    middle ω b B = shiftTerm ω B 0 +
      inverse false ω (conv (b-unit) (inverse true ω B)) + correction ω b B := by
  have he := hb.sub_conv (unit_mem 0) hz le_rfl
  rw [show conv unit (inverse true ω B) = inverse true ω B from unit_conv _] at he
  rw [middle,adjusted,he,correction,show shiftTerm ω B 0 =
    inverse false ω (inverse true ω B) by simp [shiftTerm]]
  change solvePlus ω _ = solvePlus ω _ + solvePlus ω _ + _ • solvePlus ω _
  simp only [solvePlus,map_add,map_smul,map_sub]
  abel

theorem center_error (hr : 0 ≤ ρ) (hu : Mem ρ (D u)) (hd : size ρ (D u) ≤ 1/16)
    (hw : Mem ρ B) (hz : B 0 = 0) :
    let x := centeredProduct (Newton.slope u) B - B
    Mem ρ x ∧ size ρ x ≤ 5*size ρ (D u) * size ρ B := by
  have ha : Pair ρ 2 (size ρ (D u)) (Newton.slope u) unit := by
    refine ⟨mem_slope hu,unit_mem _,slope_size hu hd,by rw [unit_size]; norm_num,?_⟩
    rw [Newton.slope,add_sub_cancel_left]
  have he : Pair ρ (size ρ B) 0 B B := ⟨hw,hw,le_rfl,le_rfl,by rw [sub_self,size_zero]⟩
  have ht := ha.center he hr
  rw [show centeredProduct unit B = B by
    rw [centeredProduct,show conv unit B = B from unit_conv _,hz,zero_smul,sub_zero],
    mul_zero,add_zero] at ht
  exact ⟨(ht.left.sub ht.right).1,ht.gap⟩

end KAM.II.Transfer
