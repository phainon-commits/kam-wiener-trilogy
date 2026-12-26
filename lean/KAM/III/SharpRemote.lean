import KAM.II.TransferDelta

/-! Gain a small factor on every omitted diagonal row outside the central band. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

def SmallTail (P L : ℕ) (B : Strip.Seq) (T : ℝ) : Prop :=
  ∀ i : ℤ, (L:ℝ)/10 < |(i:ℝ)-L| →
    mass (thin L) B i ≤ sourceCost*((P:ℝ)/L)^2*T

variable (h : Frame ω P Q L J M C F B d)
include h

theorem remote_sharp (ht : 0 ≤ T) (htail : SmallTail P L B T)
    (s : Finset ℤ) (hs : ∀ i ∈ s, ¬ mainShift L i 0) :
    ∑ i ∈ s, row ω (tiny L) B i 0 ≤ sourceCost*J^2*T*(centralScale P Q L)^2 := by
  have hh := h.damped s
  have hv := sourceCost_pos
  have he (i : ℤ) (hi : i ∈ s) :
      row ω (tiny L) B i 0 ≤ sourceCost*((P:ℝ)/L)^2*T*(damp ω (tiny L) i)^2 := by
    have hf := lt_of_not_ge (mt (zero_shift L i).mpr (hs i hi))
    have hw := weight_shift h.l i 0
    simp only [add_zero,weight_zero,mul_one] at hw
    have hr := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (chord ω i)⁻¹ * (chord ω i)⁻¹ * ‖B i‖ by unfold chord; positivity)
    have hg := mul_le_mul_of_nonneg_right (htail i hf) (sq_nonneg (damp ω (tiny L) i))
    apply le_trans _ hg
    unfold row mass damp
    rw [add_zero]
    convert hr using 1 <;> ring
  apply (Finset.sum_le_sum he).trans
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  unfold centralScale
  ring

theorem uncovered_sharp (fine : Bool) (ht : 0 ≤ T) (htail : SmallTail P L B T) (s : Finset ℤ) (hs : ∀ i ∈ s, ¬ retain fine P L i) :
    ∑ i ∈ s, row ω (tiny L) B i 0 ≤
      (front C * spill fine Q L M + sourceCost*J^2*T) * (centralScale P Q L)^2 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => mainShift L i 0)]
  have ha := h.discarded fine (s.filter (fun i => mainShift L i 0))
    (fun i hi => hs i (Finset.mem_filter.mp hi).1) (fun i hi => (Finset.mem_filter.mp hi).2)
  have hb := remote_sharp h ht htail (s.filter (fun i => ¬ mainShift L i 0))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  exact (add_le_add ha hb).trans_eq (by ring)

theorem diagonal_sharp (fine : Bool) (ht : 0 ≤ T) (htail : SmallTail P L B T) :
    let v := shiftTerm ω B 0 - diagonal ω P L B fine
    Mem (tiny L) v ∧ size (tiny L) v ≤
      (front C * spill fine Q L M + sourceCost*J^2*T) * (centralScale P Q L)^2 := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, mass (tiny L) (shiftTerm ω B 0 - diagonal ω P L B fine) i ≤
      (front C * spill fine Q L M + sourceCost*J^2*T) * (centralScale P Q L)^2 := by
    apply le_trans _ (uncovered_sharp h fine ht htail (s.filter (fun i => ¬ retain fine P L i))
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


end KAM.III.Sharp
