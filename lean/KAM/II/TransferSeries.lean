import KAM.II.TransferShift

/-! Summing over all shifts with a weighted multiplier. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def shiftTerm (ω : ℝ) (B : Strip.Seq) (j : ℤ) :=
  inverse false ω (fun k => inverse true ω B (k-j))

theorem inverse_all_norm (ω : ℝ) (B : Strip.Seq) (back : Bool) (k : ℤ) :
    ‖inverse back ω B k‖ = (chord ω k)⁻¹ * ‖B k‖ := by
  by_cases hk : k = 0
  · simp [hk,chord,symbol]
  exact inverse_norm _ _ _ hk

theorem shift_row (ω ρ : ℝ) (B : Strip.Seq) (k j : ℤ) :
    mass ρ (shiftTerm ω B j) k = row ω ρ B (k-j) j := by
  rw [mass,shiftTerm,inverse_all_norm,inverse_all_norm,row,sub_add_cancel]
  ring

theorem shifted_series (ω : ℝ) (B b : Strip.Seq) :
    inverse false ω (conv b (inverse true ω B)) =
      series (fun j => b j • shiftTerm ω B j) := by
  funext k
  change solvePlus ω (conv b (inverse true ω B)) k =
    ∑' j, b j * solvePlus ω (fun i => inverse true ω B (i-j)) k
  simp only [solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,conv]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  ring

def front (C : ℝ) := 2*Real.exp (4*Real.pi)*C
def back (J : ℝ) := 100*sourceCost*J^2

theorem front_pos (hc : 0 < C) : 0 < front C := by unfold front; positivity
theorem back_pos (hj : 0 < J) : 0 < back J := by unfold back; have := sourceCost_pos; positivity
def shiftBudget (C J R A : ℝ) := (front C * A + back J)*R^2

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem shift_mem (fine : Bool) (j : ℤ) :
    Mem (tiny L) (shiftTerm ω B j) ∧ size (tiny L) (shiftTerm ω B j) ≤
      shiftBudget C J (centralScale P Q L) (allowance fine P Q L F M) * W (thin L) P j := by
  have hh (s : Finset ℤ) : ∑ k ∈ s, mass (tiny L) (shiftTerm ω B j) k ≤
      shiftBudget C J (centralScale P Q L) (allowance fine P Q L F M) * W (thin L) P j := by
    let t := s.image (fun k => k-j)
    have hv := h.shift_bound t j fine
    unfold t at hv
    rw [Finset.sum_image (by intro x _ y _ he; change x-j = y-j at he; omega)] at hv
    simp_rw [shift_row]
    apply hv.trans
    have hw : 1 ≤ W (thin L) P j :=
      one_le_mul_of_one_le_of_one_le (by linarith [extra_ge (P:ℝ) j])
        (weight_ge_one (by unfold thin; positivity) _)
    have ha := allowance_nn fine P Q L F (residue_positive h.realmem h.res)
    have hc := front_pos h.hc
    refine (add_le_add (le_mul_of_one_le_right
      (by positivity : 0 ≤ front C*(centralScale P Q L)^2*allowance fine P Q L F M) hw)
      le_rfl).trans_eq ?_
    unfold shiftBudget back
    ring
  have hs := summable_of_sum_le (mass_nonneg _ _) hh
  exact ⟨hs,hs.tsum_le_of_sum_le hh⟩

theorem shift_total (fine : Bool) {T : ℝ} (hb : Total (thin L) P T b) :
    let v := inverse false ω (conv b (inverse true ω B))
    Mem (tiny L) v ∧ size (tiny L) v ≤
      shiftBudget C J (centralScale P Q L) (allowance fine P Q L F M) * T := by
  let U := shiftBudget C J (centralScale P Q L) (allowance fine P Q L F M)
  let f := fun j : ℤ => b j • shiftTerm ω B j
  have hf (j : ℤ) : Mem (tiny L) (f j) := ((h.shift_mem fine j).1.scale _).1
  have he (j : ℤ) : size (tiny L) (f j) ≤ U*(W (thin L) P j * ‖b j‖) := by
    obtain ⟨hm,ht⟩ := h.shift_mem fine j
    rw [← mul_assoc,mul_comm _ (‖b j‖)]
    exact (hm.scale (b j)).2.trans_le (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have hs := Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) he (hb.1.mul_left U)
  obtain ⟨hm,ht⟩ := series_bound hf hs
  dsimp only
  rw [shifted_series]
  refine ⟨hm,(ht.trans (hs.tsum_le_tsum he (hb.1.mul_left U))).trans ?_⟩
  rw [tsum_mul_left]
  have ha := allowance_nn fine P Q L F (residue_positive h.realmem h.res)
  have hc := front_pos h.hc
  have hj := back_pos h.hj
  exact mul_le_mul_of_nonneg_left hb.2 (by unfold U shiftBudget; positivity)

end Frame
end KAM.II.Transfer
