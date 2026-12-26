import KAM.III.CellNearOnly
import KAM.III.CellDiagonal

/-! Normalized correlation budget including the diagonal and the two shift ranges. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem average_part (s : Scale P U L l w) (hv : Valid T J P l w G D)
    (h : Signal P H G B) (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hC : 1 ≤ C)
    (hf : ∀ i ∈ T, Away (J i) P D G B C w) (hd : 0 < D) :
    average T J A H P D ≤ (P:ℝ)^(-0.04:ℝ)+(P:ℝ)^(0.002:ℝ)/D+part T J A H P D C w := by
  have hd₀ : 0 < (D:ℝ) := by exact_mod_cast hd
  have he : ∀ f : ℕ → ℝ, (∑ ν ∈ range D, f ν) = f 0 + ∑ ν ∈ Ico 1 D, f ν := by
    intro f
    rw [← Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot hd]
  unfold average part
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun ν hν => drop_far s hv h ha hm hC hf hν)) hd₀.le).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
    he (fun ν => nearSum T J A H P ν C w),add_div,mul_div_cancel_left₀ _ hd₀.ne',
    add_div,← add_assoc]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (near_diagonal s hv H ha C) hd₀.le)) le_rfl

theorem average_budget {E : ℝ} (s : Scale P U L l w) (hv : Valid T J P l w G D)
    (h : Signal P H G B) (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hC : 1 ≤ C)
    (hf : ∀ i ∈ T, Away (J i) P D G B C w) (hd : (P:ℝ)^(0.015:ℝ) ≤ D)
    (he : Under P E 0.000005)
    (hb : part T J A H P D C w ≤ E*(P:ℝ)^(-w-0.00008)) :
    average T J A H P D ≤ (P:ℝ)^(-w-0.00007) := by
  have hp := s.toLarge
  have hr := Real.rpow_pos_of_pos hp.pos (0.015:ℝ)
  have hd₀ := Nat.cast_pos (α:=ℝ) |>.mp (hr.trans_le hd)
  refine (average_part s hv h ha hm hC hf hd₀).trans ?_
  have hx := div_le_div₀ (Real.rpow_nonneg hp.pos.le (0.002:ℝ)) le_rfl hr hd
  refine (add_le_add (add_le_add le_rfl hx) hb).trans ?_
  have hc := (hp.power (-0.04)).plus ((hp.power 0.002).div 0.015) hp.two
  refine (hc.plus (he.mul (hp.power _)) hp.two).relax ?_ |>.le
  unfold fee
  norm_num
  have ht := s.top
  apply add_le_of_le_sub_left
  exact max_le (by linarith) (by linarith)

end KAM.III.Cells
