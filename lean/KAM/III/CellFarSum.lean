import KAM.III.CellFarIntegral
import KAM.III.CellFarCount

/-! A uniform sum of the discarded translations for one pair of cells. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


def farSet (P U ν : ℕ) (C w : ℝ) := indices P \ nearby P U ν C w

theorem far_sum (s : Scale P U L l w) (h : Signal P H G B) (ha : Weight A M)
    (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hC : 1 ≤ C)
    (hf : ∀ j ∈ farSet P U ν C w, Far I P G B n (node P j) (shift P U ν j)) :
    (∑ j ∈ farSet P U ν C w, ‖I.integral A H P ν j n‖) ≤ (P:ℝ)^(-0.55:ℝ) := by
  let p := (P:ℝ)
  let f := fun j => ‖I.integral A H P ν j n‖
  let T := farSet P U ν C w
  let b := fun j => |shift P U ν j| ≤ p^(-0.8:ℝ)
  let R := T.filter fun j => ¬ b j
  let S := R.filter fun j => |shift P U ν j| ≤ p^(-0.49:ℝ)
  have hp := s.toLarge
  have h₁ : (∑ j ∈ T.filter b, f j) ≤ p^(-0.5509:ℝ) := by
    have hc := shift_count (S:=T.filter b) (U:=U) (ν:=ν) hp
      (by norm_num : (-1:ℝ) ≤ -0.8) (fun j hj => (mem_filter.mp hj).2)
    refine (hp.sum hc (b:=0.728-0.489-(1.99+ -1)) ?_).trans (hp.raise (by norm_num))
    intro j hj
    have ht := (mem_filter.mp hj).1
    have hv := mem_sdiff.mp ht
    exact far_integral s h ha hm (by norm_num) (by norm_num)
      (far_lower hp hC hv.1 hv.2) (hf j ht)
  have h₂ : (∑ j ∈ R, f j) ≤ p^(-0.5509:ℝ) := by
    have hc := shift_count (S:=S) (U:=U) (ν:=ν) hp
      (by norm_num : (-1:ℝ) ≤ -0.49) (fun j hj => (mem_filter.mp hj).2)
    have he : ∑ j ∈ S, f j = ∑ j ∈ R, f j := by
      refine sum_subset (filter_subset ..) ?_
      intro j hj h'
      have hb : p^(-0.49:ℝ) < |shift P U ν j| :=
        lt_of_not_ge fun h₃ => h' (mem_filter.mpr ⟨hj,h₃⟩)
      exact norm_eq_zero.mpr (I.void ((I.length s).trans_lt hb) A H n)
    rw [← he]
    refine (hp.sum hc (b:=0.528-0.489-(1.99+ -0.8)) ?_).trans (hp.raise (by norm_num))
    intro j hj
    have ht := mem_filter.mp (mem_filter.mp hj).1
    exact far_integral s h ha hm (by norm_num) (by norm_num) (le_of_not_ge ht.2) (hf j ht.1)
  change ∑ j ∈ T, f j ≤ _
  rw [← sum_filter_add_sum_filter_not T b f]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  exact ((hp.two.mul (hp.power _)).relax (by norm_num [fee])).le

end KAM.III.Cells
