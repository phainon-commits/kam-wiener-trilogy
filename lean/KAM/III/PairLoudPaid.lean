import KAM.III.PairLoudCellCharts

noncomputable section
namespace KAM.III.History.LoudPhase

namespace CenterData
variable (d : CenterData)

theorem paid_linear {L i : ℤ} (hL : d.P ∣ L) (hi : d.P ∣ i) (ell n : ℤ) (u : ℝ) :
    ∃ j : ℤ, (L:ℝ)*(d.A ell+(1-d.ratio)*d.X ell n) -
      (i:ℝ)*((n:ℝ)/d.U+u-d.common ell n u/d.U)=j := by
  obtain ⟨k,hk⟩ := d.shift_integral d.divisible_shift ell n u
  obtain ⟨L',hL'⟩ := hL
  obtain ⟨i',hi'⟩ := hi
  have hU : (d.U:ℝ) ≠ 0 := by exact_mod_cast d.Upos.ne'
  have he : d.A ell+(1-d.ratio)*d.X ell n =
    (n:ℝ)/d.U+u-d.common ell n u/d.U := by
    unfold common X
    field_simp
    ring
  refine ⟨(L'-i')*k,?_⟩
  rw [he,hL',hi']
  push_cast
  linear_combination ((L':ℝ)-i')*hk

theorem paid_cube_mod (ell n : ℤ) :
    ∃ j : ℤ, (((n-d.mp*ell)^3:ℤ):ℝ)/d.m -
      (((n-d.center ell)^3:ℤ):ℝ)/d.m=j := by
  have hm : d.m ∣ (n-d.mp*ell)-(n-d.center ell) := by
    refine ⟨(d.E*ell)/d.D,?_⟩
    unfold center
    ring
  obtain ⟨j,hj⟩ := cube_residue _ _ _ hm
  refine ⟨j,?_⟩
  have hm' : (d.m:ℝ) ≠ 0 := by exact_mod_cast d.mpos.ne'
  have he := congrArg (fun x : ℤ => (x:ℝ)) hj
  push_cast at he
  rw [← sub_div,← Int.cast_sub,hj,Int.cast_mul,mul_div_cancel_left₀ _ hm']

end CenterData

namespace Tuning

theorem cubic_coefficient (s : Tuning) :
    s.L*((1-s.ratio)*s.b^2/6+s.C₃)/s.U^3=s.K₃*(1+s.κ) := by
  unfold K₃ C₃
  ring

end Tuning

end KAM.III.History.LoudPhase
