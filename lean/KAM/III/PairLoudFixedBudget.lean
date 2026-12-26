import KAM.III.PairLoudRemainderBudget

noncomputable section
namespace KAM.III.History.Loud

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem IteratedBudget.const (n : ℕ) (v : F) : IteratedBudget n ‖v‖ (fun _ : E => v) := by
  refine ⟨contDiff_const,fun j _ x => ?_⟩
  cases j with
  | zero => simp
  | succ j => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,norm_nonneg]

theorem IteratedBudget.fixed_first {n : ℕ} {B : ℝ} {f : E → F}
    (hf : IteratedBudget (n+1) B f) {v : E} (hv : ‖v‖ ≤ 1) :
    IteratedBudget n (shiftCost n 1*B*‖v‖) (profileStep v f) := by
  have H := hf.profile_shift (IteratedBudget.const (E:=E) n v) hv zero_le_one (0:E)
  change IteratedBudget n _ (fun x => f (x+v)-f x)
  convert H using 1
  · unfold shiftCost
    ring
  · funext x
    simp

theorem IteratedBudget.fixed_second {n : ℕ} {B : ℝ} {f : E → F}
    (hf : IteratedBudget (n+2) B f) {v : E} (hv : ‖v‖ ≤ 1) :
    IteratedBudget n (2*binomBudget n*shiftCost n 1*B*‖v‖^2) (profileSecond v f) := by
  have H := hf.profile_remainder (IteratedBudget.const (E:=E) n v) hv zero_le_one (0 : E)
  have H' := hf.profile_remainder (IteratedBudget.const (E:=E) n (-v))
    (by simpa only [norm_neg] using hv) zero_le_one (0 : E)
  have he : (fun x => f (x+0+v)-f (x+0)-fderiv ℝ f (x+0) v)+
      (fun x => f (x+0+(-v))-f (x+0)-fderiv ℝ f (x+0) (-v))=profileSecond v f := by
    funext x
    simp only [Pi.add_apply,add_zero,map_neg,profileSecond,sub_eq_add_neg,two_smul]
    abel
  have hh := H.add H'
  rw [he,norm_neg] at hh
  convert hh using 1
  ring

theorem IteratedBudget.centered_first {n : ℕ} {B : ℝ} {f : E → F}
    (hf : IteratedBudget (n+2) B f) {v : E} (hv : ‖v‖ ≤ 1) :
    IteratedBudget n (2*binomBudget n*shiftCost n 1*B*‖v‖^2)
      (fun x => f (x+v)-f (x-v)-2 • fderiv ℝ f x v) := by
  have H := hf.profile_remainder (IteratedBudget.const (E:=E) n v) hv zero_le_one (0 : E)
  have H' := hf.profile_remainder (IteratedBudget.const (E:=E) n (-v))
    (by simpa only [norm_neg] using hv) zero_le_one (0 : E)
  have he : (fun x => f (x+0+v)-f (x+0)-fderiv ℝ f (x+0) v)-
      (fun x => f (x+0+(-v))-f (x+0)-fderiv ℝ f (x+0) (-v))=
        (fun x => f (x+v)-f (x-v)-2 • fderiv ℝ f x v) := by
    funext x
    simp only [Pi.sub_apply,add_zero,map_neg,sub_eq_add_neg,two_smul]
    abel
  have hh := H.sub H'
  rw [he,norm_neg] at hh
  convert hh using 1
  ring

end KAM.III.History.Loud
