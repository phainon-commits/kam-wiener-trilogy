import KAM.III.ProfileCertificateGridSquare
import KAM.III.ProfileCertificateLower

/-! Padding, convolution and the dual lower bound from a finite square residual. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

theorem grid_square_lower {D : ℕ} (hD : 0 < D) {a b shift : ℤ}
    (root input residual : List ℤ) (u : Seq) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ j, ‖u j‖ ≤ w j)
    (hinput : ∀ j, u j = (c:ℂ)*gridSeq b input D (j-shift))
    (hsquare : conv (gridSeq a root D) (gridSeq a root D) =
      gridSeq b input D+gridSeq (a+a) residual (D^2)) :
    c*(((root.map fun x => |x|^2).sum:ℤ):ℝ)/(D:ℝ)^2 -
      c*(((residual.map fun x => |x|).sum:ℤ):ℝ)/(D:ℝ)^2 ≤ K := by
  let F := gridSeq a root D
  let I := gridSeq b input D
  let E := gridSeq (a+a) residual (D^2)
  let S := Finset.Icc a (a+(root.length:ℤ)-1)
  have hF : Mem 0 F := gridSeq_mem _ _ _
  have hI : Mem 0 I := gridSeq_mem _ _ _
  have hE : Mem 0 E := gridSeq_mem _ _ _
  have heval (x : ℝ) : eval u x = (c:ℂ)*wave shift x*eval I x := by
    let e : ℤ ≃ ℤ := Equiv.addRight shift
    unfold eval
    rw [← e.tsum_eq (fun j => u j*wave j x),← tsum_mul_left]
    apply tsum_congr
    intro j
    change u (j+shift)*wave (j+shift) x = (c:ℂ)*wave shift x*(I j*wave j x)
    rw [hinput,add_sub_cancel_right,wave_add]
    unfold I
    ring
  have he (x : ℝ) :
      ‖(c:ℂ)*wave shift x*poly S F x*poly S F x-eval u x‖ ≤ c*size 0 E := by
    rw [heval,← gridSeq_eval_poly]
    have hh := hF.eval_conv hF (z:=x) (by simp)
    change eval (conv (gridSeq a root D) (gridSeq a root D)) x = eval F x*eval F x at hh
    rw [hsquare,hI.eval_add hE (z:=x) (by simp)] at hh
    have hform : (c:ℂ)*wave shift x*eval F x*eval F x-
        (c:ℂ)*wave shift x*eval I x = (c:ℂ)*wave shift x*eval E x := by
      linear_combination -((c:ℂ)*wave shift x)*hh
    rw [hform,norm_mul,norm_mul,wave_real,Complex.norm_real,Real.norm_of_nonneg hc,mul_one]
    exact mul_le_mul_of_nonneg_left (hE.eval_bound (z:=x) (by simp)) hc
  have h := dual_lower_square_residual (S:=S) F u hu (fun x => wave shift x)
    (fun x => wave_real x shift) hc he
  have h1 : (∑ j ∈ S, ‖F j‖^2) =
      (((root.map fun x => |x|^2).sum:ℤ):ℝ)/(D:ℝ)^2 :=
    gridSeq_norm_power_sum a root hD 2
  have h2 : size 0 E = (((residual.map fun x => |x|).sum:ℤ):ℝ)/(D:ℝ)^2 := by
    unfold E
    rw [gridSeq_size_eq _ _ (Nat.pow_pos hD)]
    push_cast
    rfl
  rw [h1,h2] at h
  simpa only [mul_div_assoc] using h

end KAM.III.Profile.Certificate
