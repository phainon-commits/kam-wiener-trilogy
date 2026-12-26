import KAM.II.LagPullback
import KAM.I.NewtonUpdate

noncomputable section
namespace KAM.II
open I I.Strip I.Newton MeasureTheory

theorem eval_sub_shift_mem {ρ : ℝ} {w : Strip.Seq} (hw : Mem ρ w)
    {R : ℝ} (hρ : 0 ≤ ρ) (h : size ρ w<R) (x : ℝ) :
    |((x : ℂ)-eval w x).im| < R := by
  rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
  exact (Complex.abs_im_le_norm _).trans_lt ((hw.eval_bound (by simpa using hρ)).trans_lt h)

theorem inverse_left_axis {ρ R : ℝ} {w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hw : Mem R w) (hd : Mem R (D w))
    (hsmall : size R w<ρ) (hslope : size R (D w)<1) (hv : Mem ρ v)
    (hvsmall : size ρ v < R-ρ) (hfix : compose w v=v) (x : ℝ) :
    Newton.lift v ((x : ℂ)-eval w x) = x := by
  let y := (x : ℂ)-eval w x
  let a := Newton.lift v y
  have hy : |y.im| < ρ := eval_sub_shift_mem hw (hρ.le.trans hR) hsmall x
  have hsize : ρ+size ρ v ≤ R := by linarith
  have hA : |a.im| ≤ ρ+size ρ v := by
    dsimp only [a,Newton.lift]
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hy.le
      ((Complex.abs_im_le_norm _).trans (hv.eval_bound hy.le)))
  have hEq : a-eval w a=y := by
    have hh := eval_compose hv (hw.restrict hsize).1 hy.le
    rw [hfix] at hh
    change y + eval v y - eval w (y+eval v y)=y
    rw [← hh,add_sub_cancel_right]
  have hDiff : a-(x : ℂ)=eval w a-eval w x := by
    dsimp only [y] at hEq
    calc
      _ = (a-eval w a)-((x : ℂ)-eval w x)+(eval w a-eval w x) := by ring
      _ = _ := by rw [hEq,sub_self,zero_add]
  let q := ρ+size ρ v
  have hq : 0 ≤ q := add_nonneg hρ.le (size_nonneg _ _)
  have hq' : q < R := by dsimp [q]; linarith
  have hinc := Newton.increment (w := eval w) (b := eval (D w)) (B := size R (D w))
    (tube_convex q) (fun z hz => hw.hasDeriv ((show |z.im| ≤ q from hz).trans_lt hq'))
    (fun z hz => hd.eval_bound ((show |z.im| ≤ q from hz).trans hq'.le))
    (show (x : ℂ) ∈ tube q by simpa [tube] using hq)
    (show a ∈ tube q from hA)
  rw [← hDiff] at hinc
  have hz : ‖a-(x : ℂ)‖=0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! h
    exact (not_le_of_gt (mul_lt_of_lt_one_left h hslope)) hinc
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem conv_spike_zero (f : Strip.Seq) (j : ℤ) : conv f (spike (-j) 1) 0=f j := by
  classical
  unfold conv
  rw [tsum_eq_single j]
  · simp [spike]
  · intro i hi
    simp [spike,hi]

theorem candidate_fourier_pullback {ρ R : ℝ} {u w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hu : Mem R u) (hw : Mem R w) (hd : Mem R (D w))
    (hsmall : size R w<ρ) (hslope : size R (D w)<1)
    (hv : Mem ρ v) (hvsmall : size ρ v<R-ρ) (hfix : compose w v=v) (j : ℤ) :
    (candidate u v) j =
      ∫ x in (0:ℝ)..1, (eval u x+eval w x)*wave (-j) ((x : ℂ)-eval w x)*(1-eval (D w) x) := by
  let g := candidate u v
  let W := spike (-j) 1
  have hRρ : 0 ≤ R-ρ := sub_nonneg.mpr hR
  have hh : ρ+(R-ρ)=R := by ring
  have hu' : Mem (ρ+(R-ρ)) u := by rwa [hh]
  have hg : Mem ρ g := (hv.add (compose_on_ball hρ.le hu' hv hvsmall.le).1).1
  have hW : Mem ρ W := mem_spike _ _ _
  have hp := strip_pullback_displacement ((hg.product hW hρ.le).1) hw hd (hρ.trans_le hR) hsmall
  rw [conv_spike_zero] at hp
  change g j = _
  rw [← hp]
  apply intervalIntegral.integral_congr
  intro x _
  let y := (x : ℂ)-eval w x
  have hy : |y.im|<ρ := eval_sub_shift_mem hw (hρ.le.trans hR) hsmall x
  have hv' : Newton.lift v y=x := inverse_left_axis hρ hR hw hd hsmall hslope hv hvsmall hfix x
  have he : eval g y = eval u x+eval w x := by
    have hg' := candidate_eval hρ.le hu' hv hvsmall.le hy.le
    rw [hv'] at hg'
    dsimp only [g,Newton.lift,y] at hg' ⊢
    linear_combination hg'
  change eval (conv g W) y*(1-eval (D w) x) = (eval u x+eval w x)*wave (-j) y*(1-eval (D w) x)
  rw [hg.eval_conv hW hy.le,he]
  simp only [W,eval_spike,one_mul]

end KAM.II
