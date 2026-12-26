import KAM.II.ColumnCarrier
import KAM.I.WaveSuperposition
import KAM.I.JetInverse

/-! Integration by parts for the transported mode and the sharp
real-axis bound at any index. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ : ℝ} {u : Strip.Seq}

theorem transport_identity (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (p i : ℤ) :
    |(i:ℝ)-p| * ‖carrier p u i‖ = |(p:ℝ)| * ‖conv (D u) (carrier p u) i‖ := by
  have he := carrier_identity hr hu hd p i
  rw [Newton.slope,conv_comm, (mem_carrier hu hr.le p).conv_add (unit_mem ρ) hd hr.le,
    conv_comm _ unit,conv_comm _ (D u),unit,unit_conv,Pi.add_apply,mul_add] at he
  have h : ((i:ℂ)-p) * carrier p u i = (p:ℂ) * conv (D u) (carrier p u) i := by
    rw [sub_mul,← he,add_sub_cancel_left]
  have hn := congrArg norm h
  rw [norm_mul,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs] at hn
  exact hn

theorem transport_bound (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hreal : RealSeq u) (L : ℕ) (i : ℤ) :
    |(i:ℝ)-L| * ‖carrier (L:ℤ) u i‖ ≤ L * size ρ (D u) := by
  let p := (L:ℤ)
  let g := conv (D u) (carrier p u)
  have hc := mem_carrier hu hr.le p
  have hg : Mem |(0:ℝ)| g := by rw [abs_zero]; exact ((hd.product hc hr.le).1.restrict hr.le).1
  have hb (x : ℝ) : ‖eval g (x + (0:ℝ) * Complex.I)‖ ≤ size ρ (D u) := by
    simp only [Complex.ofReal_zero,zero_mul,add_zero,g]
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hr.le
    rw [hd.eval_conv hc hx,norm_mul,(carrier_axis hu hreal hr.le L).2 x,mul_one]
    exact hd.eval_bound hx
  have hs := line_energy hg hb {i}
  simp only [Finset.sum_singleton,line,Complex.ofReal_zero,zero_mul,wave_zero,mul_one] at hs
  have hm : ‖g i‖ ≤ size ρ (D u) := le_of_sq_le_sq hs (size_nonneg _ _)
  have ht := transport_identity hr hu hd (L:ℤ) i
  rw [Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ L by positivity)] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_left hm (by positivity))

theorem carrier_reflect (hr : 0 ≤ ρ) (hu : Mem ρ u) (hreal : RealSeq u) (p : ℤ) :
    carrier (-p) u = reflect (carrier p u) := by
  apply (mem_carrier hu hr (-p)).eval_ext (mem_carrier hu hr p).reflect.1 hr hr
  intro x
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hr
  rw [eval_reflect,eval_carrier hu _ hx,eval_carrier hu _ hx]
  exact wave_flip _ (by rw [Newton.lift,← hreal.eval_real x,← Complex.ofReal_add,
    Complex.conj_ofReal])

end KAM.II
