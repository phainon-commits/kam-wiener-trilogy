import KAM.I.JetDisk
import KAM.I.JetMatching
import KAM.I.FitShift

/-! Identification on any normalized finite forcing disk. No global
polynomial assumption on the response or its derivative is used. -/
open Metric
namespace KAM.I.Jet
open Fit (diskCoeff disk_zero)
open Wiener (L1)
open Strip

theorem disk_formal {ω s B : ℝ} {T : Finset ℤ} {f : Seq} {F : ℂ → L1}
    (hω : Irrational ω) (hs : 0 ≤ s) (hf : Supported T f)
    (hd : DiffContOnCl ℂ F (ball 0 1)) (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ B)
    (hz : F 0 = 0) (hc : ∀ t : ℝ, 0 < t → t ≤ 1 → read s (F t) 0 = 0)
    (he : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k, k ≠ 0 →
      delta ω (read s (F t)) k = (t:ℂ) * Strip.compose f (read s (F t)) k)
    (n j : ℕ) (hj : j ≤ n) :
    read s (diskCoeff F j) = formal ω T f n j := by
  have ha : read s (diskCoeff F 0) = 0 := by
    rw [disk_zero hd,hz]
    funext i
    simp [read,Wiener.coeff]
  have h := (analytic_expansion hs hd hb (n+1)).to_recurrence ha hf he
  exact recurrence_unique hω h (formal_recurrence (divisor_ne_zero hω) T f n)
    (fun k => (analytic_expansion hs hd hb (k+1)).centered hc k le_rfl)
    (iterate_zero ω T f n n) j hj hj

end KAM.I.Jet
