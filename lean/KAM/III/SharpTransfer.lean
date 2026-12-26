import KAM.III.SharpWindow
import KAM.III.SharpPacket

/-! Refined transfer for the actual unit pair below one eighth of Q. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem sharp_transfer (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hs : price (h.P j) ‖proj N f‖ ≤ 1/40) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    let S := projectedMass (h.P j) L (carrier (L:ℤ) u)
    let a := price (h.P j) ‖proj N f‖
    ‖column ω r 0 f (cosine L z hz)‖ ≤
      charge r 0 L (diagonal ω (h.P j) L (source L u) true) +
      transPrice*(a+a*S+(L:ℝ)/h.Q j*rowBudget (h.P j) L)*gain r (h.P j) (h.Q j) L := by
  have hl : 0 < L := Nat.zero_lt_of_lt hN
  have hL : L ≤ h.Q j := by omega
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  obtain ⟨w,hp',hq,hr⟩ := chosen_range h j (hP.trans hN) hQ
  have hd := wide_small_total h reg hf ht he hP hN hL
    (Real.rpow_le_self_of_one_le hp (show (0.9:ℝ) ≤ 1 by norm_num))
  have hm := (exact_packet h reg hf ht he hl hL).1
  have hu := sharp_source h reg hf ht he hP hN hL hs
  have hr' : w.InRange (r-0) L := by simpa using hr
  have hv := at_window w h.data reg hr' hf he
    (M := rowBudget (h.P j) L) (T := price (h.P j) ‖proj N f‖)
    (by rw [hp']; exact hm) (by rw [hp']; exact hd) hs
    (by rw [hp']; exact hu) z hz
  rw [hp',hq] at hv
  exact hv

end KAM.III.Sharp
