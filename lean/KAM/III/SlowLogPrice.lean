import KAM.III.SlowTailPrice
import KAM.III.FlowEndpointUnits

/-! Explicit absorption of the analytic tail and Taylor errors in the degree budget. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}


open KAM.III.Flow
def tailCharge (d : ℕ) (p : ℝ) := constant d * p^(-0.0256+0.11999*((d:ℝ)-2):ℝ)

theorem log_charge (b : Threshold p) (hc : Under p (constant 1) slack) :
    tailCharge 2 p * 2 + firstRate p * (4 * tailCharge 1 p) +
      2/p^(0.120:ℝ) * (firstRate p * 2) ≤ p^(-0.0255:ℝ) := by
  have a := b.first.mul (Under.power b.one (-0.0256+0.11999*(((2:ℕ):ℝ)-2)))
  have c := hc.mul (Under.power b.one (-0.0256+0.11999*(((1:ℕ):ℝ)-2)))
  have h₁ := (a.mul b.two).plus (b.curvature.mul (b.four.mul c)) b.two
  have h₂ := (b.two.div 0.120).mul (b.curvature.mul b.two)
  exact ((h₁.plus h₂ b.two).relax (by norm_num [slack,max_def])).le

theorem tail_pair (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hK : (K:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    (hL : L = ⌊cutoff (h.P (j+1))⌋₊) (hl : L ≤ K) :
    let u := slowLift ω K f
    let v := slowLift ω L f
    let p := (h.P (j+1):ℝ)
    Moment.Bound (weight (width K)) (D u-D v) (tailCharge 1 p) ∧
    Moment.Bound (weight (width K)) (D (D u)-D (D v)) (tailCharge 2 p) := by
  intro u v p
  have ha (d : ℕ) (hd : d ≤ 2) := tail_moment h reg j hf ho hK hL hl hd
  have h₁ := Moment.strip (ha 1 (by decide)).1 (ha 1 (by decide)).2
  have h₂ := Moment.strip (ha 2 (by decide)).1 (ha 2 (by decide)).2
  have he : band ω r 0 f L K = u-v := rfl
  rw [he,map_sub] at h₁ h₂
  exact ⟨h₁,h₂⟩

end KAM.III.Slow
