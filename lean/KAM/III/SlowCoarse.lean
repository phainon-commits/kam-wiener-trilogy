import KAM.III.SlowLogSeries
import KAM.III.SlowLogPrice
import KAM.III.SlowPolyApprox

/-! A single polynomial for the actual logarithmic curvature on the whole enlarged interval. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}

open KAM.III.Moment KAM.III.Flow


def CoarseReady (p : ℝ) : Prop := Under p (constant 1) slack ∧
  ∀ L : ℕ, 0 < L → (L:ℝ) ≤ cutoff p →
    polySize p ≤ Real.exp (width L*(polySize p/(12*Real.exp 1)))

theorem ready_late : ∀ᶠ p : ℝ in atTop, CoarseReady p :=
  (Under.late (constant_pos 1).le (by norm_num [slack])).and coarse_late

def Approximation (p : ℝ) (u : Strip.Seq) (B : Polynomial ℝ) : Prop :=
  (B.natDegree:ℝ) ≤ p^(0.120:ℝ) ∧
  ∀ x : ℝ, |x| ≤ 3 → |logCurvature u x-B.eval x| ≤ p^(-0.0255:ℝ)

theorem coarse_approximation {h : SparsePairs hw} (s : Stage h C t j K L) (b : Threshold (h.P (j+1)))
    (rdy : CoarseReady (h.P (j+1))) (hf : ‖f‖ ≤ t) :
    ∃ B : Polynomial ℝ, Approximation (h.P (j+1)) (slowLift ω K f) B := by
  let p := (h.P (j+1):ℝ)
  let N := ⌊cutoff p⌋₊
  let u := slowLift ω K f
  let v := slowLift ω N f
  let R := polySize p
  have hp : 0 < p := b.pos
  have hR : 1 ≤ R := Real.one_le_rpow b.one (by norm_num)
  have hc : 1 ≤ cutoff p := Real.one_le_rpow b.one (by norm_num)
  have hN : 0 < N := Nat.le_floor (by simpa using hc)
  have hN' : (N:ℝ) ≤ cutoff p := Nat.floor_le (zero_le_one.trans hc)
  have hl : N ≤ K := by
    rw [s.split]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (0.11999:ℝ) ≤ 0.49999))
  have hρ := Relative.width_pos s.Kpos
  have ho := hf.trans s.one
  have hm := s.force_small hf
  have A := on_prefix h s.reg j hm ho s.Kpos s.Ku
  have B := on_prefix h s.reg j hm ho hN ((Nat.cast_le.mpr hl).trans s.Ku)
  have D := B.cut hρ.le (Relative.width_anti hN hl)
  obtain ⟨h₁,h₂⟩ := tail_pair h s.reg j hm ho s.Ku (L:=N) rfl hl
  have he := A.log_diff D h₁ h₂
  have hu := (unstrip A.series_bound).1
  have hv := unstrip B.series_bound
  refine ⟨coarse R (seriesB v), (Nat.cast_le.mpr (coarse_degree R _)).trans
    (Nat.floor_le (zero_le_one.trans hR)),?_⟩
  intro x hx
  have hz : |(x:ℂ).im| ≤ width K := by simpa using hρ.le
  have hh := he.value_le hρ.le x
  unfold value at hh
  rw [hu.eval_sub (unstrip D.series_bound).1 hz,Complex.sub_re] at hh
  have hx' := (coarse_error hR B.radius (rdy.2 _ hN hN') hv.1 hx).trans
    (mul_le_mul_of_nonneg_left hv.2 (div_nonneg (by norm_num) (zero_le_one.trans hR)))
  rw [← A.eval_log]
  exact (abs_sub_le _ (eval (seriesB v) x).re _).trans
    ((add_le_add hh hx').trans (log_charge b rdy.1))

end KAM.III.Slow
