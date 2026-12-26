import KAM.III.SharpPathApprox
import KAM.III.FlowJetEndpoints
import KAM.III.ProfileTransitionAllInput

/-! Fourier coefficients of the actual lifted carrier with explicit real and strip bounds. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem lift_per (u : Strip.Seq) (x : ℝ) :
    Shell.realLift u (x+1) = Shell.realLift u x+1 := by
  simp only [Shell.realLift,Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
  ring

theorem lift_deriv (hρ : 0 < ρ) (hu : Mem ρ u) (x : ℝ) :
    HasDerivAt (Shell.realLift u) (1+(eval (D u) x).re) x :=
  Flow.lift_jet_diff hρ hu 0 x

theorem actual_coeff (hu : Mem ρ u) (hr : RealSeq u) (hρ : 0 ≤ ρ) (L : ℕ) (i : ℤ) :
    unitCoeff (fun x => wave (L:ℤ) (Shell.realLift u x)) i = carrier (L:ℤ) u i := by
  have hh := (mem_carrier hu hρ (L:ℤ)).fourier hρ i
  simp_rw [wave_conjugate] at hh
  have he (x : ℝ) : eval (carrier (L:ℤ) u) x = wave (L:ℤ) (Shell.realLift u x) := by
    rw [eval_carrier hu _ (by simpa using hρ),Shell.axis_embedding hr]
  simp_rw [he] at hh
  exact hh

def damping := 2*Real.pi*(1/128)

theorem damping_pos : 0 < damping := by unfold damping; positivity

theorem damped_carrier {n : ℤ} (hm : Strip.mass (wide L) F (n*P) ≤ ceiling) :
    ‖F (n*P)‖ ≤ ceiling * Real.exp (-damping*(|(n:ℝ)*(P:ℝ)|/|((L:ℤ):ℝ)|)) := by
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),neg_mul,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),mul_comm]
  rw [Strip.mass,weight,Int.cast_mul,Int.cast_natCast] at hm
  have he : damping*(|(n:ℝ)*(P:ℝ)|/L) = 2*Real.pi*wide L*|(n:ℝ)*(P:ℝ)| := by
    unfold damping wide
    ring
  rwa [he]

theorem resonant_card (hp : 0 < P) :
    ((resonantBand (depth P)).card:ℝ) ≤ 3*(P:ℝ)^(0.001:ℝ) := by
  have ht : (resonantBand (depth P)).card ≤ 3*depth P := by
    have hh := Finset.card_le_card
      (Finset.erase_subset (0:ℤ) (Finset.Icc (-(depth P:ℤ)) (depth P:ℤ)))
    rw [Int.card_Icc] at hh
    unfold resonantBand
    have := depth_pos hp
    omega
  exact (show ((resonantBand (depth P)).card:ℝ) ≤ 3*depth P by exact_mod_cast ht).trans
    (mul_le_mul_of_nonneg_left (depth_bounds hp).2 (by norm_num))

theorem lift_slope (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t)
    (ht : t ≤ 8*(P:ℝ)^(-0.1499:ℝ)) (x : ℝ) :
    |1+(eval (D (axis ω r 0 f)) x).re-1| ≤
      (8*Bands.D 1)*(P:ℝ)^(-0.1499:ℝ) := by
  have hh := (wide_rough h reg hf he (by decide : 1 ≤ 4) (le_refl (0:ℝ)) (by norm_num)).1
  have hm : Mem (wide L) (D (axis ω r 0 f)) := hh
  rw [add_sub_cancel_left]
  have hc := hm.eval_bound (z:=(x:ℂ)) (by simp [wide]; positivity)
  exact (Complex.abs_re_le_norm _).trans (hc.trans ((slope_simple h reg hf he hft).trans
    ((mul_le_mul_of_nonneg_left ht (Bands.D_pos 1).le).trans_eq (by ring))))

end KAM.III.Sharp
