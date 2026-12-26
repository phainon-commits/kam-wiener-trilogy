import KAM.III.SharpTrueCarrier

/-! The actual one-input cost prior to applying the small divisors. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

def resCharge := 63+3*(8*Bands.D 1)+3*ceiling*Strip.rate (r+3) damping

theorem resCharge_pos : 0 < resCharge := by
  have := Bands.D_pos 1
  have := ceiling_pos
  have := damping_pos
  have hr : 0 < r := by norm_num [r]
  unfold resCharge Strip.rate
  positivity

theorem res_nonzero (H : ℕ) (n : ℤ) (hn : n ∈ resonantBand H) : n ≠ 0 :=
  (Finset.mem_erase.mp hn).1

theorem Stages.res_mass (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t)
    (hl : 0 < L) (hl' : L ≤ stop (h.P j))
    (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) :
    (∑ n ∈ resonantBand (depth (h.P j)), (|(n:ℝ)*(h.P j:ℝ)|/L)^r *
      ‖carrier (L:ℤ) (axis ω r 0 f) (n*(h.P j:ℤ))‖) ≤
      1+resCharge*decay (h.P j) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hv := (finite_prefix reg hw h.data.out hl hf he).1
  have hρ : 0 < (1/32:ℝ)/L := by positivity
  have hr : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
  have hc := actual_coeff hv.mem hr hρ.le L
  have hm : |((L:ℤ):ℝ)| ≤ (h.P j:ℝ)^(1.001:ℝ) := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr hl').trans (stop_bound hp)
  have hg := all_input_resonant_bound (resonantBand (depth (h.P j)))
    (Shell.realLift (axis ω r 0 f)) (fun x => 1+(eval (D (axis ω r 0 f)) x).re)
    (lift_deriv hρ hv.mem) (continuous_const.add (Complex.continuous_re.comp (hv.deriv.continuous_eval hρ.le)))
    (by simpa only [zero_add] using lift_per (axis ω r 0 f) 0)
    hp a.power (by exact_mod_cast hl.ne' : (L:ℤ) ≠ 0) hm
    (fun n hn => (resonance_size _ hn).trans (depth_bounds hp).2)
    (res_nonzero _) (resonant_card hp)
    (mul_nonneg (by norm_num) (Bands.D_pos 1).le : 0 ≤ 8*Bands.D 1)
    ceiling_pos.le damping_pos (lift_slope h reg hf he hft ht)
    (fun n _ => by rw [hc]; exact damped_carrier (actual_wave h reg hf he hl _))
  simp only [hc,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)] at hg
  exact hg

end KAM.III.Sharp
