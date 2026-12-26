import KAM.III.LatticePartials
import KAM.III.LatticeTransmit

/-! Wiener charges for the two independent derivatives before restriction. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

open scoped ComplexConjugate
open Filter

theorem fast_le (hu : 0 < U) (k : ℤ) : |(fast U k:ℝ)| ≤ Moment.step U k := by
  have h₀ : (0:ℝ) < U := Nat.cast_pos.mpr hu
  have he : (U:ℝ)*(fast U k:ℝ) = (k:ℝ) - slow U k := by
    rw [slow]
    push_cast
    ring
  rw [Moment.step,← mul_le_mul_iff_right₀ h₀,← abs_of_pos h₀,← abs_mul,abs_of_pos h₀,he,
    mul_add,mul_one,mul_div_cancel₀ _ h₀.ne']
  exact (abs_sub _ _).trans (by
    change _ + len U k ≤ _
    linarith [len_half hu k])

theorem x_cost (hu : 0 < U) (hq : 0 < q) (hf : Bound (hybrid d U q ρ) f a) :
    Control d U ρ (angularD (slow U) f) (2*Real.pi*q*a) := by
  have h₀ : (0:ℝ) < U := Nat.cast_pos.mpr hu
  refine hf.compare (scaled_pos h₀) (by positivity) ?_
  intro k
  rw [angularD,norm_mul,norm_mode,hybrid]
  have he : |(slow U k:ℝ)| ≤ q * residue U q k := by
    rw [residue_mul hq]
    exact le_add_of_nonneg_left hq.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*Real.pi)) (norm_nonneg _))
    (scaled_pos h₀ _).le).trans_eq ?_
  ring

theorem z_cost (hu : 0 < U) (hq : 0 < q) (hf : Bound (hybrid (d+1) U q ρ) f a) :
    Control d U ρ (angularD (fast U) f) (2*Real.pi*a) := by
  have h₀ : (0:ℝ) < U := Nat.cast_pos.mpr hu
  refine (forget_residue hu hq hf).compare (scaled_pos h₀) (by positivity) ?_
  intro k
  rw [angularD,norm_mul,norm_mode]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fast_le hu k) (by positivity : (0:ℝ) ≤ 2*Real.pi)) (norm_nonneg _))
    (scaled_pos h₀ _).le).trans_eq ?_
  rw [scaled,scaled,pow_succ]
  ring

end KAM.III.Lattice
