import KAM.III.SharpResMass
import KAM.III.SharpAligned

/-! An inverse square on both halves of the retained lattice. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

theorem Stages.res_inverse (a : Stages h j) {n : ℤ}
    (hn : n ∈ resonantBand (depth (h.P j))) :
    ((chord ω (n*(h.P j:ℤ)))⁻¹)^2 ≤
      (1+21*decay (h.P j))*(h.Q j:ℝ)^2/(4*Real.pi^2*(n:ℝ)^2) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hp' : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr hp
  have hn₀ := res_nonzero _ _ hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn₀
  let i := n*(h.P j:ℤ)
  have hi : 0 < (i.natAbs:ℤ) := Nat.cast_pos.mpr
    (Int.natAbs_pos.mpr (show i ≠ 0 from mul_ne_zero hn₀ (by exact_mod_cast hp.ne')))
  have hd : (h.P j:ℤ) ∣ (i.natAbs:ℤ) := by
    unfold i
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    exact dvd_mul_left _ _
  have hi' : ((i.natAbs:ℤ):ℝ) = |(n:ℝ)| * (h.P j:ℝ) := by
    unfold i
    rw [Int.cast_natCast,abs_nat,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp']
  have hm : ((i.natAbs:ℤ):ℝ) ≤ (h.Q j:ℝ)/2 := by
    rw [hi']
    apply le_trans _ a.half
    rw [stop,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (resonance_size _ hn) hp'.le
  have hv := aligned_inverse h j a.big a.small hi hd hm
  rw [chord_abs,hi',div_pow,mul_pow,mul_pow,sq_abs] at hv
  have hc : (h.P j:ℝ)^(-0.01:ℝ) ≤ decay (h.P j) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num)
  have hg := hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hc (by norm_num))) (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Real.pi^2)
  refine hg.trans_eq ?_
  field_simp
  <;> ring

theorem price_row {n : ℤ} (hn : n ≠ 0) (hp : 0 < P) (hl : 0 < L)
    {X₀ s₀ : ℝ} (hX : X₀ ≤ (1+s₀)*(Q:ℝ)^2/(4*Real.pi^2*(n:ℝ)^2)) :
    Wiener.weight Profile.s n * (X₀*‖F (n*P)‖) ≤
      (unitScale P Q/(4*Real.pi^2)*(1+s₀)/(L:ℝ)^(-r)) *
        ((|(n:ℝ)*(P:ℝ)|/L)^r*‖F (n*P)‖) := by
  have hn₁ : 1 ≤ |(n:ℝ)| := by
    have hh := abs_pos.mpr hn
    have hh' : 1 ≤ |n| := by omega
    exact_mod_cast hh'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hw : Wiener.weight Profile.s n = |(n:ℝ)|^r*(n:ℝ)^2 := by
    unfold Wiener.weight Profile.s
    rw [max_eq_right hn₁,Real.rpow_add (abs_pos.mpr hn'),Real.rpow_two,sq_abs]
  rw [hw]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) (by positivity)).trans_eq
  rw [unitScale,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P),
    Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (abs_nonneg _) (by positivity),
    Real.rpow_neg (Nat.cast_nonneg P),Real.rpow_neg (Nat.cast_nonneg L)]
  field_simp
  <;> ring

end KAM.III.Sharp
