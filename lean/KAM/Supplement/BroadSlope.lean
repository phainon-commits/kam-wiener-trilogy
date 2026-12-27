import KAM.Supplement.WideReady
import KAM.III.SharpType
import KAM.III.SharpSlope

/-! Rough jets with a finite initial loss. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

/-- A fixed rotation-dependent multiple of the true input norm.
It is used only in vanishing remainder terms. -/
def exposure (h : ReadyPairs hw) (f : X) : ℝ := h.H^2*‖f‖

theorem exposure_nn (h : ReadyPairs hw) (f : X) : 0 ≤ exposure h f := by
  unfold exposure
  positivity

theorem norm_exposure (h : ReadyPairs hw) (f : X) : ‖f‖ ≤ exposure h f :=
  le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.H_ge)

theorem prefix_globalR (h : ReadyPairs hw) (i : ℕ) (hi : 0 < i) :
    (chord ω i)⁻¹^2 ≤ h.H^2*(i:ℝ)^(4:ℝ) := by
  have hz : (i:ℤ) ≠ 0 := by exact_mod_cast hi.ne'
  have ht := h.data.divisor (i:ℤ) hz
  change h.H⁻¹ ≤ chord ω i * |((i:ℤ):ℝ)|^(2:ℝ) at ht
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Real.rpow_two,
    inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le h.H_ge)] at ht
  have hc := chord_pos hw hz
  have hs : (chord ω i)⁻¹ ≤ h.H*(i:ℝ)^2 := by
    rw [inv_le_iff_one_le_mul₀ hc]
    exact ht.trans_eq (by ring)
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hs 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← Real.rpow_natCast]
  norm_num

theorem four_prefixR (h : ReadyPairs hw) {S : ℝ} (hs : 0 < S) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω S m r ∧
      m^2 = spacingConstant * (h.H^2 * S^(4:ℝ)) := by
  have hh := zero_lt_one.trans_le h.H_ge
  apply Slow.prefix_of_point hw hs (by positivity) (by norm_num [r])
  intro i hi
  rw [mul_assoc]
  exact (prefix_globalR h i hi).trans (mul_le_mul_of_nonneg_left
    (profile_power hs (by norm_num) (by norm_num [r]) le_rfl) (sq_nonneg _))

theorem wide_roughR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f)
    {d : ℕ} (hd : d ≤ 4) {e : ℝ} (hE : 0 ≤ e) (hd' : (d:ℝ)-1.01 ≤ e) :
    Mem (wide L) (Slow.jet d (axis ω r 0 f)) ∧
      size (wide L) (Slow.jet d (axis ω r 0 f)) ≤ Bands.D d*(L:ℝ)^e*exposure h f := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ L) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
        m^2*(i:ℝ)^((d:ℝ)-r) ≤ 4*spacingConstant*h.H^2*(L:ℝ)^e := by
    have hc := spacingConstant_pos
    have hs := Nat.cast_pos (α:=ℝ) |>.mpr hi
    obtain ⟨m,hm,hu,hdm⟩ := four_prefixR h hs
    refine ⟨m,hm,hu,?_⟩
    rw [hdm,← mul_assoc, mul_assoc (spacingConstant*h.H^2),← Real.rpow_add hs,
      show 4+((d:ℝ)-r)=d-1.01 by unfold r; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hi) hd').trans
        (Real.rpow_le_rpow hs.le (Nat.cast_le.mpr hi') hE)) (by positivity) (by positivity)
  have hh := wide_prefix h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [he] at hh
  exact ⟨hh.1,hh.2.trans_eq (by unfold exposure Bands.D; ring)⟩

theorem wide_slopeR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (_ht : exposure h f ≤ 1) (he : proj L f = f)
    (_hp : 0 < P) (_hP : P ≤ N+1) (_hN : N < L) :
    Mem (wide L) (D (axis ω r 0 f)) ∧
      size (wide L) (D (axis ω r 0 f)) ≤ Bands.D 1 * debt P (exposure h f) := by
  have hb := wide_roughR h reg hf he (by decide : 1 ≤ 4) (le_refl 0) (by norm_num)
  rw [Real.rpow_zero,mul_one] at hb
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg P) _)) (Bands.D_pos 1).le)⟩

end KAM.III.Sharp
