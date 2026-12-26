import KAM.III.SharpWide
import KAM.III.BandJets

/-! The type-two majorant pays a negative power for slopes above the cutoff. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem four_prefix (h : SparsePairs hw) {S : ℝ} (hs : 0 < S) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω S m r ∧ m^2 = spacingConstant * S^(4:ℝ) := by
  apply Slow.prefix_of_point hw hs (by positivity) (by norm_num [r])
  intro i hi
  exact (Slow.global_point h i hi).trans
    (profile_power hs (by norm_num) (by norm_num [r]) le_rfl)

theorem four_factor {m S : ℝ} (hs : 0 < S) (hm : m^2 = spacingConstant*S^(4:ℝ))
    (d : ℕ) :
    m^2*S^((d:ℝ)-r) = spacingConstant*S^((d:ℝ)-1.01) := by
  rw [hm,mul_assoc,← Real.rpow_add hs,show 4+((d:ℝ)-r)=d-1.01 by unfold r; ring]

theorem wide_rough (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f)
    {d : ℕ} (hd : d ≤ 4) {e : ℝ} (hE : 0 ≤ e) (hd' : (d:ℝ)-1.01 ≤ e) :
    Mem (wide L) (Slow.jet d (axis ω r 0 f)) ∧
      size (wide L) (Slow.jet d (axis ω r 0 f)) ≤ Bands.D d*(L:ℝ)^e*‖f‖ := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ L) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
        m^2*(i:ℝ)^((d:ℝ)-r) ≤ 4*spacingConstant*(L:ℝ)^e := by
    have hc := spacingConstant_pos
    have hs := Nat.cast_pos (α:=ℝ) |>.mpr hi
    obtain ⟨m,hm,hu,hdm⟩ := four_prefix h hs
    refine ⟨m,hm,hu,?_⟩
    rw [four_factor hs hdm d]
    exact mul_le_mul (by linarith)
      ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hi) hd').trans
        (Real.rpow_le_rpow hs.le (Nat.cast_le.mpr hi') hE)) (by positivity) (by positivity)
  have hh := wide_prefix h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [he,← mul_assoc (512^d * Slow.cost r)] at hh
  exact hh

end KAM.III.Sharp
