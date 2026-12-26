import KAM.III.SharpType

/-! The true observed norm controls the slope, including at arbitrarily high carriers. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def debt (P : ℕ) (m : ℝ) := m + (P:ℝ)^(-0.01:ℝ)

theorem debt_pos (hP : 0 < P) {m : ℝ} (hm : 0 ≤ m) : 0 < debt P m := by
  unfold debt
  positivity

theorem wide_slope (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L) :
    Mem (wide L) (D (axis ω r 0 f)) ∧
      size (wide L) (D (axis ω r 0 f)) ≤ Bands.D 1 * debt P ‖proj N f‖ := by
  have ha (i : ℕ) (hi : N < i) (_ : i ≤ L) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
        m^2*(i:ℝ)^(((1:ℕ):ℝ)-r) ≤ 4*spacingConstant*(P:ℝ)^(-0.01:ℝ) := by
    have hc := spacingConstant_pos
    have hs : (0:ℝ) < i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
    obtain ⟨m,hm,hu,hdm⟩ := four_prefix h hs
    refine ⟨m,hm,hu,?_⟩
    rw [four_factor hs hdm 1,show ((1:ℕ):ℝ)-1.01 = -0.01 by norm_num]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hP.trans hi)) (by norm_num)) (by positivity) (by positivity)
  have hg (i : ℕ) (hi : 0 < i) (_ : i ≤ N) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
        m^2*(i:ℝ)^(((1:ℕ):ℝ)-r) ≤ 4*spacingConstant := by
    have hc := spacingConstant_pos
    have hs : (0:ℝ) < i := by positivity
    obtain ⟨m,hm,hu,hdm⟩ := four_prefix h hs
    refine ⟨m,hm,hu,?_⟩
    rw [four_factor hs hdm 1]
    have hu' := Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hi)
      (show ((1:ℕ):ℝ)-1.01 ≤ 0 by norm_num)
    exact (mul_le_mul_of_nonneg_left hu' hc.le).trans (by linarith)
  have hl := wide_prefix h.data reg hN.le hf (by decide : 1 ≤ 4) (by norm_num [r] : 0 ≤ r) hg
  have hh := wide_band h.data reg hN.le le_rfl hf (by decide : 1 ≤ 4) (by norm_num [r] : 0 ≤ r) ha
  unfold Slow.band at hh
  rw [he,← mul_assoc (512^1*Slow.cost r)] at hh
  have hd := hh.1.add hl.1
  rw [← map_add,sub_add_cancel] at hd
  refine ⟨hd.1,(hd.2.trans (add_le_add hh.2 hl.2)).trans ?_⟩
  change Bands.D 1*(P:ℝ)^(-0.01:ℝ)*(‖f‖-‖proj N f‖) + Bands.D 1 * ‖proj N f‖ ≤ _
  have hcost := Bands.D_pos 1
  unfold debt
  have hr := mul_le_mul_of_nonneg_left (sub_le_self ‖f‖ (norm_nonneg (proj N f)) |>.trans ht)
    (show 0 ≤ Bands.D 1*(P:ℝ)^(-0.01:ℝ) by positivity)
  linarith only [hr]

end KAM.III.Sharp
