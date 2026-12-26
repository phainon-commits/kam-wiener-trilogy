import KAM.III.HighPrefix
import KAM.III.SlowBand

/-! High increments on the common strip through the fifth derivative. -/
noncomputable section
namespace KAM.III.High
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω}
def H (p : ℝ) := p^(0.49999:ℝ)
def M (p : ℝ) := p^(0.71:ℝ)
def gamma (p t : ℝ) := t * (H p)^(-r)
def costD (d : ℕ) : ℝ := 512^d * cost 8 * spacingConstant

theorem costD_pos (d : ℕ) : 0 < costD d := by
  have h₁ := prefixSingleFactor_pos (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 1/128)
  have hc := spacingConstant_pos
  unfold costD cost
  positivity

theorem high_moment (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {K N : ℕ} (hK : H (h.P j) ≤ (K:ℝ)+1)
    (hKN : K ≤ N) (hN : (N:ℝ) ≤ M (h.P j)) {d : ℕ} (hd : d ≤ 5) :
    Mem (width N) (jet d (band ω r 0 f K N)) ∧
    size (width N) (jet d (band ω r 0 f K N)) ≤
      costD d * (h.P j:ℝ)^2 * (H (h.P j))^d * gamma (h.P j) ‖f‖ := by
  let p : ℝ := h.P j
  have hp : 0 < p := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hH : 0 < H p := Real.rpow_pos_of_pos hp _
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have hb (i : ℕ) (hi : K < i) (hi' : i ≤ N) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 8 ∧
      m^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant * p^2 * (H p)^((d:ℝ)-r) := by
    have hi₀ : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
    obtain ⟨m,hm,hm',he⟩ := high_prefix h j hi₀ ((Nat.cast_le.mpr hi').trans hN)
    have hl : H p ≤ i := hK.trans (by exact_mod_cast hi)
    refine ⟨m,hm,hm',?_⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH hl
      (by unfold r; linarith)) (mul_nonneg spacingConstant_pos.le (sq_nonneg _))
  obtain ⟨hu,hv⟩ := band_moment h.data reg hKN le_rfl hf (show d ≤ 7 by omega)
    (by norm_num : (0:ℝ) ≤ 8) hb
  have hk : ‖proj N f‖ - ‖proj K f‖ ≤ ‖f‖ := (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  refine ⟨hu,hv.trans ((mul_le_mul_of_nonneg_left hk ?_).trans_eq ?_)⟩
  · have ht := spacingConstant_pos
    unfold cost
    positivity
  · change _ = costD d * p^2 * (H p)^d * gamma p ‖f‖
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast]
    unfold costD gamma
    ring

theorem natural_split {p : ℝ} (hp : 1 ≤ p) :
    1 ≤ ⌊H p⌋₊ ∧ ⌊H p⌋₊ ≤ ⌊M p⌋₊ ∧ ⌊M p⌋₊ ≤ p := by
  have hH : 1 ≤ H p := Real.one_le_rpow hp (by norm_num)
  have hhm : H p ≤ M p := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hm : M p ≤ p := by
    simpa only [M,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.71:ℝ) ≤ 1)
  exact ⟨Nat.le_floor (by simpa using hH),Nat.floor_mono hhm,
    (Nat.floor_le (zero_le_one.trans (hH.trans hhm))).trans hm⟩

end KAM.III.High
