import KAM.III.BandRecords

/-! Scale-uniform estimates with explicit constants for the true response. -/
noncomputable section
namespace KAM.III.Bands
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow
open Wiener (X proj)

def D (d : ℕ) : ℝ := 512^d * cost r * (4*spacingConstant)
theorem D_pos (d : ℕ) : 0 < D d := by
  have hc := spacingConstant_pos
  have hb := prefixSingleFactor_pos (by norm_num [r] : 0 ≤ r) (by norm_num : (0:ℝ) < 1/128)
  unfold D cost
  positivity

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {N : ℕ}

theorem whole_jet (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j)
    {d : ℕ} {δ : ℝ} (hd : d ≤ 7) (hb : ∀ S : ℝ, Budget (h.P j) S d δ) :
    Mem (width N) (jet d (axis ω r 0 (proj N f))) ∧
      size (width N) (jet d (axis ω r 0 (proj N f))) ≤ D d * (h.P j:ℝ)^δ * ‖f‖ := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    all_prefix h j (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hN)) (hb _)
  obtain ⟨hu,hv⟩ := Slow.prefix_moment h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^d * cost r)] at hv
  exact ⟨hu,hv.trans (mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (D_pos d).le (by positivity)))⟩

theorem two_lift (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j) :
    let u := axis ω r 0 (proj N f)
    (Mem (width N) (jet 2 u) ∧ size (width N) (jet 2 u) ≤ D 2 * (h.P j:ℝ)^(0.495:ℝ) * ‖f‖) ∧
    (Mem (width N) (jet 3 u) ∧ size (width N) (jet 3 u) ≤ D 3 * (h.P j:ℝ)^(1.43:ℝ) * ‖f‖) := by
  have b₂ (S : ℝ) : Budget (h.P j) S ((2:ℕ):ℝ) 0.495 := by rw [show ((2:ℕ):ℝ) = 2 by norm_num]; exact curvature_budget
  have b₃ (S : ℝ) : Budget (h.P j) S ((3:ℕ):ℝ) 1.43 := by rw [show ((3:ℕ):ℝ) = 3 by norm_num]; exact third_budget
  exact ⟨whole_jet h reg j hf hN (by norm_num) b₂,whole_jet h reg j hf hN (by norm_num) b₃⟩

theorem displacement_tail (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j)
    {K : ℕ} (hK : High.M (h.P j) ≤ (K:ℝ)+1) (hKN : K ≤ N) :
    Mem (width N) (band ω r 0 f K N) ∧
      size (width N) (band ω r 0 f K N) ≤ D 0 * (h.P j:ℝ)^(-(1.5571:ℝ)) *
        (‖proj N f‖ - ‖proj K f‖) := by
  have ha (i : ℕ) (hi : K < i) (hi' : i ≤ N) : ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
      m^2 * (i:ℝ)^(((0:ℕ):ℝ)-r) ≤ 4*spacingConstant * (h.P j:ℝ)^(-(1.5571:ℝ)) := by
    have hb : Budget (h.P j) i ((0:ℕ):ℝ) (-1.5571) := by
      rw [Nat.cast_zero]
      exact tail_budget (hK.trans (by exact_mod_cast hi))
    exact all_prefix h j (Nat.cast_pos.mpr (show 0 < i by omega)) (Nat.cast_le.mpr (hi'.trans hN)) hb
  have hv := band_moment h.data reg hKN le_rfl hf (by norm_num : (0:ℕ) ≤ 7) (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^0 * cost r)] at hv
  exact hv

end KAM.III.Bands
