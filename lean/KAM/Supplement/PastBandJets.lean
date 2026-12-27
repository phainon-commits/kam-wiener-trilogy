import KAM.III.BandJets
import KAM.Supplement.PastBandRecords

noncomputable section
namespace KAM.III.Bands
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {N : ℕ}

theorem whole_jetR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j)
    {d : ℕ} {δ : ℝ} (hd : d ≤ 7) (hb : ∀ S : ℝ, BudgetR (h.P j) S d δ) :
    Mem (width N) (jet d (axis ω r 0 (proj N f))) ∧
      size (width N) (jet d (axis ω r 0 (proj N f))) ≤ D d * (h.P j:ℝ)^δ * ‖f‖ := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    all_prefixR h j (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hN)) (hb _)
  obtain ⟨hu,hv⟩ := Slow.prefix_moment h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^d * cost r)] at hv
  exact ⟨hu,hv.trans (mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (D_pos d).le (by positivity)))⟩

theorem two_liftR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j) :
    let u := axis ω r 0 (proj N f)
    (Mem (width N) (jet 2 u) ∧ size (width N) (jet 2 u) ≤ D 2 * (h.P j:ℝ)^(0.495:ℝ) * ‖f‖) ∧
    (Mem (width N) (jet 3 u) ∧ size (width N) (jet 3 u) ≤ D 3 * (h.P j:ℝ)^(1.43:ℝ) * ‖f‖) := by
  have b₂ (S : ℝ) : BudgetR (h.P j) S ((2:ℕ):ℝ) 0.495 := by rw [show ((2:ℕ):ℝ) = 2 by norm_num]; exact curvature_budgetR
  have b₃ (S : ℝ) : BudgetR (h.P j) S ((3:ℕ):ℝ) 1.43 := by rw [show ((3:ℕ):ℝ) = 3 by norm_num]; exact third_budgetR
  exact ⟨whole_jetR h reg j hf hN (by norm_num) b₂,whole_jetR h reg j hf hN (by norm_num) b₃⟩

theorem displacement_tailR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ h.Q j)
    {K : ℕ} (hK : High.M (h.P j) ≤ (K:ℝ)+1) (hKN : K ≤ N) :
    Mem (width N) (band ω r 0 f K N) ∧
      size (width N) (band ω r 0 f K N) ≤ D 0 * (h.P j:ℝ)^(-(1.5571:ℝ)) *
        (‖proj N f‖ - ‖proj K f‖) := by
  have ha (i : ℕ) (hi : K < i) (hi' : i ≤ N) : ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
      m^2 * (i:ℝ)^(((0:ℕ):ℝ)-r) ≤ 4*spacingConstant * (h.P j:ℝ)^(-(1.5571:ℝ)) := by
    have hb : BudgetR (h.P j) i ((0:ℕ):ℝ) (-1.5571) := by
      rw [Nat.cast_zero]
      exact tail_budgetR (hK.trans (by exact_mod_cast hi))
    exact all_prefixR h j (Nat.cast_pos.mpr (show 0 < i by omega)) (Nat.cast_le.mpr (hi'.trans hN)) hb
  have hv := band_moment h.data reg hKN le_rfl hf (by norm_num : (0:ℕ) ≤ 7) (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^0 * cost r)] at hv
  exact hv

end KAM.III.Bands
