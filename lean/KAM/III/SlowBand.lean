import KAM.III.SlowIncrement

/-! Telescoping with the actual Wiener mass in each frequency band. -/
noncomputable section
namespace KAM.III.Slow
open KAM.II KAM.II.Transfer KAM.I KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s B b : ℝ} {f : X} {K N L : ℕ}

def band (ω r s : ℝ) (f : X) (K N : ℕ) :=
  axis ω r s (proj N f) - axis ω r s (proj K f)

theorem band_moment (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hK : K ≤ N) (hL : N ≤ L) (hf : ‖f‖ ≤ Shell.small τ C r)
    {d : ℕ} (hd₀ : d ≤ 7) (hb₀ : 0 ≤ b)
    (hb : ∀ j : ℕ, K < j → j ≤ N → ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M b ∧
      M^2 * (j:ℝ)^((d:ℝ)-r) ≤ B) :
    Mem (width L) (jet d (band ω r s f K N)) ∧
      size (width L) (jet d (band ω r s f K N)) ≤
        512^d * cost b * B * (‖proj N f‖ - ‖proj K f‖) := by
  have hc : 0 ≤ cost b := by unfold cost; positivity
  have hall (j : ℕ) (hkj : K ≤ j) (hj : j ≤ N) :
      Mem (width L) (jet d (axis ω r s (proj j f) - axis ω r s (proj K f))) ∧
      size (width L) (jet d (axis ω r s (proj j f) - axis ω r s (proj K f))) ≤
        512^d * cost b * B * (‖proj j f‖ - ‖proj K f‖) := by
    induction j, hkj using Nat.le_induction with
    | base =>
      rw [sub_self,map_zero,sub_self,mul_zero,size_zero]
      exact ⟨mem_zero _,le_rfl⟩
    | succ j hkj ih =>
      obtain ⟨hi,hi'⟩ := ih (by omega)
      obtain ⟨M,hM,hm,hm'⟩ := hb (j+1) (Nat.lt_succ_of_le hkj) hj
      obtain ⟨z,hz,he⟩ := increment_formula j f
      have hn : 0 ≤ ‖proj (j+1) f‖ - ‖proj j f‖ := by
        have hh := Wiener.proj_norm j (proj (j+1) f)
        rw [Fit.nested (Nat.le_succ _)] at hh
        exact sub_nonneg.mpr hh
      have hy : ‖proj j f‖ + |‖proj (j+1) f‖ - ‖proj j f‖| ≤ Shell.small τ C r := by
        rw [abs_of_nonneg hn,add_sub_cancel]
        exact (Wiener.proj_norm _ _).trans hf
      have hs := segment hb₀ hM hm a h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hy
      dsimp only at hs
      rw [← he,abs_of_nonneg hn] at hs
      obtain ⟨hu,hu'⟩ := increment_moment (Nat.succ_pos _) hs.1 hd₀
      have hl : width L ≤ width (j+1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hj.trans hL)
      obtain ⟨hv,hv'⟩ := hu.restrict hl
      have hd := hv'.trans (hu'.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      have hx := hv.add hi
      rw [← map_add,sub_add_sub_cancel] at hx
      have h₀ : (0:ℝ) < ↑(j+1:ℕ) := by positivity
      refine ⟨hx.1,(hx.2.trans (add_le_add hd hi')).trans ?_⟩
      rw [sub_eq_add_neg,Real.rpow_add h₀,Real.rpow_natCast] at hm'
      have ht := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 512^d * cost b *
        (‖proj (j+1) f‖ - ‖proj j f‖) by positivity)
      rw [mul_pow]
      linarith only [ht]
  exact hall N hK le_rfl

theorem prefix_moment (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N ≤ L) (hf : ‖f‖ ≤ Shell.small τ C r)
    {d : ℕ} (hd₀ : d ≤ 7) (hb₀ : 0 ≤ b)
    (hb : ∀ j : ℕ, 0 < j → j ≤ N → ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M b ∧
      M^2 * (j:ℝ)^((d:ℝ)-r) ≤ B) :
    Mem (width L) (jet d (axis ω r s (proj N f))) ∧
      size (width L) (jet d (axis ω r s (proj N f))) ≤ 512^d * cost b * B * ‖proj N f‖ := by
  have hp₀ : proj 0 f = 0 := by
    apply Subtype.ext
    apply lp.ext
    funext i
    rw [Wiener.proj_apply]
    split
    · rename_i hi
      rw [show i = 0 by omega,f.property.1]
      rfl
    · rfl
  have ht := band_moment a h (Nat.zero_le N) hL hf hd₀ hb₀ hb
  unfold band at ht
  rw [hp₀,axis,axis,Shell.actual_zero a.irr,map_zero,sub_zero,norm_zero,sub_zero] at ht
  exact ht

end KAM.III.Slow
