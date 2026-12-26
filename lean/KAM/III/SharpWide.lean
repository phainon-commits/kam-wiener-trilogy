import KAM.III.SlowBand

/-! Wider strips for the first four derivatives along the real prefix path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.III.Slow
open KAM.II KAM.I KAM.I.Strip
open Wiener (X proj)

variable {ω τ γ C r s B b : ℝ} {f : X} {K N L : ℕ}

def wide (L : ℕ) := (1/128:ℝ)/L

theorem wide_jet {u : Strip.Seq} (hL : 0 < L)
    (hu : Mem ((1/64:ℝ)/L) u) {d : ℕ} (hd : d ≤ 4) :
    Mem (wide L) (jet d u) ∧
      size (wide L) (jet d u) ≤ (512*(L:ℝ))^d * size ((1/64:ℝ)/L) u := by
  have ht : 0 < width L := by unfold width; positivity
  have he : (width L)⁻¹ = 512 * (L:ℝ) := by unfold width; rw [inv_div]; ring
  let σ := (1/64:ℝ)/L
  have h (n : ℕ) : Mem (σ - n*width L) (jet n u) ∧
      size (σ - n*width L) (jet n u) ≤ (512*(L:ℝ))^n * size σ u := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul]
      exact ⟨hu,le_rfl⟩
    | succ n ih =>
      obtain ⟨ha,hb⟩ := ih.1.derivative ht
      have hc := hb.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity))
      rw [he] at hc
      rw [Nat.cast_succ,show σ - (n+1:ℝ)*width L = σ - n*width L - width L by ring]
      exact ⟨ha,hc.trans_eq (by ring)⟩
  have hb : wide L ≤ σ - d*width L := by
    rw [show σ = 8 * width L by unfold σ width; ring]
    have hd' : (d:ℝ) ≤ 4 := by exact_mod_cast hd
    rw [show wide L = 4 * width L by unfold wide width; ring]
    linarith [mul_le_mul_of_nonneg_right hd' ht.le]
  obtain ⟨ha,hc⟩ := (h d).1.restrict hb
  exact ⟨ha,hc.trans (h d).2⟩

theorem wide_band (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hK : K ≤ N) (hL : N ≤ L) (hf : ‖f‖ ≤ Shell.small τ C r)
    {d : ℕ} (hd₀ : d ≤ 4) (hb₀ : 0 ≤ b)
    (hb : ∀ j : ℕ, K < j → j ≤ N → ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M b ∧
      M^2 * (j:ℝ)^((d:ℝ)-r) ≤ B) :
    Mem (wide L) (jet d (band ω r s f K N)) ∧
      size (wide L) (jet d (band ω r s f K N)) ≤
        512^d * cost b * B * (‖proj N f‖ - ‖proj K f‖) := by
  have hc : 0 ≤ cost b := by unfold cost; positivity
  have hall (j : ℕ) (hkj : K ≤ j) (hj : j ≤ N) :
      Mem (wide L) (jet d (axis ω r s (proj j f) - axis ω r s (proj K f))) ∧
      size (wide L) (jet d (axis ω r s (proj j f) - axis ω r s (proj K f))) ≤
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
      have hs := Slow.segment hb₀ hM hm a h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hy
      dsimp only at hs
      rw [← he,abs_of_nonneg hn] at hs
      obtain ⟨hu,hu'⟩ := wide_jet (Nat.succ_pos _) hs.1 hd₀
      have hl : wide L ≤ wide (j+1) :=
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

theorem wide_prefix (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N ≤ L) (hf : ‖f‖ ≤ Shell.small τ C r)
    {d : ℕ} (hd₀ : d ≤ 4) (hb₀ : 0 ≤ b)
    (hb : ∀ j : ℕ, 0 < j → j ≤ N → ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M b ∧
      M^2 * (j:ℝ)^((d:ℝ)-r) ≤ B) :
    Mem (wide L) (jet d (axis ω r s (proj N f))) ∧
      size (wide L) (jet d (axis ω r s (proj N f))) ≤ 512^d * cost b * B * ‖proj N f‖ := by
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
  have ht := wide_band a h (Nat.zero_le N) hL hf hd₀ hb₀ hb
  unfold band at ht
  rw [hp₀,axis,axis,Shell.actual_zero a.irr,map_zero,sub_zero,norm_zero,sub_zero] at ht
  exact ht


end KAM.III.Sharp
