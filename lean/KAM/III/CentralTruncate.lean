import KAM.III.CentralScales

/-! A uniform carrier replacement, applied before localization. -/
noncomputable section
namespace KAM.III.Central
open KAM.I KAM.I.Strip KAM.II KAM.II.Transfer
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {L : ℕ} {f : X}

theorem truncate (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hp : h.P j ≤ L) (hq : L ≤ h.Q j) (hL : (L:ℝ) ≤ lStar (h.P j))
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f) :
    centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 (proj ⌊High.M (h.P j)⌋₊ f)))+
        truncConstant * (h.P j:ℝ)^(-(0.0365:ℝ)) := by
  let K := ⌊High.M (h.P j)⌋₊
  have hp₀ : 0 < h.P j := SparsePairs.den_pos hw _
  have hp₁ : 1 ≤ (h.P j:ℝ) := by exact_mod_cast hp₀
  have hl := hp₀.trans_le hp
  obtain ⟨ha,hb,hc⟩ := High.natural_split hp₁
  have hk : 0 < K := ha.trans hb
  have hkp : K ≤ h.P j := Nat.cast_le.mp hc
  have hkl := hkp.trans hp
  have hu := on_axis (finite_prefix reg hw (le_refl (0:ℝ)) hl hf he).1 (by positivity)
  have hv := on_axis (Relative.prefix_solution reg hw hf hk) (by positivity)
  have hd := (Bands.two_lift h reg j hf (hkl.trans hq)).1
  obtain ⟨hd₁,hd₂⟩ := hd.1.restrict (Relative.width_pos hk).le
  have hM := (hd₂.trans hd.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)
  have hres := residue_of_solution (n := L) hp₀ hv (Relative.prefix_real ω f K) hd₁ hM
  obtain ⟨hm,hm'⟩ := Bands.displacement_tail h reg j hf hq (Nat.lt_floor_add_one _).le hkl
  have hw' := ((hm.restrict (Relative.width_pos hl).le).2.trans hm').trans
    (mul_le_of_le_one_right (mul_nonneg (Bands.D_pos _).le (by positivity))
      (((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)).trans ht))
  unfold Slow.band at hw'
  rw [he] at hw'
  exact (central_perturb hu.mem hv.mem L hres _
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans (phase_scale hp₁ hL))).trans
      (add_le_add_right (trunc_scale hp₁ hL) _)

end KAM.III.Central
