import KAM.III.PairHistoryJets
import KAM.III.CentralScales

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.II.Transfer KAM.III.Central
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {L : ℕ} {f : X}

theorem Realization.truncate (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hp : (blocks j).P.curr ≤ L) (hq : L ≤ (blocks j).Q.curr)
    (hL : (L:ℝ) ≤ lStar (blocks j).P.curr)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f) :
    centralMass (blocks j).P.curr L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      centralMass (blocks j).P.curr L
        (carrier (L:ℤ) (axis ω r 0 (proj ⌊High.M (blocks j).P.curr⌋₊ f)))+
        truncConstant * ((blocks j).P.curr:ℝ)^(-(0.0365:ℝ)) := by
  let K := ⌊High.M (blocks j).P.curr⌋₊
  have hp₀ : 0 < (blocks j).P.curr := (blocks j).P_valid.1.trans_le (blocks j).P_valid.2
  have hp₁ : 1 ≤ ((blocks j).P.curr:ℝ) := by exact_mod_cast hp₀
  have hl := hp₀.trans_le hp
  obtain ⟨ha,hb,hc⟩ := High.natural_split hp₁
  have hk : 0 < K := ha.trans hb
  have hkp : K ≤ (blocks j).P.curr := Nat.cast_le.mp hc
  have hkl := hkp.trans hp
  have hu := on_axis (finite_prefix reg hw (le_refl (0:ℝ)) hl hf he).1 (by positivity)
  have hv := on_axis (Relative.prefix_solution reg hw hf hk) (by positivity)
  have hd := (h.two_lift reg j hf (hkl.trans hq)).1
  obtain ⟨hd₁,hd₂⟩ := hd.1.restrict (Relative.width_pos hk).le
  have hM := (hd₂.trans hd.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)
  have hres := residue_of_solution (n := L) hp₀ hv (Relative.prefix_real ω f K) hd₁ hM
  obtain ⟨hm,hm'⟩ := h.displacement_tail reg j hf hq (Nat.lt_floor_add_one _).le hkl
  have hw' := ((hm.restrict (Relative.width_pos hl).le).2.trans hm').trans
    (mul_le_of_le_one_right (mul_nonneg (Bands.D_pos _).le (by positivity))
      (((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)).trans ht))
  unfold Slow.band at hw'
  rw [he] at hw'
  exact (central_perturb hu.mem hv.mem L hres _
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans (phase_scale hp₁ hL))).trans
      (add_le_add_right (trunc_scale hp₁ hL) _)

end KAM.III.History
