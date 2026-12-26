import KAM.III.PairHistoryBand
import KAM.III.CentralLow

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow KAM.III.Bands KAM.III.High
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} (h : Realization hw) {f : X} {N L : ℕ}
include h

theorem Realization.whole_jet (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ (blocks j).Q.curr)
    {d : ℕ} {δ : ℝ} (hd : d ≤ 7) (hb : ∀ S : ℝ, Budget ((blocks j).P.curr) S d δ) :
    Mem (width N) (jet d (axis ω r 0 (proj N f))) ∧
      size (width N) (jet d (axis ω r 0 (proj N f))) ≤ Bands.D d * ((blocks j).P.curr:ℝ)^δ * ‖f‖ := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    h.all_prefix j (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hN)) (hb _)
  obtain ⟨hu,hv⟩ := Slow.prefix_moment h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^d * cost r)] at hv
  exact ⟨hu,hv.trans (mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (D_pos d).le (by positivity)))⟩

theorem Realization.two_lift (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ (blocks j).Q.curr) :
    let u := axis ω r 0 (proj N f)
    (Mem (width N) (jet 2 u) ∧ size (width N) (jet 2 u) ≤ Bands.D 2 * ((blocks j).P.curr:ℝ)^(0.495:ℝ) * ‖f‖) ∧
    (Mem (width N) (jet 3 u) ∧ size (width N) (jet 3 u) ≤ Bands.D 3 * ((blocks j).P.curr:ℝ)^(1.43:ℝ) * ‖f‖) := by
  have b₂ (S : ℝ) : Budget ((blocks j).P.curr) S ((2:ℕ):ℝ) 0.495 := by rw [show ((2:ℕ):ℝ) = 2 by norm_num]; exact curvature_budget
  have b₃ (S : ℝ) : Budget ((blocks j).P.curr) S ((3:ℕ):ℝ) 1.43 := by rw [show ((3:ℕ):ℝ) = 3 by norm_num]; exact third_budget
  exact ⟨h.whole_jet reg j hf hN (by norm_num) b₂,h.whole_jet reg j hf hN (by norm_num) b₃⟩

theorem Realization.displacement_tail (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hN : N ≤ (blocks j).Q.curr)
    {K : ℕ} (hK : High.M ((blocks j).P.curr) ≤ (K:ℝ)+1) (hKN : K ≤ N) :
    Mem (width N) (band ω r 0 f K N) ∧
      size (width N) (band ω r 0 f K N) ≤ Bands.D 0 * ((blocks j).P.curr:ℝ)^(-(1.5571:ℝ)) *
        (‖proj N f‖ - ‖proj K f‖) := by
  have ha (i : ℕ) (hi : K < i) (hi' : i ≤ N) : ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
      m^2 * (i:ℝ)^(((0:ℕ):ℝ)-r) ≤ 4*spacingConstant * ((blocks j).P.curr:ℝ)^(-(1.5571:ℝ)) := by
    have hb : Budget ((blocks j).P.curr) i ((0:ℕ):ℝ) (-1.5571) := by
      rw [Nat.cast_zero]
      exact tail_budget (hK.trans (by exact_mod_cast hi))
    exact h.all_prefix j (Nat.cast_pos.mpr (show 0 < i by omega)) (Nat.cast_le.mpr (hi'.trans hN)) hb
  have hv := band_moment h.data reg hKN le_rfl hf (by norm_num : (0:ℕ) ≤ 7) (by norm_num [r] : 0 ≤ r) ha
  rw [← mul_assoc (512^0 * cost r)] at hv
  exact hv

theorem Realization.high_moment (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {K N : ℕ} (hK : H ((blocks j).P.curr) ≤ (K:ℝ)+1)
    (hKN : K ≤ N) (hN : (N:ℝ) ≤ M ((blocks j).P.curr)) {d : ℕ} (hd : d ≤ 5) :
    Mem (width N) (jet d (band ω r 0 f K N)) ∧
    size (width N) (jet d (band ω r 0 f K N)) ≤
      costD d * ((blocks j).P.curr:ℝ)^2 * (H ((blocks j).P.curr))^d * High.gamma ((blocks j).P.curr) ‖f‖ := by
  let p : ℝ := (blocks j).P.curr
  have hp : 0 < p := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hH : 0 < H p := Real.rpow_pos_of_pos hp _
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have hb (i : ℕ) (hi : K < i) (hi' : i ≤ N) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 8 ∧
      m^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant * p^2 * (H p)^((d:ℝ)-r) := by
    have hi₀ : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
    obtain ⟨m,hm,hm',he⟩ := h.high_prefix j hi₀ ((Nat.cast_le.mpr hi').trans hN)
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
  · change _ = costD d * p^2 * (H p)^d * High.gamma p ‖f‖
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast]
    unfold costD High.gamma
    ring

theorem Realization.low_central (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hp : (blocks j).P.curr ≤ L) (hq : L ≤ (blocks j).Q.curr)
    (hL : (L:ℝ) ≤ ((blocks j).P.curr:ℝ)^(1.505-b₀))
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f=f) :
    centralMass (blocks j).P.curr L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      1+(1536+90*Packet.unitSlope*Bands.D 2)*Positive.residualScale (blocks j).P.curr := by
  have hP : 0 < (blocks j).P.curr := (blocks j).P_valid.1.trans_le (blocks j).P_valid.2
  have hL₀ := hP.trans_le hp
  have hs := (h.two_lift reg j hf hq).1
  rw [he] at hs
  obtain ⟨hv,hv'⟩ := hs.1.restrict (Relative.width_pos hL₀).le
  have hu := (finite_prefix reg hw (le_refl (0:ℝ)) hL₀ hf he).1
  refine low_field hP hL (on_axis hu (by positivity)) (Jet.unpack_real _ _).2 hv (Bands.D_pos _).le ?_
  exact (hv'.trans hs.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)

end KAM.III.History
