import KAM.III.PairHistoryJets
import KAM.III.RelativeJets

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.High KAM.III.Slow KAM.III.Relative
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} (h : Realization hw) {f : X} {K N L d : ℕ} {ξ ζ : Strip.Seq}
include h

theorem Realization.good_prefix (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2 * costD 0 * ‖f‖ ≤ 1/512)
    (hK : K = ⌊H ((blocks j).P.curr)⌋₊) (hKN : K ≤ N) (hN : (N:ℝ) ≤ M ((blocks j).P.curr)) :
    ∃ ξ, Good ω f K N ξ ∧ size (width N) ξ ≤
      2 * (costD 0 * ((blocks j).P.curr:ℝ)^2 * High.gamma ((blocks j).P.curr) ‖f‖) := by
  let p : ℝ := (blocks j).P.curr
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have h₀ := zero_lt_one.trans_le hp
  have hk : 0 < K := hK.symm ▸ (natural_split hp).1
  have hn := hk.trans_le hKN
  have hl : H p ≤ (K:ℝ)+1 := by rw [hK]; exact (Nat.lt_floor_add_one _).le
  have hu : (K:ℝ) ≤ H p := by rw [hK]; exact Nat.floor_le (Real.rpow_nonneg h₀.le _)
  have he := (h.high_moment reg j hf hl hKN hN (by decide : (0:ℕ) ≤ 5)).2
  rw [pow_zero,mul_one] at he
  have hb : 2*size (width N) (prefixLift ω f N - prefixLift ω f K) ≤
      2 * (costD 0 * p^2 * High.gamma p ‖f‖) := mul_le_mul_of_nonneg_left he (by norm_num)
  have hs₀ := prefix_solution reg hw hf hk
  have hx := prefix_solution reg hw hf hn
  have hw₁ := width_spare hk hKN
  have hw₂ : width N ≤ (1/32:ℝ)/N := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hd,hd'⟩ := hs₀.deriv.restrict hw₁
  obtain ⟨ξ,hξ,hξ',hr,ht⟩ := chart (width_pos hn).le (hs₀.mem.restrict hw₁).1 hd
    (hd'.trans (hs₀.small.trans (by norm_num))) (hx.mem.restrict hw₂).1
    (hb.trans (spare hp (norm_nonneg _) hs hk hu)) (prefix_real ω f K) (prefix_real ω f N)
  exact ⟨ξ,⟨hξ,(hξ'.trans hb).trans (spare hp (norm_nonneg _) hs hk hu),hr,ht⟩,hξ'.trans hb⟩


theorem Realization.change (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : 0 < K) (hKN : K ≤ N)
    (hn : ((N+1:ℕ):ℝ) ≤ M ((blocks j).P.curr))
    (hx : Good ω f K (N+1) ξ) (hy : Good ω f K N ζ) :
    Mem (width (N+1)) (ξ-ζ) ∧
    size (width (N+1)) (ξ-ζ) ≤
      2 * (costD 0 * ((blocks j).P.curr:ℝ)^2 * ((N+1:ℕ):ℝ)^(-r) * (‖proj (N+1) f‖ - ‖proj N f‖)) := by
  have hp := width_anti (hK.trans_le hKN) (Nat.le_succ N)
  refine ⟨(hx.mem.sub (hy.mem.restrict hp).1).1,?_⟩
  refine (hx.lip reg hw hf hK hKN (Nat.le_succ _) hy).trans ?_
  obtain ⟨m,hm,hm',he⟩ := h.high_prefix j (by positivity) hn
  have hb (i : ℕ) (hi : N < i) (hi' : i ≤ N+1) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 8 ∧
        m^2 * (i:ℝ)^(((0:ℕ):ℝ)-r) ≤ spacingConstant * ((blocks j).P.curr:ℝ)^2 * ((N+1:ℕ):ℝ)^(-r) := by
    rw [show i=N+1 by omega]
    exact ⟨m,hm,hm',by rw [he,Nat.cast_zero,zero_sub]⟩
  have hv := (band_moment h.data reg (Nat.le_succ N) le_rfl hf
    (by decide : (0:ℕ) ≤ 7) (by norm_num : (0:ℝ) ≤ 8) hb).2
  rw [← mul_assoc (512^0 * cost 8),← mul_assoc (512^0 * cost 8)] at hv
  exact mul_le_mul_of_nonneg_left hv (by norm_num)


theorem Realization.change_jet (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : K = ⌊H ((blocks j).P.curr)⌋₊) (hKN : K ≤ N)
    (hn : ((N+1:ℕ):ℝ) ≤ M ((blocks j).P.curr)) (hL : N+1 ≤ L) (hd : d ≤ 5)
    (hx : Good ω f K (N+1) ξ) (hy : Good ω f K N ζ) :
    Mem (narrow L) (jet d (ξ-ζ)) ∧
    size (narrow L) (jet d (ξ-ζ)) ≤
      relCost d * ((blocks j).P.curr:ℝ)^2 * (H ((blocks j).P.curr))^((d:ℝ)-r) * (‖proj (N+1) f‖ - ‖proj N f‖) := by
  let p : ℝ := (blocks j).P.curr
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have h₀ := zero_lt_one.trans_le hp
  have hH : 0 < H p := Real.rpow_pos_of_pos h₀ _
  have hk : 0 < K := by rw [hK]; exact (natural_split hp).1
  obtain ⟨hv,hv'⟩ := h.change reg j hf hk hKN hn hx hy
  obtain ⟨hj,hj'⟩ := jet_on_width (Nat.succ_pos _) hv (show d ≤ 7 by omega)
  have hℓ : narrow L ≤ narrow (N+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hL)
  obtain ⟨hl,hl'⟩ := hj.restrict hℓ
  refine ⟨hl,(hl'.trans (hj'.trans (mul_le_mul_of_nonneg_left hv' (by positivity)))).trans ?_⟩
  have hnn : 0 ≤ ‖proj (N+1) f‖ - ‖proj N f‖ := by
    have hm := Wiener.proj_norm N (proj (N+1) f)
    rw [Fit.nested (Nat.le_succ _)] at hm
    exact sub_nonneg.mpr hm
  have hh : H p ≤ ((N+1:ℕ):ℝ) := by
    refine (Nat.lt_floor_add_one (H p)).le.trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr (hK ▸ hKN)) _
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have hem := Real.rpow_le_rpow_of_nonpos hH hh (show (d:ℝ)-r ≤ 0 by unfold r; linarith)
  have hpos : (0:ℝ) < (N+1:ℕ) := by positivity
  have ht := mul_le_mul_of_nonneg_left hem
    (show 0 ≤ relCost d * p^2 * (‖proj (N+1) f‖ - ‖proj N f‖) from
      mul_nonneg (mul_nonneg (relCost_pos _).le (sq_nonneg _)) hnn)
  rw [sub_eq_add_neg (d:ℝ) r,Real.rpow_add hpos,Real.rpow_natCast] at ht
  rw [mul_pow]
  unfold relCost p at ht
  unfold relCost
  rw [sub_eq_add_neg (d:ℝ) r]
  linarith only [ht]

theorem Realization.relative_jets (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2 * costD 0 * ‖f‖ ≤ 1/512)
    (hK : K = ⌊H ((blocks j).P.curr)⌋₊) (hKN : K ≤ L) (hL : (L:ℝ) ≤ M ((blocks j).P.curr))
    (hd : d ≤ 5) (hx : Good ω f K L ξ) :
    Mem (narrow L) (jet d ξ) ∧ size (narrow L) (jet d ξ) ≤
      relCost d * ((blocks j).P.curr:ℝ)^2 * H ((blocks j).P.curr)^d * High.gamma ((blocks j).P.curr) ‖f‖ := by
  let p : ℝ := (blocks j).P.curr
  let B := relCost d * p^2 * (H p)^((d:ℝ)-r)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hH : 0 < H p := Real.rpow_pos_of_pos hp' _
  have hk : 0 < K := by rw [hK]; exact (natural_split hp).1
  have hall (n : ℕ) (hn : K ≤ n) (hn' : n ≤ L) (v : Strip.Seq) (hv : Good ω f K n v) :
      Mem (narrow L) (jet d v) ∧
      size (narrow L) (jet d v) ≤ B * (‖proj n f‖ - ‖proj K f‖) := by
    induction n, hn using Nat.le_induction generalizing v with
    | base =>
      rw [hv.base_eq reg hw hf hk,map_zero,size_zero,sub_self,mul_zero]
      exact ⟨mem_zero _,le_rfl⟩
    | succ n hn ih =>
      have hm := (Nat.cast_le.mpr hn').trans hL
      obtain ⟨w,hw',_⟩ := h.good_prefix reg j hf hs hK hn
        ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm)
      obtain ⟨h₁,h₁'⟩ := ih (by omega) w hw'
      obtain ⟨h₂,h₂'⟩ := h.change_jet reg j hf hK hn hm hn' hd hv hw'
      have hh := h₂.add h₁
      rw [← map_add,sub_add_cancel] at hh
      exact ⟨hh.1,(hh.2.trans (add_le_add h₂' h₁')).trans_eq (by unfold B p; ring)⟩
  obtain ⟨hv,hv'⟩ := hall L hKN le_rfl ξ hx
  have hn : ‖proj L f‖-‖proj K f‖ ≤ ‖f‖ :=
    (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  have hb : 0 ≤ B := by unfold B; have := relCost_pos d; positivity
  refine ⟨hv,hv'.trans ((mul_le_mul_of_nonneg_left hn hb).trans_eq ?_)⟩
  unfold B High.gamma
  rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast]
  unfold p
  ring

end KAM.III.History
