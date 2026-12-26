import KAM.III.PairQuietTailMoment

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow KAM.III.Flow KAM.III.Moment
open Wiener (X proj)

theorem Realization.quiet_log_prefix {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    {L : ℕ} (hl : 0 < L) (hL : (L:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) :
    Prefix (Relative.prefixLift ω f L) (Slow.width L) (blocks j).P.curr := by
  have he := Relative.prefix_solution reg hw hf hl
  have hm := he.deriv.restrict (by
    unfold Slow.width
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity) : Slow.width L ≤ (1/32:ℝ)/L)
  obtain ⟨hj,hb⟩ := h.quiet_moment j hq reg hf hL
    (by simpa using budget_two : budget ((2:ℕ):ℝ) 0.0484) (.inr (by norm_num))
  have hc := constant_pos 2
  refine ⟨(Relative.width_pos hl).le,Relative.prefix_real ω f L,
    strip hm.1 (hm.2.trans (he.small.trans (by norm_num))),?_⟩
  exact strip hj (hb.trans (mul_le_of_le_one_right (by positivity) ho))

theorem Realization.quiet_coarse {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false)
    (b : Threshold (blocks j).P.curr) (rdy : CoarseReady (blocks j).P.curr)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1) :
    let p := ((blocks j).P.curr:ℝ)
    let K := ⌊High.H p⌋₊
    ∃ B : Polynomial ℝ, Approximation p (Relative.prefixLift ω f K) B := by
  intro p K
  let N := ⌊cutoff p⌋₊
  let u := Relative.prefixLift ω f K
  let v := Relative.prefixLift ω f N
  let R := polySize p
  have hp : 0 < p := b.pos
  have hR : 1 ≤ R := Real.one_le_rpow b.one (by norm_num)
  have hc : 1 ≤ cutoff p := Real.one_le_rpow b.one (by norm_num)
  have hN : 0 < N := Nat.le_floor (by simpa using hc)
  have hN' : (N:ℝ) ≤ cutoff p := Nat.floor_le (zero_le_one.trans hc)
  have hK : 0 < K := (High.natural_split b.one).1
  have hK' : (K:ℝ) ≤ p^(0.49999:ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hl : N ≤ K := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (0.11999:ℝ) ≤ 0.49999))
  have hρ := Relative.width_pos hK
  have A := h.quiet_log_prefix reg j hq hf ho hK hK'
  have B := h.quiet_log_prefix reg j hq hf ho hN ((Nat.cast_le.mpr hl).trans hK')
  have D := B.cut hρ.le (Relative.width_anti hN hl)
  have ha (d : ℕ) (hd : d ≤ 2) := h.quiet_tail_moment reg j hq hf ho hK' rfl hl hd
  have h₁ := strip (ha 1 (by decide)).1 (ha 1 (by decide)).2
  have h₂ := strip (ha 2 (by decide)).1 (ha 2 (by decide)).2
  have he : band ω r 0 f N K = u-v := rfl
  rw [he,map_sub] at h₁ h₂
  have he' := A.log_diff D h₁ h₂
  have hu := (unstrip A.series_bound).1
  have hv := unstrip B.series_bound
  refine ⟨coarse R (seriesB v), (Nat.cast_le.mpr (coarse_degree R _)).trans
    (Nat.floor_le (zero_le_one.trans hR)),?_⟩
  intro x hx
  have hz : |(x:ℂ).im| ≤ Slow.width K := by simpa using hρ.le
  have hh := he'.value_le hρ.le x
  unfold value at hh
  rw [hu.eval_sub (unstrip D.series_bound).1 hz,Complex.sub_re] at hh
  have hx' := (coarse_error hR B.radius (rdy.2 _ hN hN') hv.1 hx).trans
    (mul_le_mul_of_nonneg_left hv.2 (div_nonneg (by norm_num) (zero_le_one.trans hR)))
  rw [← A.eval_log]
  exact (abs_sub_le _ (eval (seriesB v) x).re _).trans
    ((add_le_add hh hx').trans (log_charge b rdy.1))

end KAM.III.History
