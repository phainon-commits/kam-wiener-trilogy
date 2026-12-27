import KAM.III.SlowCoarse
import KAM.Supplement.PastSlowTail

/-! Coarse logarithmic curvature for the original slow cutoff. -/
noncomputable section
namespace KAM.III.Slow

open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {K L : ℕ}

open KAM.III.Moment KAM.III.Flow

theorem on_prefixR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hl : 0 < L) (hL : (L:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    Prefix (slowLift ω L f) (width L) (h.P (j+1)) := by
  have he : Newton.Solution ω ((1/32:ℝ)/L) (Jet.unpack r (proj L f)) (slowLift ω L f) :=
    (finite_prefix reg hw le_rfl hl ((Wiener.proj_norm L f).trans hf) (Wiener.proj_idem L f)).1
  have hm := he.deriv.restrict (by
    unfold width
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity) :
      width L ≤ (1/32:ℝ)/L)
  obtain ⟨hj,hb⟩ := slow_momentR h reg j hf hL
    (by simpa using budget_twoR : budgetR ((2:ℕ):ℝ) 0.0484)
  have hc := constant_pos 2
  refine ⟨(Relative.width_pos hl).le,Relative.prefix_real ω f L,
    strip hm.1 (hm.2.trans (he.small.trans (by norm_num))),?_⟩
  exact strip hj (hb.trans (mul_le_of_le_one_right (by positivity) ho))

theorem tail_pairR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hK : (K:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    (hL : L = ⌊cutoff (h.P (j+1))⌋₊) (hl : L ≤ K) :
    let u := slowLift ω K f
    let v := slowLift ω L f
    let p := (h.P (j+1):ℝ)
    Moment.Bound (weight (width K)) (D u-D v) (tailCharge 1 p) ∧
    Moment.Bound (weight (width K)) (D (D u)-D (D v)) (tailCharge 2 p) := by
  intro u v p
  have ha (d : ℕ) (hd : d ≤ 2) := tail_momentR h reg j hf ho hK hL hl hd
  have h₁ := Moment.strip (ha 1 (by decide)).1 (ha 1 (by decide)).2
  have h₂ := Moment.strip (ha 2 (by decide)).1 (ha 2 (by decide)).2
  have he : band ω r 0 f L K = u-v := rfl
  rw [he,map_sub] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem coarse_approximationR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (j : ℕ) (hK : K = ⌊High.H (h.P (j+1))⌋₊) (b : Threshold (h.P (j+1)))
    (rdy : CoarseReady (h.P (j+1))) (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1) :
    ∃ B : Polynomial ℝ, Approximation (h.P (j+1)) (slowLift ω K f) B := by
  let p := (h.P (j+1):ℝ)
  let N := ⌊cutoff p⌋₊
  let u := slowLift ω K f
  let v := slowLift ω N f
  let R := polySize p
  have hp : 0 < p := b.pos
  have hR : 1 ≤ R := Real.one_le_rpow b.one (by norm_num)
  have hc : 1 ≤ cutoff p := Real.one_le_rpow b.one (by norm_num)
  have hN : 0 < N := Nat.le_floor (by simpa using hc)
  have hN' : (N:ℝ) ≤ cutoff p := Nat.floor_le (zero_le_one.trans hc)
  have hl : N ≤ K := by
    rw [hK]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (0.11999:ℝ) ≤ 0.49999))
  have hKpos : 0 < K := hK.symm ▸ (High.natural_split b.one).1
  have hKu : (K:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ) := by
    rw [hK]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hρ := Relative.width_pos hKpos
  have A := on_prefixR h reg j hf ho hKpos hKu
  have B := on_prefixR h reg j hf ho hN ((Nat.cast_le.mpr hl).trans hKu)
  have D := B.cut hρ.le (Relative.width_anti hN hl)
  obtain ⟨h₁,h₂⟩ := tail_pairR h reg j hf ho hKu (L:=N) rfl hl
  have he := A.log_diff D h₁ h₂
  have hu := (unstrip A.series_bound).1
  have hv := unstrip B.series_bound
  refine ⟨coarse R (seriesB v), (Nat.cast_le.mpr (coarse_degree R _)).trans
    (Nat.floor_le (zero_le_one.trans hR)),?_⟩
  intro x hx
  have hz : |(x:ℂ).im| ≤ width K := by simpa using hρ.le
  have hh := he.value_le hρ.le x
  unfold value at hh
  rw [hu.eval_sub (unstrip D.series_bound).1 hz,Complex.sub_re] at hh
  have hx' := (coarse_error hR B.radius (rdy.2 _ hN hN') hv.1 hx).trans
    (mul_le_mul_of_nonneg_left hv.2 (div_nonneg (by norm_num) (zero_le_one.trans hR)))
  rw [← A.eval_log]
  exact (abs_sub_le _ (eval (seriesB v) x).re _).trans
    ((add_le_add hh hx').trans (log_charge b rdy.1))

end KAM.III.Slow
