import KAM.III.VariationTheorem
import KAM.III.SlowMain
import KAM.III.RelativeBand
import KAM.I.ShellReal

/-! Elimination of the Lipschitz budget from the ordered variation estimate. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip
open Wiener (X)
open Set

theorem fine_slope_lip {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    {s : ℝ} (hs : 0.27 ≤ s) (x y : ℝ) :
    let p : ℝ := h.P (j+1)
    let u := axisPrefix ω f ⌊p^(0.49999:ℝ)⌋₊
    |physicalSlope u x - physicalSlope u y| ≤ Slow.constant 2 * p^s * |x-y| := by
  let p : ℝ := h.P (j+1)
  let n := ⌊High.H p⌋₊
  let u := axisPrefix ω f n
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hn : 0 < n := (High.natural_split hp).1
  have hn' : (n:ℝ) ≤ p^(0.49999:ℝ) := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hp) _)
  have hsol := Relative.prefix_solution hReg hw hf hn
  have hmem : Mem 0 (D u) := (hsol.deriv.restrict (by positivity : (0:ℝ) ≤ (1/32:ℝ)/n)).1
  have hh := Slow.slow_moment h hReg j hf hn'
    (show Slow.budget ((2:ℕ):ℝ) 0.0484 by rw [Nat.cast_ofNat]; exact Slow.budget_two)
  obtain ⟨hm,hl⟩ := hh.1.restrict (Relative.width_pos hn).le
  have hm' : Mem 0 (D (D u)) := hm
  have hb : size 0 (D (D u)) ≤ Slow.constant 2 * p^s := by
    have hc := Slow.constant_pos 2
    refine (hl.trans hh.2).trans ?_
    exact (mul_le_of_le_one_right (mul_nonneg hc.le (by positivity)) ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hc.le)
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (physicalSlope u) (slopeDerivative u z) univ z :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      (Shell.deriv_at_axis hmem hm' z)).const_add 1).hasDerivWithinAt
  have hb' (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖slopeDerivative u z‖ ≤ Slow.constant 2*p^s := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((hm'.eval_bound (by simp)).trans hb)
  simpa only [Real.norm_eq_abs] using!
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb' (mem_univ y) (mem_univ x)

def variationBound (K M ε : ℝ) :=
  36*K*Real.exp 1*128*(2+(Real.log M+3/ε)/Real.log 2) +
    K*Real.exp 1*(10*Slow.constant 2+2)

theorem variation_absorb {K M p R ℓ ε : ℝ}
    (hK : 0 ≤ K) (hM : 1 ≤ M) (hp : 1 ≤ p) (hR : 0 ≤ R) (hl : 0 ≤ ℓ) (he : 0 < ε) :
    (36*K*Real.exp 1)*(1+128*R*ℓ)*(2+(Real.log M+3*Real.log p)/Real.log 2) +
      (K*Real.exp 1)*(10*(Slow.constant 2*R)+2*R)*ℓ ≤
        variationBound K M ε * p^ε * (1+R*ℓ) := by
  have hp' := zero_lt_one.trans_le hp
  have hpow := Real.one_le_rpow hp he.le
  have hm := Real.log_nonneg hM
  have hlp := Real.log_nonneg hp
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog : Real.log p ≤ p^ε/ε := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp' ε)
    rw [Real.log_rpow hp'] at h
    rw [le_div_iff₀ he]
    linarith
  have hA : 2+(Real.log M+3*Real.log p)/Real.log 2 ≤
      (2+(Real.log M+3/ε)/Real.log 2)*p^ε := by
    rw [add_mul,div_mul_eq_mul_div]
    refine add_le_add (le_mul_of_one_le_right (by norm_num) hpow) ?_
    apply div_le_div_of_nonneg_right _ h₂.le
    rw [add_mul,div_mul_eq_mul_div]
    refine add_le_add (le_mul_of_one_le_right hm hpow) ?_
    exact (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by ring)
  have hb : 1+128*R*ℓ ≤ 128*(1+R*ℓ) := by linarith
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 36*K*Real.exp 1))
    hA (by positivity) (by positivity)
  have hc := Slow.constant_pos 2
  have hh : R*ℓ ≤ p^ε * (1+R*ℓ) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hpow)
  have h₃ := mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ K*Real.exp 1*(10*Slow.constant 2+2))
  unfold variationBound
  linarith only [h₁,h₃]

theorem fine_variation {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) {β μ ε : ℝ} (he : 0 < ε)
    (hβ : β ≤ 2) (hμ : 0 ≤ μ)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (ht : ‖f‖ ≤ 1)
    {a b δ c K d cMax B₀ B : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hc : 0 < c) (hcM : c ≤ cMax) (hK : 0 ≤ K)
    (hB₀ : 0 ≤ B₀)
    (hδ : d*(h.P (j+1):ℝ)^(μ-0.5) ≤ δ)
    (hsmall : δ*(10*(h.P (j+1):ℝ)^(-β)/c) ≤ 1/2)
    (ht₀ : 4*(logTailConstant slowInverseConstant*‖f‖)*cMax ≤ d)
    (hB : |B| ≤ B₀*(h.P (j+1):ℝ))
    (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    let P : ℝ := h.P (j+1)
    let R := P^cutoffExponent β μ
    let H := ⌊P^(0.49999:ℝ)⌋₊
    let η := P^(-β)
    let M := max 1 (256*cMax*(2/d+B₀))
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      variationBound K M ε * P^ε * (1+R*(b-a)) := by
  let P : ℝ := h.P (j+1)
  let R := P^cutoffExponent β μ
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hR : 0 < R := Real.rpow_pos_of_pos hp' _
  have hL : 0 ≤ Slow.constant 2 * R := mul_nonneg (Slow.constant_pos 2).le hR.le
  have hh := paper_variation (n := n) h hReg j hβ hμ hlo hhi hf hab hd hc hcM hK hL hB₀ hδ hsmall ht₀
    hB χ hχ hχlip (fun x _ y _ => fine_slope_lip h hReg j hf ht hlo x y) hum hus
  exact hh.trans (variation_absorb hK (le_max_left _ _) hp hR.le (sub_nonneg.mpr hab) he)

end KAM.III
