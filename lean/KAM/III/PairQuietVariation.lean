import KAM.III.VariationTheorem
import KAM.III.PairQuietVariationCore

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton
open Wiener (X)
open Set

theorem quiet_variation {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {β μ : ℝ}
    (hβ : β ≤ 2) (hμ : 0 ≤ μ)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {a b δ c K L d cMax B₀ B : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hc : 0 < c) (hcM : c ≤ cMax) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hB₀ : 0 ≤ B₀)
    (hδ : d*((blocks j).P.curr:ℝ)^(μ-0.5) ≤ δ)
    (hsmall : δ*(10*((blocks j).P.curr:ℝ)^(-β)/c) ≤ 1/2)
    (ht₀ : 4*(logTailConstant slowInverseConstant*‖f‖)*cMax ≤ d)
    (hB : |B| ≤ B₀*((blocks j).P.curr:ℝ))
    (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    (hAlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |physicalSlope (axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊) x-
       physicalSlope (axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊) y| ≤ L*|x-y|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    let P : ℝ := (blocks j).P.curr
    let R := P^cutoffExponent β μ
    let H := ⌊P^(0.49999:ℝ)⌋₊
    let η := P^(-β)
    let M := max 1 (256*cMax*(2/d+B₀))
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      (36*K*Real.exp 1)*(1+128*R*(b-a)) * (2+(Real.log M+3*Real.log P)/Real.log 2) +
        (K*Real.exp 1)*(10*L+2*R)*(b-a) := by
  dsimp only
  let P : ℝ := (blocks j).P.curr
  let R := P^cutoffExponent β μ
  let η := P^(-β)
  let N := ⌊R⌋₊
  let H := ⌊P^(0.49999:ℝ)⌋₊
  let ρ := (1/32:ℝ)/N
  let M := max 1 (256*cMax*(2/d+B₀))
  let A := logTailConstant slowInverseConstant*‖f‖
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hP' := zero_lt_one.trans_le hP
  have hη : 0 < η := Real.rpow_pos_of_pos hP' _
  have hδ' := (mul_pos hd (Real.rpow_pos_of_pos hP' (μ-0.5))).trans_le hδ
  have hR1 : 1 ≤ R := Real.one_le_rpow hP (by linarith)
  have hN₀ : 0 < N := Nat.le_floor (show ((1:ℕ):ℝ) ≤ R by simpa using hR1)
  have hN₁ : R ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one R).le
  have hN₂ : (N:ℝ) ≤ R := Nat.floor_le (zero_le_one.trans hR1)
  have hNH : N ≤ H := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hP (hhi.trans (by norm_num)))
  have hR : P^(0.27:ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le hP hlo
  have hH : (H:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (Real.rpow_nonneg hP'.le _)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨degree,hdegree,hdegree'⟩ := paper_degree_budget hP hβ hμ hd hδ hc hcM hB₀ hB
  let blocks := ⌈(b-a)/(ρ/4)⌉₊
  obtain ⟨hblocks,hblocks'⟩ := ceil_blocks hab (show 0 < ρ/4 by positivity)
  have hA : 0 ≤ A := by dsimp [A,logTailConstant]; positivity
  have hAc : 4*A*c ≤ d := (mul_le_mul_of_nonneg_left hcM (by positivity)).trans ht₀
  obtain ⟨hval₀,hder₀⟩ := paper_tail_budget hP' (show R=P^cutoffExponent β μ from rfl)
    hd hδ hc hAc
  have hval₁ : (1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η/(2*c) := hdegree.trans
    (div_le_div_of_nonneg_left hη.le (by positivity) (by linarith))
  have hder₁ : (4/ρ)*(1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η*R/(2*c) := by
    have he : 4/ρ = 128*(N:ℝ) := by dsimp [ρ]; field_simp; ring
    have ht := mul_le_mul_of_nonneg_left hdegree (show 0 ≤ 4/ρ by positivity)
    rw [he] at ht
    rw [he,mul_assoc]
    refine ht.trans ?_
    have hm := mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ η/(2*c) by positivity)
    convert hm using 1 <;> field_simp
    dsimp [η]
    ring
  have hval := (add_le_add hval₀ hval₁).trans_eq (by ring :
    η/(2*c)+η/(2*c)=η/c)
  have hder := (add_le_add hder₀ hder₁).trans_eq (by ring :
    η*R/(2*c)+η*R/(2*c)=η*R/c)
  have hresult := quiet_variation_quantitative (n := n) h hReg j hq hR hN₁ hN₀ hH hNH hf hab hδ' hη hc
    hK hL hsmall B χ hχ hχlip hAlip degree blocks hblocks
    (by simpa only [A,mul_right_comm] using hval)
    (by simpa only [A,mul_right_comm] using hder) hum hus
  have hblocks'' : (blocks:ℝ) ≤ 1+128*R*(b-a) := by
    have he : (b-a)/(ρ/4) = 128*(N:ℝ)*(b-a) := by dsimp [ρ]; field_simp; ring
    calc
      _ ≤ 1+(b-a)/(ρ/4) := hblocks'
      _ = 1+128*(N:ℝ)*(b-a) := congrArg (1+·) he
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN₂ (by norm_num : (0:ℝ) ≤ 128)) (sub_nonneg.mpr hab)) 1
  have hdegree'' : (degree:ℝ)+1 ≤ 2+(Real.log M+3*Real.log P)/Real.log 2 := by
    change (degree:ℝ) ≤ 1+(Real.log M+3*Real.log P)/Real.log 2 at hdegree'
    linarith
  refine hresult.trans ?_
  have ht := mul_le_mul hblocks'' hdegree'' (by positivity) (by positivity)
  have hcoef : 0 ≤ 36*K*Real.exp 1 := by positivity
  have hh := add_le_add (mul_le_mul_of_nonneg_left ht hcoef)
    (le_refl (K*Real.exp 1*(10*L+2*R)*(b-a)))
  simpa only [M,R,P,mul_assoc] using hh

end KAM.III.History







