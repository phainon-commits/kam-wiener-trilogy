import KAM.Supplement.AngleRotationBase
import KAM.Supplement.ExtendNear
import KAM.III.FineRanges
import KAM.III.VariationPhysical
import KAM.III.VariationTheorem
import KAM.III.FineVariation
import KAM.III.FineActual
import KAM.III.FineTheorem

/-! Fine geometry, variation and physical slope bounds. -/
noncomputable section
namespace KAM.III
open Set

theorem fine_geometry_of_cellR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {δ ψ₁ ψ₂ : ℝ} (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2) :
    FineGeometry (h.P (j+1)) (h.U (j+1)) (z.mu/100000) δ ψ₁ ψ₂ := by
  have h₁ := Slow.half_scaleR h (j+1)
  rw [show (1/2:ℝ) = 0.5 by norm_num] at h₁
  exact ⟨Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _),h₁.2,h₁.1,
    (fine_ranges hz).1.1,(fine_ranges hz).1.2,hδ.1,hδ.2,hleft,hright⟩

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

private theorem chord_diff_boundR {f g : ℝ → ℝ} {d C : ℝ}
    (hd : 0 < d) (h : ∀ x, |f x-g x| ≤ C) (x : ℝ) :
    |(f (x+d)-f x)/d-(g (x+d)-g x)/d| ≤ 2*C/d := by
  rw [show (f (x+d)-f x)/d-(g (x+d)-g x)/d =
    ((f (x+d)-g (x+d))-(f x-g x))/d by ring,
    abs_div,abs_of_pos hd,two_mul]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (h _) (h _))) hd.le

theorem paper_variation_quantitativeR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1) (hN₀ : 0 < N)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {a b δ η c K L : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hη : 0 < η) (hc : 0 < c)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hsmall : δ*(10*η/c) ≤ 1/2)
    (B : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    (hAlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |physicalSlope (axisPrefix ω f H) x-physicalSlope (axisPrefix ω f H) y| ≤ L*|x-y|)
    (degree blocks : ℕ)
    (hblocks : b-a ≤ (blocks:ℝ)*(((1/32:ℝ)/N)/4))
    (hval : 2*(logTailConstant slowInverseConstant * R^(3-r)*‖f‖)/δ +
      (1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η/c)
    (hder : 2*(logTailConstant slowInverseConstant * R^(4-r)*‖f‖)/δ +
      (4/((1/32:ℝ)/N))*(1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η*R/c)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      (36*K*Real.exp 1)*((blocks:ℝ)*(degree+1)) +
        (K*Real.exp 1)*(10*L+2*R)*(b-a) := by
  let ρ := (1/32:ℝ)/N
  let v := axisPrefix ω f N
  let U := axisPrefix ω f H
  let A := physicalSlope U
  let G := chordSeries v δ B
  let q := fun x => chordLog U δ x-B
  let q' := fun x => chordCurvature U δ x
  let T := 9*η/c
  let E₀ := 2*(logTailConstant slowInverseConstant*R^(3-r)*‖f‖)/δ
  let E₁ := 2*(logTailConstant slowInverseConstant*R^(4-r)*‖f‖)/δ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hH₀ := hN₀.trans_le hNH
  have hρ' : 0 < (1/32:ℝ)/H := by positivity
  have hR0 : 0 ≤ R := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR
  have hz := (finite_prefix hReg hw le_rfl hN₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl N) f)).1
  have hU := (finite_prefix hReg hw le_rfl hH₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl H) f)).1
  have hr : RealSeq v := (Jet.unpack_real _ _).2
  obtain ⟨hG,hGsize,hGval⟩ := chordSeries_spec hρ.le hz.deriv hz.small hr δ B
  rw [abs_of_pos hδ] at hGsize
  have hGval' (x : ℝ) : eval G x = ((chordLog v δ x-B:ℝ):ℂ) := hGval x
  have hAmin (x : ℝ) (_ : x ∈ Icc a b) : 1/2 ≤ A x := physicalSlope_ge hU hρ'.le x
  have hAmax (x : ℝ) (hx : x ∈ Icc a b) : |A x| ≤ 2 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (hAmin x hx))]
    have hb' := (Complex.abs_re_le_norm _).trans
      ((hU.deriv.eval_bound (z := (x:ℂ)) (by simpa using hρ'.le)).trans hU.small)
    change |(eval (D U) x).re| ≤ 1/16 at hb'
    change 1+(eval (D U) x).re ≤ 2
    linarith [(abs_le.mp hb').2]
  have hq (x : ℝ) (_ : x ∈ Icc a b) : HasDerivAt q (q' x) x :=
    (chordLog_hasDeriv hU hρ' δ x).sub_const B
  have hv (x : ℝ) (_ : x ∈ Icc a b) : |q x-(eval G x).re| ≤ E₀ := by
    rw [hGval',Complex.ofReal_re]
    dsimp [q]
    rw [sub_sub_sub_cancel_right]
    exact chord_diff_boundR hδ (fun y => (paper_log_tailR h hReg j hR hN hH hNH hf y).1) x
  have hv' (x : ℝ) (_ : x ∈ Icc a b) : |q' x-(eval (D G) x).re| ≤ E₁ := by
    have hs := (hG.hasDeriv (z := (x:ℂ)) (by simpa using hρ)).comp_ofReal
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hs
    have hh : HasDerivAt (fun y : ℝ => (eval G y).re) (chordCurvature v δ x) x := by
      have he : (fun y : ℝ => (eval G y).re) = fun y => chordLog v δ y - B :=
        funext (fun y => by rw [hGval',Complex.ofReal_re])
      rw [he]
      exact (chordLog_hasDeriv hz hρ δ x).sub_const B
    have heq : (eval (D G) x).re = chordCurvature v δ x := hd.unique hh
    rw [heq]
    exact chord_diff_boundR hδ (fun y => (paper_log_tailR h hReg j hR hN hH hNH hf y).2) x
  let E := E₀+(1/2:ℝ)^degree*size ρ G
  let Ke := E₁+(4/ρ)*(1/2:ℝ)^degree*size ρ G
  have hE : 0 ≤ E := by dsimp [E,E₀,logTailConstant]; have := size_nonneg ρ G; positivity
  have hEv : E ≤ η/c := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hGsize (by positivity)) _).trans hval
  have hKe : Ke ≤ η*R/c := by
    have h := mul_le_mul_of_nonneg_left hGsize
      (show 0 ≤ (4/ρ)*(1/2:ℝ)^degree by positivity)
    exact (add_le_add_right h E₁).trans hder
  have hlow : 8*η ≤ c*(T-E) := by
    have h := (le_div_iff₀ hc).mp hEv
    have h' : c*T = 9*η := by dsimp [T]; field_simp
    rw [mul_sub,h']
    linarith
  have hM : T+E ≤ 10*η/c := (add_le_add_right hEv T).trans_eq (by dsimp [T]; ring)
  have hδM : δ*(T+E) ≤ 1/2 := (mul_le_mul_of_nonneg_left hM hδ.le).trans hsmall
  have hzero := fineMask_zero hc hδ hη hE hAmin hlow hδM hχ
  have hlip x hx y hy v z hv hz :=
    fineMask_lip hc hδ hη (show 0 ≤ T+E by dsimp [T]; positivity)
      (hδM.trans (by norm_num)) hK hL hAmax hAlip hχlip x hx y hy v z hv hz
  have hresult := analytic_cutoff_variation (n := n) hρ hG hab (show 0 ≤ T by dsimp [T]; positivity)
    (by positivity) (by positivity) (show 0 ≤ E₁ by dsimp [E₁,logTailConstant]; positivity)
    hq hv hv' degree blocks hblocks hzero hlip hum hus
  have hKx : K*c/η*L*Real.exp 1*(T+E) ≤ 10*K*Real.exp 1*L :=
    (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by field_simp)
  have hKq : K*c/η*2*Real.exp 1*Ke ≤ 2*K*Real.exp 1*R :=
    (mul_le_mul_of_nonneg_left hKe (by positivity)).trans_eq (by field_simp)
  refine hresult.trans ?_
  have hb' := mul_le_mul_of_nonneg_right (add_le_add hKx hKq) (sub_nonneg.mpr hab)
  have heq : (blocks:ℝ)*((2*(K*c/η*2*Real.exp 1)*T)*(degree+1)) =
      (36*K*Real.exp 1)*((blocks:ℝ)*(degree+1)) := by dsimp [T]; field_simp; ring
  rw [heq]
  exact (add_le_add_right hb' _).trans_eq (by ring)

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton
open Wiener (X)
open Set

theorem paper_variationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {β μ : ℝ}
    (hβ : β ≤ 2) (hμ : 0 ≤ μ)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {a b δ c K L d cMax B₀ B : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hc : 0 < c) (hcM : c ≤ cMax) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hB₀ : 0 ≤ B₀)
    (hδ : d*(h.P (j+1):ℝ)^(μ-0.5) ≤ δ)
    (hsmall : δ*(10*(h.P (j+1):ℝ)^(-β)/c) ≤ 1/2)
    (ht₀ : 4*(logTailConstant slowInverseConstant*‖f‖)*cMax ≤ d)
    (hB : |B| ≤ B₀*(h.P (j+1):ℝ))
    (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    (hAlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |physicalSlope (axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊) x-
       physicalSlope (axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊) y| ≤ L*|x-y|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    let P : ℝ := h.P (j+1)
    let R := P^cutoffExponent β μ
    let H := ⌊P^(0.49999:ℝ)⌋₊
    let η := P^(-β)
    let M := max 1 (256*cMax*(2/d+B₀))
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      (36*K*Real.exp 1)*(1+128*R*(b-a)) * (2+(Real.log M+3*Real.log P)/Real.log 2) +
        (K*Real.exp 1)*(10*L+2*R)*(b-a) := by
  dsimp only
  let P : ℝ := h.P (j+1)
  let R := P^cutoffExponent β μ
  let η := P^(-β)
  let N := ⌊R⌋₊
  let H := ⌊P^(0.49999:ℝ)⌋₊
  let ρ := (1/32:ℝ)/N
  let M := max 1 (256*cMax*(2/d+B₀))
  let A := logTailConstant slowInverseConstant*‖f‖
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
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
  have hresult := paper_variation_quantitativeR (n := n) h hReg j hR hN₁ hN₀ hH hNH hf hab hδ' hη hc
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

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip
open Wiener (X)
open Set

theorem fine_slope_lipR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    {s : ℝ} (hs : 0.27 ≤ s) (x y : ℝ) :
    let p : ℝ := h.P (j+1)
    let u := axisPrefix ω f ⌊p^(0.49999:ℝ)⌋₊
    |physicalSlope u x - physicalSlope u y| ≤ Slow.constant 2 * p^s * |x-y| := by
  let p : ℝ := h.P (j+1)
  let n := ⌊High.H p⌋₊
  let u := axisPrefix ω f n
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hn : 0 < n := (High.natural_split hp).1
  have hn' : (n:ℝ) ≤ p^(0.49999:ℝ) := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hp) _)
  have hsol := Relative.prefix_solutionR hReg hw hf hn
  have hmem : Mem 0 (D u) := (hsol.deriv.restrict (by positivity : (0:ℝ) ≤ (1/32:ℝ)/n)).1
  have hh := Slow.slow_momentR h hReg j hf hn'
    (show Slow.budgetR ((2:ℕ):ℝ) 0.0484 by rw [Nat.cast_ofNat]; exact Slow.budget_twoR)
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

theorem fine_variationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {β μ ε : ℝ} (he : 0 < ε)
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
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hR : 0 < R := Real.rpow_pos_of_pos hp' _
  have hL : 0 ≤ Slow.constant 2 * R := mul_nonneg (Slow.constant_pos 2).le hR.le
  have hh := paper_variationR (n := n) h hReg j hβ hμ hlo hhi hf hab hd hc hcM hK hL hB₀ hδ hsmall ht₀
    hB χ hχ hχlip (fun x _ y _ => fine_slope_lipR h hReg j hf ht hlo x y) hum hus
  exact hh.trans (variation_absorb hK (le_max_left _ _) hp hR.le (sub_nonneg.mpr hab) he)

end KAM.III

namespace KAM.III
open I I.Strip Wiener Set

theorem physical_variationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {β μ ε δ ψ₁ ψ₂ w : ℝ} (he : 0 < ε)
    (g : FineGeometry (h.P (j+1)) (h.U (j+1)) μ δ ψ₁ ψ₂)
    (hb : β ∈ Icc (0:ℝ) 2)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    (hw₁ : 1 ≤ w) (hbig : 320*w ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) (θ : ℝ) :
    let p : ℝ := h.P (j+1)
    let H := ⌊p^(0.49999:ℝ)⌋₊
    partitionVariation (fun x => physicalMask χ (axisPrefix ω f H) p (h.U (j+1)) μ β δ ψ₁ ψ₂ w (x+θ)) n u ≤
      variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * p^ε *
        (1+p^cutoffExponent β μ*(b-a)) := by
  let p : ℝ := h.P (j+1)
  let U : ℝ := h.U (j+1)
  let H := ⌊p^(0.49999:ℝ)⌋₊
  let c := U*δ/p^μ*ψ₁ / w
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  have ht' := zero_lt_one.trans_le hw₁
  have hc : 0 < c := div_pos (lt_of_lt_of_le (by norm_num) g.factor.1) ht'
  have hc' : c ≤ 4 := (div_le_iff₀ ht').mpr (by
    exact g.factor.2.trans (le_mul_of_one_le_right (by norm_num) hw₁))
  have hδ := g.shift_pos
  have hψ₁ : 0 < ψ₁ := lt_of_lt_of_le (by norm_num) g.left.1
  have hψ₂ : 0 < ψ₂ := lt_of_lt_of_le (by norm_num) g.right.1
  have hH : 0 < H := (High.natural_split g.p_ge).1
  have hsol := Relative.prefix_solutionR reg hw hf hH
  have hident (x : ℝ) : physicalMask χ (axisPrefix ω f H) p U μ β δ ψ₁ ψ₂ w x =
      fineMask χ (physicalSlope (axisPrefix ω f H)) c δ (p^(-β)) x
        (chordLog (axisPrefix ω f H) δ x-B) := by
    have ha := exact_fine_mask_argument hsol (by positivity) hδ hψ₁ hψ₂ (U := U)
      (ν := p^μ) (η := p^(-β)) x
    unfold physicalMask fineMask
    congr 1
    unfold c
    have hb' := congrArg (fun z : ℝ => z/w) ha.symm
    unfold B axisPrefix
    unfold Relative.prefixLift at hb'
    convert hb' using 1 <;> ring
  let z (i : ℕ) := u i+θ
  have hz : Monotone z := fun _ _ hij => add_le_add_left (hum hij) θ
  have hz' (i) : z i ∈ Icc (a+θ) (b+θ) :=
    ⟨add_le_add_left (hus i).1 θ,add_le_add_left (hus i).2 θ⟩
  have hr := fine_variationR (n := n) h reg j he hb.2 g.μ_lo hlo hhi hf ht
    (add_le_add_left hab θ) (by norm_num : (0:ℝ) < 1/2) hc hc' hK
    (by norm_num : (0:ℝ) ≤ 4) g.shift.1 (g.small_shift hb.1 hw₁ hbig) (by linarith)
    g.chord_offset χ hχ hχlip hz hz'
  dsimp only at hr ⊢
  rw [add_sub_add_right_eq_sub] at hr
  change partitionVariation (fun x => physicalMask χ (axisPrefix ω f H) p U μ β δ ψ₁ ψ₂ w (x+θ))
    n u ≤ _
  simp_rw [hident]
  exact hr

end KAM.III

namespace KAM.III
open I Wiener Set

theorem lem_paper_variationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {ε δ ψ₁ ψ₂ w : ℝ} (he : 0 < ε)
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hw₁ : 1 ≤ w) (hbig : 320*w ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) (θ : ℝ) :
    let p : ℝ := h.P (j+1)
    let H := ⌊p^(0.49999:ℝ)⌋₊
    let R := p^cutoffExponent (z.beta/100000) (z.mu/100000)
    let F := fun x => physicalMask χ (axisPrefix ω f H) p (h.U (j+1)) (z.mu/100000)
      (z.beta/100000) δ ψ₁ ψ₂ w (x+θ)
    let B := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * p^ε * (1+R*(b-a))
    totalOn F a b ≤ B ∧
    (∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation F n u ≤ B) ∧
    (∀ (n : ℕ) (x s : ℝ), 0 ≤ s → a ≤ x → x+n*s ≤ b →
        partitionVariation F n (fun i => x+i*s) ≤ B) := by
  have g := fine_geometry_of_cellR h j hz hδ hleft hright
  obtain ⟨_,hb,hl,hh⟩ := fine_ranges hz
  have hv (n : ℕ) (u : ℕ → ℝ) (hm : Monotone u) (hi : ∀ i, u i ∈ Icc a b) :=
    physical_variationR (n := n) h reg j he g hb hl hh hw₁ hbig hf ht ht₀ hab hK χ hχ hχlip hm hi θ
  exact ⟨totalOn_le hab hv,hv,fun _ _ _ hs ha hb => grid_variation _ hv hs ha hb⟩

end KAM.III
