import KAM.II.RenamePrefix
import KAM.II.RenameWave

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

theorem prefixSingleFactor_dyadic {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (j : ℕ) :
    prefixSingleFactor b (c*(1/2:ℝ)^j) ≤
      prefixSingleFactor b c * ((2:ℝ)^(b/2))^j := by
  unfold prefixSingleFactor
  rw [mul_assoc,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    mul_comm (b/2),Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (blockFactor_pos hb zero_lt_one).le
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have hl : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have he : 2/(c*(1/2:ℝ)^j)=(2/c)*(2:ℝ)^j := by
    rw [one_div,inv_pow,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [he,add_mul,one_mul,Real.rpow_natCast]
  exact add_le_add hl le_rfl

theorem prefix_step_costs {ω L M b c ρ : ℝ} (hm : PrefixMajorant ω L M b)
    (hω : Irrational ω) (hL : 1 ≤ L) (hM : 0 < M) (hb : 0 ≤ b) (hc : 0 < c)
    (j : ℕ) (hρ₀ : 2*(c*(1/2:ℝ)^j/L) < ρ) (hρ₁ : ρ ≤ 1) :
    Costs ω ρ (c*(1/2:ℝ)^j/L) ((prefixSingleFactor b c * M)*((2:ℝ)^(b/2))^j) := by
  let c' := c*(1/2:ℝ)^j
  have hc' : 0 < c' := by dsimp [c']; positivity
  have h : SingleCost ω (c'/L) (prefixSingleFactor b c' * M) := hm.singleCost hω hL hM hb hc'
  have hC := costs_of_single (div_pos hc' (zero_lt_one.trans_le hL)) hρ₀ hρ₁
    (mul_nonneg (prefixSingleFactor_pos hb hc').le hM.le) h
  have hB : prefixSingleFactor b c' * M ≤ (prefixSingleFactor b c * M)*((2:ℝ)^(b/2))^j := by
    simpa only [mul_right_comm] using (mul_le_mul_of_nonneg_right (prefixSingleFactor_dyadic hb hc j) hM.le)
  refine ⟨hC.nonneg.trans hB, ?_, ?_⟩
  · intro f A hf hA
    have hρp : 0 < ρ := (mul_pos (by norm_num) (div_pos hc' (zero_lt_one.trans_le hL))).trans hρ₀
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa using hρp))
    exact (hC.first hf hA).trans (mul_le_mul_of_nonneg_right hB hA0)
  · intro f hf
    exact (hC.second hf).trans (mul_le_mul_of_nonneg_right hB (size_nonneg _ _))

/-- Bounds the actual wave selected in the analytic correction trace,
not only the final recentered displacement. -/
theorem trace_wave_bound {ω r s e τ γ J : ℝ} {F u U : Strip.Seq}
    (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : dioph ω τ γ)
    (hF : Force F) (h : Approx ω (inputWidth r s) e F u)
    (hJ : Costs ω (inputWidth r s) s J) (ht : Trace ω r s F u U) :
    ∃ w, FluxData ω (Width r s+s+s+s) F u w ∧ InverseData r s u w U ∧
      Mem (Width r s+s+s) w ∧ size (Width r s+s+s) w ≤ 20*J^2*e := by
  obtain ⟨w,hflux,hinv⟩ := ht
  obtain ⟨b,hb,hb2,hbI,hb0,hw⟩ := hflux
  let R := Width r s+s+s
  let ρ := inputWidth r s
  have hR : 0 ≤ R := by dsimp [R,Width]; linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; rw [inputWidth_eq]; linarith
  have hRρ : R+s+s=ρ := rfl
  have hRb : R+s≤ρ := by rw [← hRρ]; linarith
  let g := source ω F u
  have hg : Mem ρ g := mem_source hρ h.mem h.deriv hF ω
  have hzs := hg.solve_minus hs hτ hγ hd
  have hz : Mem (R+s) (solveMinus ω g) := by
    have he : ρ-s=R+s := by rw [← hRρ]; ring
    simpa only [he] using hzs.1
  have ha := mem_slope (h.deriv.restrict hRb).1
  have hJMem : Mem (R+s) (jacobi ω u) := (ha.product (ha.translate_bound ω).1 (by linarith)).1
  obtain ⟨y,d,hy,hyB,hyE,_,_⟩ := obstruction (by linarith : 0 ≤ R+s) hJMem hb hbI hb2 hb0 hz
  have hwE : w=solvePlus ω y := by rw [hyE]; exact hw
  have hsy := hy.solve_plus hs hτ hγ hd
  have hwM : Mem R w := by rw [hwE]; simpa only [add_sub_cancel_right] using hsy.1
  have hJz := hJ.first hg (h.source_bound hF)
  change size (ρ-s) (solveMinus ω g) ≤ _ at hJz
  have hJz' : size (R+s) (solveMinus ω g) ≤ J*(2*e) := by
    have he : ρ-s=R+s := by rw [← hRρ]; ring
    simpa only [he] using hJz
  have hY : Mem (ρ-s) y := by
    have he : ρ-s=R+s := by rw [← hRρ]; ring
    simpa only [he] using hy
  have hJw := hJ.second hY
  change size (ρ-s-s) (solvePlus ω y) ≤ J*size (ρ-s) y at hJw
  have hJw' : size R w ≤ J*size (R+s) y := by
    have h1 : ρ-s=R+s := by rw [← hRρ]; ring
    simpa only [h1,add_sub_cancel_right,hwE] using hJw
  refine ⟨w,⟨b,hb,hb2,hbI,hb0,hw⟩,hinv,hwM,hJw'.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (hyB.trans (mul_le_mul_of_nonneg_left hJz' (by norm_num))) hJ.nonneg).trans_eq (by ring)

end KAM.II
