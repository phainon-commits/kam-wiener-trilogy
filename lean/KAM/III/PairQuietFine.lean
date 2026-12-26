import KAM.III.PairQuietVariation
import KAM.III.PairQuietSignedReturns
import KAM.III.PairQuietSignedChord
import KAM.III.PairQuietSignedProxy
import KAM.III.SignedFinePhysical

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial
theorem quiet_slope_lip {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    {s : ℝ} (hs : 0.27 ≤ s) (x y : ℝ) :
    let p : ℝ := (blocks j).P.curr
    let u := axisPrefix ω f ⌊p^(0.49999:ℝ)⌋₊
    |physicalSlope u x - physicalSlope u y| ≤ Slow.constant 2 * p^s * |x-y| := by
  let p : ℝ := (blocks j).P.curr
  let n := ⌊High.H p⌋₊
  let u := axisPrefix ω f n
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hn : 0 < n := (High.natural_split hp).1
  have hn' : (n:ℝ) ≤ p^(0.49999:ℝ) := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hp) _)
  have hsol := Relative.prefix_solution hReg hw hf hn
  have hmem : Strip.Mem 0 (D u) := (hsol.deriv.restrict (by positivity : (0:ℝ) ≤ (1/32:ℝ)/n)).1
  have hh := h.quiet_moment j hquiet hReg hf hn'
    (show Slow.budget ((2:ℕ):ℝ) 0.0484 by rw [Nat.cast_ofNat]; exact Slow.budget_two) (.inr (by norm_num))
  obtain ⟨hm,hl⟩ := hh.1.restrict (Relative.width_pos hn).le
  have hm' : Strip.Mem 0 (D (D u)) := hm
  have hb : Strip.size 0 (D (D u)) ≤ Slow.constant 2 * p^s := by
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

theorem quiet_fine_variation {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {β μ ε : ℝ} (he : 0 < ε)
    (hβ : β ≤ 2) (hμ : 0 ≤ μ)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (ht : ‖f‖ ≤ 1)
    {a b δ c K d cMax B₀ B : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hc : 0 < c) (hcM : c ≤ cMax) (hK : 0 ≤ K)
    (hB₀ : 0 ≤ B₀)
    (hδ : d*((blocks j).P.curr:ℝ)^(μ-0.5) ≤ δ)
    (hsmall : δ*(10*((blocks j).P.curr:ℝ)^(-β)/c) ≤ 1/2)
    (ht₀ : 4*(logTailConstant slowInverseConstant*‖f‖)*cMax ≤ d)
    (hB : |B| ≤ B₀*((blocks j).P.curr:ℝ))
    (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    let P : ℝ := (blocks j).P.curr
    let R := P^cutoffExponent β μ
    let H := ⌊P^(0.49999:ℝ)⌋₊
    let η := P^(-β)
    let M := max 1 (256*cMax*(2/d+B₀))
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      variationBound K M ε * P^ε * (1+R*(b-a)) := by
  let P : ℝ := (blocks j).P.curr
  let R := P^cutoffExponent β μ
  have hp : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hR : 0 < R := Real.rpow_pos_of_pos hp' _
  have hL : 0 ≤ Slow.constant 2 * R := mul_nonneg (Slow.constant_pos 2).le hR.le
  have hh := quiet_variation (n := n) h hReg j hquiet hβ hμ hlo hhi hf hab hd hc hcM hK hL hB₀ hδ hsmall ht₀
    hB χ hχ hχlip (fun x _ y _ => quiet_slope_lip h hReg j hquiet hf ht hlo x y) hum hus
  exact hh.trans (variation_absorb hK (le_max_left _ _) hp hR.le (sub_nonneg.mpr hab) he)

theorem quiet_physical_variation {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {β μ ε δ ψ₁ ψ₂ w : ℝ} (he : 0 < ε)
    (g : FineGeometry ((blocks j).P.curr) ((blocks j).U.curr) μ δ ψ₁ ψ₂)
    (hb : β ∈ Icc (0:ℝ) 2)
    (hlo : 0.27 ≤ cutoffExponent β μ) (hhi : cutoffExponent β μ ≤ 0.47)
    (hw₁ : 1 ≤ w) (hbig : 320*w ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) (θ : ℝ) :
    let p : ℝ := (blocks j).P.curr
    let H := ⌊p^(0.49999:ℝ)⌋₊
    partitionVariation (fun x => physicalMask χ (axisPrefix ω f H) p ((blocks j).U.curr) μ β δ ψ₁ ψ₂ w (x+θ)) n u ≤
      variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * p^ε *
        (1+p^cutoffExponent β μ*(b-a)) := by
  let p : ℝ := (blocks j).P.curr
  let U : ℝ := (blocks j).U.curr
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
  have hsol := Relative.prefix_solution reg hw hf hH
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
  have hr := quiet_fine_variation (n := n) h reg j hquiet he hb.2 g.μ_lo hlo hhi hf ht
    (add_le_add_left hab θ) (by norm_num : (0:ℝ) < 1/2) hc hc' hK
    (by norm_num : (0:ℝ) ≤ 4) g.shift.1 (g.small_shift hb.1 hw₁ hbig) (by linarith)
    g.chord_offset χ hχ hχlip hz hz'
  dsimp only at hr ⊢
  rw [add_sub_add_right_eq_sub] at hr
  change partitionVariation (fun x => physicalMask χ (axisPrefix ω f H) p U μ β δ ψ₁ ψ₂ w (x+θ))
    n u ≤ _
  simp_rw [hident]
  exact hr

theorem quiet_geometry_of_cell {ω : ℝ} {hw : Irrational ω} (_h : Realization hw)
    (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {δ ψ₁ ψ₂ : ℝ} (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2) :
    FineGeometry ((blocks j).P.curr) ((blocks j).U.curr) (z.mu/100000) δ ψ₁ ψ₂ := by
  have hP : 0 < ((blocks j).P.curr:ℝ) := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hU : (0:ℝ) ≤ (blocks j).U.curr := Nat.cast_nonneg _
  have hLo : ((blocks j).U.curr:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.5:ℝ) := by
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hU hP.le).mpr (blocks j).P_ge_square
  have hHi : ((blocks j).P.curr:ℝ)^(0.5:ℝ) ≤ 2*((blocks j).U.curr:ℝ) := by
    simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale
  exact ⟨Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2),hHi,hLo,
    (fine_ranges hz).1.1,(fine_ranges hz).1.2,hδ.1,hδ.2,hleft,hright⟩

theorem quiet_fine_ordered {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {z : Ledger.Point} (hz : Ledger.Domain z)
    {ε δ ψ₁ ψ₂ w : ℝ} (he : 0 < ε)
    (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hw₁ : 1 ≤ w) (hbig : 320*w ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) (θ : ℝ) :
    let p : ℝ := (blocks j).P.curr
    let H := ⌊p^(0.49999:ℝ)⌋₊
    let R := p^cutoffExponent (z.beta/100000) (z.mu/100000)
    let F := fun x => physicalMask χ (axisPrefix ω f H) p ((blocks j).U.curr) (z.mu/100000)
      (z.beta/100000) δ ψ₁ ψ₂ w (x+θ)
    let B := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * p^ε * (1+R*(b-a))
    totalOn F a b ≤ B ∧
    (∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation F n u ≤ B) ∧
    (∀ (n : ℕ) (x s : ℝ), 0 ≤ s → a ≤ x → x+n*s ≤ b →
        partitionVariation F n (fun i => x+i*s) ≤ B) := by
  have g := quiet_geometry_of_cell h j hz hδ hleft hright
  obtain ⟨_,hb,hl,hh⟩ := fine_ranges hz
  have hv (n : ℕ) (u : ℕ → ℝ) (hm : Monotone u) (hi : ∀ i, u i ∈ Icc a b) :=
    quiet_physical_variation (n := n) h reg j hquiet he g hb hl hh hw₁ hbig hf ht ht₀ hab hK χ hχ hχlip hm hi θ
  exact ⟨totalOn_le hab hv,hv,fun _ _ _ hs ha hb => grid_variation _ hv hs ha hb⟩

end KAM.III.History
