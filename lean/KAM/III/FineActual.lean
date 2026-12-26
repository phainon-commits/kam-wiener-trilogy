import KAM.III.FineGeometry

/-! The actual two-endpoint weight, including all fixed widenings and
translations. The ordered sequence may be any cell grid or subgrid. -/
noncomputable section
namespace KAM.III
open I I.Strip Wiener Set

def physicalMask (χ : ℝ → ℝ) (u : Strip.Seq) (p U μ β δ ψ₁ ψ₂ w x : ℝ) :=
  χ ((U/p^μ)*(physicalSlope u (x+δ)*ψ₂-physicalSlope u x*ψ₁)/(w*p^(-β)))

theorem physical_variation {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {β μ ε δ ψ₁ ψ₂ w : ℝ} (he : 0 < ε)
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
  have hr := fine_variation (n := n) h reg j he hb.2 g.μ_lo hlo hhi hf ht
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
