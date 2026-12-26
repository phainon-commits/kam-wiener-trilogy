import KAM.III.FineRanges

/-! Fine cutoffs in every admissible parameter cell. -/
noncomputable section
namespace KAM.III
open I Wiener Set

theorem lem_paper_variation {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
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
  have g := fine_geometry_of_cell h j hz hδ hleft hright
  obtain ⟨_,hb,hl,hh⟩ := fine_ranges hz
  have hv (n : ℕ) (u : ℕ → ℝ) (hm : Monotone u) (hi : ∀ i, u i ∈ Icc a b) :=
    physical_variation (n := n) h reg j he g hb hl hh hw₁ hbig hf ht ht₀ hab hK χ hχ hχlip hm hi θ
  exact ⟨totalOn_le hab hv,hv,fun _ _ _ hs ha hb => grid_variation _ hv hs ha hb⟩

theorem product_variation {a b J K : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ∀ x, |F x| ≤ 1) (hG : ∀ x, |G x| ≤ 1)
    (hf : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation F n u ≤ J)
    (hg : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation G n u ≤ K) :
    totalOn (fun x => F x*G x) a b ≤ J+K ∧
      ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) →
        partitionVariation (fun x => F x*G x) n u ≤ J+K := by
  suffices h : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) →
      partitionVariation (fun x => F x*G x) n u ≤ J+K from ⟨totalOn_le hab h,h⟩
  intro n u hu hi
  exact (partitionVariation_mul (f := F) (g := G) (u := u) (n := n)
    (fun i => hF (u i)) (fun i => hG (u i))).trans (by
      rw [one_mul,one_mul]
      exact add_le_add (hf n u hu hi) (hg n u hu hi))

end KAM.III
