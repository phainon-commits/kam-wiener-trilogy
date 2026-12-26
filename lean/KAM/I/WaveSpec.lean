import KAM.I.WaveResponse
import KAM.I.Arithmetic

/-! Uniform single-band estimate used in differentiating finite prefixes. -/
namespace KAM.I.Strip

def WaveEstimate (ω A c C₁ C₂ s : ℝ) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∀ (ν L : ℝ), 1 ≤ ν → ν ≤ L → ∀ (u b G : Seq),
    Mem (c/L) u → Mem (c/L) (D u) → size (c/L) (D u) ≤ 1/16 →
    size (c/L) (D u) ≤ C₁/ν → Mem (c/L) b → size (c/L) b ≤ 2 →
    1/2 ≤ ‖b 0‖ → size (c/L) (b-unit) ≤ 6*size (c/L) (D u) →
    (∀ p : ℤ, G p ≠ 0 → L/2 ≤ |(p:ℝ)| ∧ |(p:ℝ)| ≤ L ∧
      ∀ z : ℂ, |z.im| < c/L → ‖wave p (eval u z)‖ ≤ C₂) →
    ∀ t : Finset ℤ, (∀ p, G p ≠ 0 → p ∈ t) →
    let v := JacobiResponse ω u b (compose G u)
    Wiener.Mem (Wiener.weight s) v ∧ Wiener.size (Wiener.weight s) v ≤
      W * L^(s+A) * phi ω A ν * ∑ p ∈ t, ‖G p‖

end KAM.I.Strip
