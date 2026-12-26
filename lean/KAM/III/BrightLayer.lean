import KAM.III.BrightWeight
import KAM.III.CellTrace

/-! A layer partition in the physical coordinate used by the rotation argument. -/
noncomputable section
namespace KAM.III.Bright
open Set MeasureTheory

def arcSet {U : ℕ} (I : Cells.Arc U) : Set ℝ := Ioc I.left I.right

def arcHalo (P : ℝ) (U : ℕ) : ℝ := 2*P^(-0.091:ℝ)*Cells.step U

def haloSet {U : ℕ} (P : ℝ) (I : Cells.Arc U) : Set ℝ :=
  Icc (I.left-arcHalo P U) (I.right+arcHalo P U)

structure Layer (P : ℝ) (U : ℕ) (T : ℝ) (g A : ℝ → ℝ) (M C : ℝ) where
  arcs : Finset (Cells.Arc U)
  regular : Cells.Weight A M
  derivative_scale : M ≤ P^(0.519:ℝ)
  count : (arcs.card:ℝ) ≤ C*P^(0.00193:ℝ)
  length : ∀ I ∈ arcs, I.right-I.left ≤ P^(-0.00193:ℝ)*Cells.step U
  disjoint : ∀ I ∈ arcs, ∀ J ∈ arcs, I ≠ J → Disjoint (arcSet I) (arcSet J)
  covers : ∀ u ∈ Ioc (0:ℝ) (Cells.step U), A u ≠ 0 → ∃ I ∈ arcs, u ∈ arcSet I
  collar : ∀ I ∈ arcs, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ u ∈ haloSet P I, T ≤ σ*g u ∧ σ*g u ≤ 10*T
  variation : ∀ I ∈ arcs, (∫ u in I.left..I.right, |deriv A u|) ≤ C

theorem Layer.collar_abs {P T M C : ℝ} {U : ℕ} {g A : ℝ → ℝ}
    (layer : Layer P U T g A M C) (hT : 0 ≤ T) {I : Cells.Arc U} (hI : I ∈ layer.arcs)
    {u : ℝ} (hu : u ∈ haloSet P I) : T ≤ |g u| ∧ |g u| ≤ 10*T := by
  obtain ⟨σ,hσ,hs⟩ := layer.collar I hI
  obtain ⟨hl,hh⟩ := hs u hu
  rcases hσ with rfl|rfl
  · simp only [one_mul] at hl hh
    rw [abs_of_nonneg (hT.trans hl)]
    exact ⟨hl,hh⟩
  · simp only [neg_one_mul] at hl hh
    rw [abs_of_nonpos (neg_nonneg.mp (hT.trans hl))]
    exact ⟨hl,hh⟩

end KAM.III.Bright
