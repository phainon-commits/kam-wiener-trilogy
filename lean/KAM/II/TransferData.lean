import KAM.II.Base

/-! Input costs and projected masses for the arithmetic transfer. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

structure ResidueCost (ω : ℝ) (P Q L : ℕ) (C : ℝ) (D : ℤ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ D i
  period : ∀ i, D (i % (P:ℤ)) = D i
  cover : ∀ i : ℤ, |(i:ℝ)-L| ≤ (L:ℝ)/4 → (chord ω i)⁻¹ ≤ D i
  total : ∑ i ∈ Finset.range P, (D i)^2 ≤ C * ((P:ℝ)*Q/L)^2
  other : ∑ i ∈ Finset.range P, (if i = 0 then 0 else D i)^2 ≤ C * (P:ℝ)^2
  lower : ∀ i : ℤ, |(i:ℝ)-L| ≤ (L:ℝ)/4 → (P:ℤ) ∣ i → (P:ℝ)*Q/L ≤ C * (chord ω i)⁻¹

def projectedMass (P L : ℕ) (f : Strip.Seq) : ℝ :=
  ∑' i : ℤ, if |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (P:ℤ) ∣ i then ‖f i‖ else 0

def ResidueBound (P : ℕ) (f : Strip.Seq) (M : ℝ) : Prop :=
  ∀ b : ℤ, (∑' i : ℤ, if i % (P:ℤ) = b % (P:ℤ) then ‖f i‖ else 0) ≤ M

end KAM.II
