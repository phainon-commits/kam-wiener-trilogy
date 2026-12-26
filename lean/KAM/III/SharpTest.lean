import KAM.III.SharpType

/-! Finite nonsigned Fourier tests. No summation over modes outside the actual support is needed. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def Bound (a : ℤ → ℝ) (v : Strip.Seq) (b : ℝ) : Prop :=
  ∀ s : Finset ℤ, ∑ i ∈ s, a i * ‖v i‖ ≤ b

variable {a : ℤ → ℝ} {v w : Strip.Seq} {b₁ b₂ : ℝ}

theorem Bound.nonneg (h : Bound a v b₁) : 0 ≤ b₁ := by simpa using h ∅

theorem Bound.mono (h : Bound a v b₁) (hb : b₁ ≤ b₂) : Bound a v b₂ :=
  fun s => (h s).trans hb

theorem Bound.plus (h : Bound a v b₁) (g : Bound a w b₂) (ha : ∀ i, 0 ≤ a i) :
    Bound a (v+w) (b₁+b₂) := by
  intro s
  refine le_trans ?_ (add_le_add (h s) (g s))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (ha _)

theorem Bound.unit (h : Bound (fun _ => 1) v b₁) : Mem 0 v ∧ size 0 v ≤ b₁ := by
  have hh (s : Finset ℤ) : ∑ i ∈ s, mass 0 v i ≤ b₁ := by
    simpa only [mass,weight_real] using h s
  have hs := summable_of_sum_le (mass_nonneg _ _) hh
  exact ⟨hs,hs.tsum_le_of_sum_le hh⟩

theorem from_strip (hr : 0 ≤ ρ) (hv : Mem ρ v) (hb : size ρ v ≤ b₁)
    (hA : 0 ≤ A) (ha : ∀ i, a i ≤ A) : Bound a v (A*b₁) := by
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((hv.summable.sum_le_tsum s (fun i _ => mass_nonneg _ _ _)).trans hb) hA)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mass,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((ha i).trans (le_mul_of_one_le_right hA (weight_ge_one hr i)))
    (norm_nonneg _)

end KAM.III.Sharp
