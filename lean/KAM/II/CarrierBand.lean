import KAM.II.Base

/-! Normalized positive band of a single hidden Fourier pair. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def centralBand (L : ℕ) := Finset.Icc ((L+1)/2) (3*L/2)

def centralWeight (ω r s : ℝ) (N L i : ℕ) :=
  ((i:ℝ)/L)^s*((chord ω i)⁻¹)^2/(rho ω (r-s) N*(L:ℝ)^(r-s))

def centralValue (ω r s : ℝ) (N L : ℕ) (f : Strip.Seq) :=
  ∑ i ∈ centralBand L, centralWeight ω r s N L i * ‖f i‖

theorem centralBand_iff {i L : ℕ} : i ∈ centralBand L ↔ L ≤ 2*i ∧ 2*i ≤ 3*L := by
  rw [centralBand,Finset.mem_Icc]
  omega

theorem central_real {i L : ℕ} : i ∈ centralBand L ↔ |(i:ℝ)-L| ≤ (L:ℝ)/2 := by
  rw [centralBand_iff,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ : (L:ℝ) ≤ 2*i := by exact_mod_cast h₁
    have h₄ : 2*(i:ℝ) ≤ 3*L := by exact_mod_cast h₂
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    have h₃ : (L:ℝ) ≤ 2*i := by linarith
    have h₄ : 2*(i:ℝ) ≤ 3*L := by linarith
    exact ⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩

end KAM.II
