import KAM.II.ResidueSum
import KAM.II.TransferData

/-! The uniform periodic majorant used for the two inversions. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s : ℝ} {N L : ℕ} (w : Window ω N)

def residueConstant : ℝ := 4 + 4*Real.pi + Real.pi^2*spacingConstant

theorem residueConstant_pos : 0 < residueConstant := by
  have := spacingConstant_pos
  unfold residueConstant
  positivity

theorem residueCost (_h : Assumptions ω τ γ r s) (hr : w.InRange (r-s) L) :
    ∃ D, ResidueCost ω w.P w.Q L residueConstant D := by
  have hc := spacingConstant_pos
  refine ⟨w.profile L,?_,?_,fun _ hi => hr.cover hi,?_,?_,?_⟩
  · intro i
    unfold profile
    split
    · positivity
    exact mul_nonneg Real.pi_pos.le (inv_nonneg.mpr (norm_nonneg _))
  · intro i
    simp only [profile,Int.emod_emod]
  · have hp : (w.P:ℝ) ≤ (w.P:ℝ)*w.Q/L := by
      rw [le_div_iff₀ hr.pos]
      have ht : L ≤ w.Q := by have := hr.hi;omega
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) w.Ppos.le
    apply (w.profile_total L).trans
    unfold residueConstant
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (sq_nonneg _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.Ppos.le hp 2)
      (by positivity))
  · exact (w.profile_other L).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 4+4*Real.pi)) (sq_nonneg _))
  · intro i hi hd
    apply (hr.central_lower hi hd).trans
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right (by positivity))

end KAM.II.Window
