import KAM.II.EffectiveBase
import KAM.II.RealPrefix

/-! Removing the last nonzero observed coordinate costs precisely one sparse slot. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X proj)
variable {N m : ℕ} {f : X}

theorem sparse_proj (hf : proj N f = f) : Sparse N f := by
  refine ⟨Finset.Icc 1 N,by simp,?_⟩
  intro i hi hu
  apply Finset.mem_Icc.mpr
  refine ⟨hi,?_⟩
  by_contra hh
  exact hu (by rw [← hf,Wiener.proj_apply,if_neg (by omega)])

theorem Sparse.drop (hf : Sparse (m+1) f) (hne : f.val (N+1:ℕ) ≠ 0) :
    Sparse m (proj N f) := by
  obtain ⟨S,hS,h⟩ := hf
  have he := h (N+1) (Nat.succ_pos _) hne
  refine ⟨S.erase (N+1),by rw [Finset.card_erase_of_mem he];omega,?_⟩
  intro i hi hne'
  rw [Wiener.proj_apply] at hne'
  split at hne'
  · exact Finset.mem_erase.mpr ⟨by omega,h i hi hne'⟩
  · exact False.elim (hne' rfl)

theorem Sparse.pos (hf : Sparse m f) (hne : f.val (N+1:ℕ) ≠ 0) : 0 < m := by
  obtain ⟨S,hS,h⟩ := hf
  exact (Finset.card_pos.mpr ⟨_,h (N+1) (Nat.succ_pos _) hne⟩).trans_le hS

theorem lower_prefix (hf : proj (N+1) f = f) (hz : f.val (N+1:ℕ) = 0) :
    proj N f = f := by
  conv_rhs => rw [← hf]
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply,Wiener.proj_apply]
  by_cases hi : i = (↑(N+1:ℕ):ℤ)
  · rw [hi,hz];simp
  by_cases hj : i = -(↑(N+1:ℕ):ℤ)
  · rw [hj,f.property.2,hz];simp
  split_ifs <;> first | rfl | omega

theorem empty_prefix (hf : proj 0 f = f) : f = 0 := by
  rw [← hf]
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply]
  split
  · rw [show i = 0 by omega,f.property.1];rfl
  · rfl

end KAM.II
