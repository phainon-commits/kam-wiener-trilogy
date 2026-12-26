import KAM.II.RealCosine
import KAM.II.LiftBase
import KAM.II.RecoveryPrefix

/-! Exact radial increments of the real Fourier prefixes. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X proj)
open scoped ComplexConjugate

structure Hidden (N : ℕ) where
  L : ℕ
  high : N < L
  z : ℂ
  unit : ‖z‖ = 1

variable {N : ℕ}

instance : Nonempty (Hidden N) := ⟨⟨N+1,by omega,1,norm_one⟩⟩

theorem Hidden.pos (i : Hidden N) : 0 < i.L := (Nat.zero_le _).trans_lt i.high

def Hidden.H (i : Hidden N) : X := cosine i.L i.z i.unit

theorem phase_exists (w : ℂ) :
    ∃ z : ℂ, ∃ a : ℝ, ‖z‖ = 1 ∧ 0 ≤ a ∧ (a:ℂ)*z = w := by
  by_cases h : w = 0
  · exact ⟨1,0,norm_one,le_rfl,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  have hc : (‖w‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨w/(‖w‖:ℂ),‖w‖,?_,hp.le,mul_div_cancel₀ w hc⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']

theorem increment_formula (j : ℕ) (f : X) :
    ∃ z : ℂ, ∃ hz : ‖z‖ = 1,
      proj (j+1) f = proj j f + (‖proj (j+1) f‖ - ‖proj j f‖) • cosine (j+1) z hz := by
  let L := j+1
  have hp : 0 < L := Nat.succ_pos _
  obtain ⟨z,a,hz,ha,he⟩ := phase_exists (2 * f.val L)
  have hs : (a:ℂ)*(z/2) = f.val L := by rw [← mul_div_assoc,he];ring
  have ht : (a:ℂ)*(conj z/2) = f.val (-(L:ℤ)) := by
    rw [f.property.2,← hs]
    change _ = (starRingEnd ℂ) ((a:ℂ)*(z/2))
    simp [show (starRingEnd ℂ) 2 = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  have heq : proj (j+1) f = proj j f + a • cosine L z hz := by
    apply Subtype.ext
    apply lp.ext
    funext i
    change (proj (j+1) f).val i = (proj j f).val i + a • (cosine L z hz).val i
    rw [Wiener.proj_apply,Wiener.proj_apply,cosine_apply hp,Complex.real_smul]
    by_cases hi : i = (L:ℤ)
    · subst i
      rw [if_pos (by unfold L;omega),if_neg (by unfold L;omega),if_pos rfl,zero_add,hs]
    by_cases hi' : i = -(L:ℤ)
    · subst i
      rw [if_pos (by unfold L;omega),if_neg (by unfold L;omega),if_neg hi,if_pos rfl,zero_add,ht]
    rw [if_neg hi,if_neg hi',mul_zero,add_zero]
    split_ifs <;> first | rfl | (unfold L at *;omega)

  have ht' := Wiener.proj_sum j (proj (j+1) f)
  rw [Fit.nested (Nat.le_succ _)] at ht'
  have hd : proj (j+1) f - proj j f = a • cosine L z hz := by
    rw [heq,add_sub_cancel_left]
  rw [hd,norm_smul,cosine_norm hp,Real.norm_of_nonneg ha,mul_one] at ht'
  refine ⟨z,hz,?_⟩
  rw [show ‖proj (j+1) f‖ - ‖proj j f‖ = a by linarith]
  exact heq

theorem real_prefix (N : ℕ) : Recovery.Prefix proj N (Hidden.H (N:=N)) Hidden.L := by
  refine ⟨Wiener.proj_norm,fun _ _ h => Fit.nested h,fun _ _ h => proj_embed h,
    fun i => (cosine_norm i.pos _ _).le,fun i => cosine_hidden i.high _ _,
    fun i => cosine_proj i.pos _ _,Hidden.high,?_⟩
  intro j hj f
  obtain ⟨z,hz,he⟩ := increment_formula j f
  exact ⟨⟨j+1,by omega,z,hz⟩,rfl,he⟩

end KAM.II
