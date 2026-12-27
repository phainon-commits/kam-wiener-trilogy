import KAM.Supplement.JetScaled

/-! Cutting a true lift to a real trigonometric polynomial on a smaller
strip. The discarded tail retains an exponential saving. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def bandCut (D : ℕ) (u : Seq) : Seq := fun i => if i.natAbs ≤ D then u i else 0

theorem bandCut_real {u : Seq} (hu : RealSeq u) (D : ℕ) : RealSeq (bandCut D u) := by
  intro i
  by_cases hi : i.natAbs ≤ D <;> simp [bandCut,Int.natAbs_neg,hi,hu i]

theorem bandCut_support (u : Seq) {D : ℕ} {i : ℤ} (hi : D < i.natAbs) : bandCut D u i = 0 :=
  if_neg (not_le.mpr hi)

theorem bandCut_tail {ρ ρ' : ℝ} {u : Seq} (hu : Mem ρ u) (hρ : ρ' ≤ ρ) (D : ℕ) :
    Mem ρ' (u-bandCut D u) ∧ size ρ' (u-bandCut D u) ≤
      Real.exp (-2*Real.pi*(ρ-ρ')*D)*size ρ u := by
  let a : Seq := fun i => if i.natAbs ≤ D then 0 else 1
  have he : u-bandCut D u = Coeff.diagonal a u := by
    funext i
    by_cases hi : i.natAbs ≤ D <;> simp [a,bandCut,hi,Coeff.diagonal_apply]
  have hM (i : ℤ) : ‖a i‖ ≤ Real.exp (-2*Real.pi*(ρ-ρ')*D)*weight (ρ-ρ') i := by
    by_cases hi : i.natAbs ≤ D
    · simp only [a,if_pos hi,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (weight_pos _ _).le
    have hAbs : (D:ℝ) ≤ |(i:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact Nat.cast_le.mpr (le_of_not_ge hi)
    simp only [a,if_neg hi,norm_one,weight,← Real.exp_add]
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sub_nonneg.mpr hρ))
      (sub_nonneg.mpr hAbs)]
  rw [he]
  simpa only [sub_sub_cancel] using hu.multiplier hM

theorem bandCut_displacement {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    {H : ℕ} (hH : 0 < H) (D : ℕ) :
    let u := axis ω r 0 (proj H G)
    Mem 0 (u-bandCut D u) ∧ size 0 (u-bandCut D u) ≤
      Real.exp (-2*Real.pi*((1/32:ℝ)/H)*D)*size ((1/32:ℝ)/H) u := by
  let u := axis ω r 0 (proj H G)
  have h := (finite_prefix reg hw le_rfl hH ((Wiener.proj_norm H G).trans hG)
    (Wiener.proj_idem H G)).1
  simpa only [sub_zero] using bandCut_tail (ρ' := 0) h.mem (by positivity) D

end KAM.Supplement
