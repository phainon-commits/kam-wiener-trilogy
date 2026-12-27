import KAM.Supplement.BandSecond
import KAM.Supplement.BandPhase

/-! Exact conversion of the retained Jacobi response to a real finite
phase, including the real compatibility scalar. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open scoped ComplexConjugate

theorem band_retained_real (P d : ℕ) {X : Strip.Seq} (hX : RealSeq X) :
    RealSeq (bandRetained P d X) := bandCut_real (Lattice.keep_real P hX) _

theorem band_retained_phase {ω : ℝ} {P d : ℕ} {L : ℝ} (hP : 0 < P) (hL : 0 < L)
    {X b : Strip.Seq} (hr : RealSeq X) (hb : RealSeq b) :
    let w := (b 0) • flat ω (bandRetained P d X)
    ∃ p : Profile.Phase, degree d p ∧ Profile.phaseDisplacement P L p = w := by
  let w := (b 0) • flat ω (bandRetained P d X)
  have hw : RealSeq w := by
    intro i
    have h := band_flat_real (band_retained_real P d hr) ω i
    simp only [w,Pi.smul_apply,smul_eq_mul,h,map_mul,hb.mean_real]
  have hw0 : w 0=0 := by simp only [w,Pi.smul_apply,flat,inverse_zero,smul_zero]
  let p := bandPhase P d L w hw hw0
  have hcut (j : ℤ) (hj : d < j.natAbs) : w (j*(P:ℤ)) = 0 := by
    have hh : d*P < ((j*(P:ℤ)):ℤ).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_lt_mul_of_pos_right hj hP
    have hR : bandRetained P d X (j*(P:ℤ)) = 0 := bandCut_support _ hh
    have hW := band_supported_inverse ω false (solveMinus ω (bandRetained P d X))
      (band_supported_inverse ω true (bandRetained P d X) hR)
    change (b 0) • inverse false ω (solveMinus ω (bandRetained P d X)) (j*(P:ℤ))=0
    rw [hW,smul_zero]
  have hkeep : Lattice.keep P w = w := by
    funext i
    by_cases hi : (P:ℤ) ∣ i
    · exact Set.indicator_of_mem (show i ∈ Lattice.multiples P from hi) _
    have hR : bandRetained P d X i = 0 := by simp [bandRetained,bandCut,Lattice.keep,Lattice.multiples,Set.indicator,hi]
    have hW := band_supported_inverse ω false (solveMinus ω (bandRetained P d X))
      (band_supported_inverse ω true (bandRetained P d X) hR)
    rw [Lattice.keep,Set.indicator_of_notMem (show i ∉ Lattice.multiples P from hi)]
    change 0=(b 0) • inverse false ω (solveMinus ω (bandRetained P d X)) i
    rw [hW,smul_zero]
  exact ⟨p,bandPhase_degree P d L w hw hw0,(bandPhase_displacement hP hL w hw hw0 hcut).trans hkeep⟩

end KAM.Supplement
