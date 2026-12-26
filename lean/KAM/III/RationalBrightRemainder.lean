import KAM.III.RationalBrightWeight
import KAM.III.RationalRemainderAverage
import KAM.III.RationalBrightSingle

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip Polynomial

theorem rational_bright_remainder {P U L : ℕ} {ell w C T K M R H B₀ : ℝ}
    {u v Jd : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hLarge : 32*C < (P:ℝ)^(0.0194:ℝ))
    (i : Fin 8) (hε : max 0 (alpha-ell) ≤ 0.00958) {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p)
    (hH₀ : 20 ≤ H) (hH₁ : 3*budget.K^2 ≤ H) (hLate : H^2+1 ≤ (P:ℝ)^(0.0005:ℝ))
    (hLate₀ : 16 ≤ (P:ℝ)^(0.0006:ℝ)) (hLate₁ : 128 ≤ (P:ℝ)^(0.00001:ℝ))
    (hLate₂ : 4 ≤ (P:ℝ)^(0.00053:ℝ))
    (hB₀ : 41 ≤ B₀) (hB₁ : B₀ ≤ (P:ℝ)^(0.00005:ℝ))
    (hB₂ : B₀*(2*C+1) ≤ (P:ℝ)^(0.00015:ℝ))
    (labelLaw : RationalLabelLaw P U)
    (hχ : ∀ x, |rationalCutoff x| ≤ 1) :
    let D := slowLag P ell i
    let a := Bright.normalizedWeight U A
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.layout P U bright.arcs,
      ‖rationalFinalRemainder (Cells.plan P id (slowClass P p U) i b)
        a u v Jd P ν L R w T ell i z‖)/(D:ℝ) ≤
      (6+16*H^2)*(P:ℝ)^(-w-0.00012) := by
  let D := slowLag P ell i
  let a := Bright.normalizedWeight U A
  have hp := zero_lt_one.trans hP
  have ha : ∀ x, |a x| ≤ 1 := fun x => bright.regular.bound (x/U)
  let F (ν : ℕ) (I : Cells.Arc U) (b : ℕ) :=
    ‖rationalFinalRemainder (Cells.plan P id (slowClass P p U) i (I,b))
      a u v Jd P ν L R w T ell i z‖
  let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
  let center (n : ℤ) := rationalCenter P U k (logCurvature u ((n:ℝ)/U))
  refine rational_select_arc_total (D:=D) bright.arcs id (Cells.blocks P U)
    (Finset.Ico 1 D) (z/U) F (by positivity) bright.disjoint ?_ ?_
  · intro I _ hOut ν _ b _
    have hZero (j n : ℤ) :
        rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n=0 := by
      by_contra hne
      exact hOut ((rational_final_atom_support I i z j n hP.le hne).1.1)
    exact norm_eq_zero.mpr (by
      unfold rationalFinalRemainder rationalFinalShiftTerms
      exact sum_eq_zero fun j _ => sum_eq_zero (fun n _ => hZero j n))
  · intro I hI hZ
    have hD := slowLag_bounds hP.le i hε
    have hHD : (D:ℝ) ≤ H*(P:ℝ)^(0.156:ℝ) :=
      (hD.2.1.trans (pow_order hP.le hD.2.2.2.2)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith only [hH₀]))
    refine rational_remainder_average i (slowClass P p U) I a z center
      hP.le scale.mesh hD.1 scale.start scale.top (by linarith only [hH₀]) hHD hD.2.2.1 ha hχ
      (fun ν hν j hj n _ hf => ?_) (fun ν hν => rational_bright_atom_single scale J bright hP hT hDom hLarge i hε hν hI z)
      (fun ν hν b _ j hj n hn hsh hden hf => ?_)
    · have hHalo := rational_halo_of_arc_mem hp hZ
      exact (rational_cell_label_center scale J bright budget hR hP hT hν hε hI hz hHalo hChart hj n
        (rational_final_atom_support I i z j n hP.le hf).2).trans
          (mul_le_mul_of_nonneg_right hH₁ (by positivity))
    · have hm := (mem_filter.mp (mem_filter.mp hn).1)
      exact rational_atom_small_choice scale J bright budget hR hP hT hApprox
        (Cells.portion_subset P U b hm.1) hm.2 hν hε hI hz hChart hj hsh hden labelLaw
        hH₀ hH₁ hLate hLate₀ hLate₁ hLate₂ hB₀ hB₁ hB₂ hf

end KAM.III