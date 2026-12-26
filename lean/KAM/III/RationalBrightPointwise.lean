import KAM.III.RationalBrightWeight
import KAM.III.RationalBrightRegular
import KAM.III.RationalGroupTotal
import KAM.III.RationalBrightSingle

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

theorem rational_bright_final_group {P U L : ℕ} {ell w C T K M R H N₀ : ℝ}
    {u v Jd : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hU₂ : (P:ℝ) ≤ 2*(U:ℝ)^2)
    (hRlate : R ≤ (P:ℝ)^(0.19:ℝ)) (hSep : 8 < (P:ℝ)^(0.00059:ℝ))
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hLarge : 32*C < (P:ℝ)^(0.0194:ℝ))
    (i : Fin 8) (hε : max 0 (alpha-ell) ≤ 0.00958)
    (z : ℝ) (g : ℤ×ℤ) (hG : g∈rationalPlanGroups P U (slowLag P ell i) T R w)
    (hSize : ∀ q∈rationalPlanLabels P U (slowLag P ell i) T R w,
      rationalLabelSize P U T q ≤ (P:ℝ)^(0.050:ℝ))
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p)
    (hM : 512 ≤ N₀) (hM₀ : 8*max C 10 ≤ N₀) (hM₁ : 6*budget.N^3 ≤ N₀)
    (hM₂ : 3*(2*C+4*C^2) ≤ N₀) (hMlate : 8*N₀^2 ≤ (P:ℝ)^(0.00053:ℝ))
    (hH₀ : 20 ≤ H) (hH₁ : 3*budget.K^2 ≤ H) (hLate : H^2+1 ≤ (P:ℝ)^(0.0005:ℝ))
    (law : RationalIntervalLaw u v Jd P U L N₀ rationalCutoff)
    (hχ : ∀ x, |rationalCutoff x| ≤ 1) :
    let D := slowLag P ell i
    let a := Bright.normalizedWeight U A
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.layout P U bright.arcs,
      ‖rationalFinalGroup (Cells.plan P id (slowClass P p U) i b)
        a u v Jd P ν L R w T ell i z g‖)/(D:ℝ) ≤
      ((rationalGroupCost N₀)^3+12*820000)*(P:ℝ)^(-w-0.0002) := by
  let D := slowLag P ell i
  let a := Bright.normalizedWeight U A
  have ha : ∀ x, |a x| ≤ 1 := fun x => bright.regular.bound (x/U)
  let F (ν : ℕ) (I : Cells.Arc U) (b : ℕ) :=
    ‖rationalFinalGroup (Cells.plan P id (slowClass P p U) i (I,b))
      a u v Jd P ν L R w T ell i z g‖
  have hCost : 0 ≤ rationalGroupCost N₀ :=
    (by norm_num : (0:ℝ) ≤ 820000*(820000+3)+1).trans (le_max_right _ _)
  refine rational_select_arc_total (D:=D) bright.arcs id (Cells.blocks P U)
    (Finset.Ico 1 D) (z/U) F (by positivity) bright.disjoint ?_ ?_
  · intro I _ hOut ν _ b _
    have hZero (j n : ℤ) :
        rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n=0 := by
      by_contra hne
      exact hOut ((rational_final_atom_support I i z j n hP.le hne).1.1)
    exact norm_eq_zero.mpr (by
      unfold rationalFinalGroup rationalFinalShiftTerms
      refine sum_eq_zero fun j _ => sum_eq_zero (fun n _ => ?_)
      exact hZero j n)
  · intro I hI hZ
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    let B (q : ℚ) := rationalTarget P U k q
    let Q := rationalGroupLabels P U D T R w g
    let t := (P:ℝ)^(-(0.025:ℝ))
    have hQbound := (rational_bright_group_data (R:=R) scale J bright hP hT hSep i hI hZ g).1
    have hBoundary := (rational_plan_cuts_count scale p hApprox.1).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (18:ℝ)≤820000) (by positivity : 0 ≤ (P:ℝ)^(0.120:ℝ)))
    have hD := (slowLag_bounds hP.le i hε).1
    have hνmax (ν : ℕ) (hν : ν∈Finset.Ico 1 D) : (ν:ℝ) ≤ (P:ℝ)^(0.156:ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hν).2.le).trans
        ((slowLag_bounds hP.le i hε).2.1.trans (pow_order hP.le (slowLag_bounds hP.le i hε).2.2.2.2))
    have hSingle (ν : ℕ) (hν : ν∈Finset.Ico 1 D) (n j l : ℤ) :=
      rational_bright_atom_single (a:=a) (Jd:=Jd) scale J bright hP hT hDom hLarge i hε hν hI z n j l
    exact rational_group_total I i z g p B t Q hP.le scale.mesh scale.mesh_lo
      hD (by norm_num) scale.top (le_max_left _ _)
      (rational_group_n₀_bound hP scale.top hG hSize) hApprox.1 hBoundary hQbound hνmax
      ha hχ (fun _ hν _ hj => rational_groupLabels_mem hν hj) hSingle
      (rational_bright_group_regular scale J bright budget hR hP hT hU₂ hRlate hSep i hε hI hZ
        hChart hApprox hM hM₀ hM₁ hM₂ hMlate hH₀ hH₁ hLate law ha g)

end KAM.III
