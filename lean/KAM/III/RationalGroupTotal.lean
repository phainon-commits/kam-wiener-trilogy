import KAM.III.RationalGroupException
import KAM.III.RationalPointwiseAverage
import KAM.III.RationalExceptional

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip Polynomial

theorem rational_group_total {P U D : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ}
    {u v Jd : Seq} {L R w T ell n₀ C c : ℝ} (i : Fin 8) (z : ℝ) (g : ℤ×ℤ)
    (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U) (hU₀ : (P:ℝ)^(0.5:ℝ) ≤ 2*U)
    (hD : 0 < D) (hC : 0 ≤ C) (hw : w ≤ 0.00958)
    (hn₀ : 0 ≤ n₀) (hn₁ : n₀ ≤ 0.083) (hPdeg : (p.natDegree:ℝ) ≤ (P:ℝ)^(0.120:ℝ))
    (hBQ : ((rationalPlanCuts P U p).card:ℝ) ≤ C*(P:ℝ)^(0.120:ℝ))
    (hQN : (Q.card:ℝ) ≤ C*(P:ℝ)^n₀)
    (hνmax : ∀ ν ∈ Finset.Ico 1 D, (ν:ℝ) ≤ (P:ℝ)^(0.156:ℝ))
    (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1)
    (hQ : ∀ ν∈Finset.Ico 1 D, ∀ j∈rationalGroupShifts P U ν R w T ell i g, rationalLabel ν j∈Q)
    (hSingle : ∀ ν∈Finset.Ico 1 D, ∀ n j k,
      rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n≠0 →
      rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z k n≠0 → j=k)
    (hReg : (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U,
      ‖rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t‖)/(D:ℝ) ≤
      c*(P:ℝ)^(-w-0.0002)) :
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U,
      ‖rationalFinalGroup (Cells.plan P id (slowClass P p U) i (I,b))
        a u v Jd P ν L R w T ell i z g‖)/(D:ℝ) ≤
      (c+12*C)*(P:ℝ)^(-w-0.0002) := by
  let grid := fun n : ℤ => (n:ℝ)/U
  let boundary := rationalPlanCuts P U p
  have hU' : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hgrid : Function.Injective grid :=
    (show StrictMono grid from fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU').injective
  have h120 : (0.120:ℝ)=0.12 := by norm_num
  have hE := exceptionalSlowSites_normalized p B t Q boundary grid (Cells.cells U) hgrid
    hP hU' hU₀ hC hn₀ hn₁ hQN (by simpa only [h120] using hPdeg) (by simpa only [h120] using hBQ)
  have he : 0 ≤ 12*C*(P:ℝ)^(-w-0.0002) := by positivity
  rw [add_mul]
  refine rational_pointwise_average_error (D:=D) (Finset.Ico 1 D) (Cells.blocks P U)
    (fun ν b => rationalFinalGroup (Cells.plan P id (slowClass P p U) i (I,b))
      a u v Jd P ν L R w T ell i z g)
    (fun ν b => rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t)
    hD he (by rw [Nat.card_Ico]; omega) (fun ν hν => ?_) hReg
  · have hF := rational_boundary_crossing_power hP hU' hU₀ hC hBQ (hνmax ν hν)
      (S:=(Cells.cells U).filter fun n => ¬rationalSameRank (U:=U) boundary ν n)
      (fun n hn => (mem_filter.mp hn).2)
    refine (rational_group_exception_bound I i z g p B t Q hU ha hχ (hQ ν hν) (hSingle ν hν)).trans ?_
    calc
      _ ≤ 6*C*(P:ℝ)^(-(0.29:ℝ))+6*C*(P:ℝ)^(-(0.22:ℝ)) := add_le_add hE hF
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left (pow_order hP (show -(0.29:ℝ) ≤ -w-0.0002 by linarith))
          (show 0 ≤ 6*C by positivity)
        have h₂ := mul_le_mul_of_nonneg_left (pow_order hP (show -(0.22:ℝ) ≤ -w-0.0002 by linarith))
          (show 0 ≤ 6*C by positivity)
        linarith only [h₁,h₂]

end KAM.III
