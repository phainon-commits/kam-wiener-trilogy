import KAM.III.ProfileCertificateLowerInputVerified
import KAM.III.ProfileCertificateLowerPolynomial
import KAM.III.ProfileCertificateLowerAnalytic

/-! The square-root witness yields the numerical lower endpoint. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory

theorem sumBlocks_eq (f : ℤ → ℤ) (u : List (List ℤ)) :
    sumBlocks f u = (u.flatten.map f).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold sumBlocks at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append,ih]

theorem lower_payoff_abs :
    sumBlocks (fun x => |x|^2) lowerRootBlocks = lowerPayoff := by
  simpa only [Int.ofNat_eq_natCast,Int.natCast_natAbs] using lower_payoff_check

theorem lower_residual_abs :
    sumBlocks (fun x => |x|) lowerResidualBlocks = lowerResidualError := by
  simpa only [Int.ofNat_eq_natCast,Int.natCast_natAbs] using lower_residual_check

theorem lower_endpoint :
    (7.2398038333896:ℝ) < K := by
  let c : ℝ := lowerScale
  have hc : 0 ≤ c := by
    change 0 ≤ (lowerScale:ℝ)
    exact_mod_cast lowerScale_pos.le
  have hinput (j : ℤ) : (lowerWitness j:ℂ) =
      (c:ℂ)*gridSeq lowerInputStart lowerInputRow grid (j-1) := by
    have h := congrArg (fun x : ℚ => (x:ℂ))
      (lowerWitness_eq_grid_of_check input_length lower_input_all j)
    unfold c gridSeq
    push_cast at h ⊢
    exact h
  have h := grid_square_lower (D:=grid) (a:=lowerRootStart) (b:=lowerInputStart) (shift:=1)
    (by norm_num [grid]) lowerRootRow lowerInputRow lowerResidualRow
    (fun j => (lowerWitness j:ℂ)) hc lowerWitness_bound hinput lowerRoot_convolution
  rw [lowerRootRow,lowerResidualRow,← sumBlocks_eq,← sumBlocks_eq,
    lower_payoff_abs,lower_residual_abs] at h
  let Q : ℚ := lowerScale*((lowerPayoff:ℚ)-(lowerResidualError:ℚ))/(grid:ℚ)^2
  have hQ : (7.2398038333896:ℚ) < Q := by decide +kernel
  have hQ' : ((7.2398038333896:ℚ):ℝ) < (Q:ℝ) := Rat.cast_lt.mpr hQ
  have hR : (Q:ℝ) = c*(lowerPayoff:ℝ)/(grid:ℝ)^2-c*(lowerResidualError:ℝ)/(grid:ℝ)^2 := by
    unfold Q c
    push_cast
    ring
  rw [hR] at hQ'
  norm_num at hQ' ⊢
  exact hQ'.trans_le h

end KAM.III.Profile.Certificate
