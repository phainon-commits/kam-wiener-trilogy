import KAM.III.RationalMaskIdentity

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem log_fast_slope_hasDeriv (x : ℝ) :
    HasDerivAt (fun y => Real.log (Flow.liftJet v 1 y))
      (Flow.liftJet v 2 x/Flow.liftJet v 1 x) x :=
  (J.dψ 1 x).log ((show (0:ℝ)<1/2 by norm_num).trans_le (J.psi x).1).ne'

theorem rational_logSlope_size {x y W : ℝ} (hW : 0 < W)
    (hHi : ∀ t ∈ Icc (min x y) (max x y), |Flow.liftJet v 2 t| ≤ C*W)
    (hLo : (∀ t ∈ Icc (min x y) (max x y), W/C ≤ Flow.liftJet v 2 t) ∨
      (∀ t ∈ Icc (min x y) (max x y), Flow.liftJet v 2 t ≤ -(W/C))) :
    (W/(2*C))*|y-x| ≤ |Real.log (Flow.liftJet v 1 y)-Real.log (Flow.liftJet v 1 x)| ∧
      |Real.log (Flow.liftJet v 1 y)-Real.log (Flow.liftJet v 1 x)| ≤ (2*C*W)*|y-x| := by
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have hPos (t : ℝ) : 0 < Flow.liftJet v 1 t := (show (0:ℝ)<1/2 by norm_num).trans_le (J.psi t).1
  have hBound (t : ℝ) (ht : t ∈ Icc (min x y) (max x y)) :
      |Flow.liftJet v 2 t/Flow.liftJet v 1 t| ≤ 2*C*W := by
    rw [abs_div,abs_of_pos (hPos t)]
    calc
      _ ≤ (C*W)/(1/2) := div_le_div₀ (by positivity) (hHi t ht) (by norm_num) (J.psi t).1
      _ = _ := by ring
  refine ⟨?_,rational_jet_secant J.log_fast_slope_hasDeriv hBound⟩
  have hPosBound (t : ℝ) (h : W/C ≤ Flow.liftJet v 2 t) :
      W/(2*C) ≤ Flow.liftJet v 2 t/Flow.liftJet v 1 t := by
    refine (show W/(2*C)=(W/C)/2 by ring).le.trans ?_
    exact div_le_div₀ ((div_nonneg hW.le hC.le).trans h) h (hPos t) (J.psi t).2
  have hNegBound (t : ℝ) (h : Flow.liftJet v 2 t ≤ -(W/C)) :
      Flow.liftJet v 2 t/Flow.liftJet v 1 t ≤ -(W/(2*C)) := by
    have hn : W/C ≤ -Flow.liftJet v 2 t := by linarith
    have H := (show W/(2*C)=(W/C)/2 by ring).le.trans
      (div_le_div₀ ((div_nonneg hW.le hC.le).trans hn) hn (hPos t) (J.psi t).2)
    rw [neg_div] at H
    linarith
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact rational_secant_one_side h (fun t _ => J.log_fast_slope_hasDeriv t)
      (hLo.imp (fun H t ht => hPosBound t (H t (by simpa only [min_eq_left h,max_eq_right h] using ht)))
        (fun H t ht => hNegBound t (H t (by simpa only [min_eq_left h,max_eq_right h] using ht))))
  · rw [abs_sub_comm y x,abs_sub_comm (Real.log (Flow.liftJet v 1 y)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact rational_secant_one_side h (fun t _ => J.log_fast_slope_hasDeriv t)
      (hLo.imp (fun H t ht => hPosBound t (H t (by simpa only [min_eq_right h,max_eq_left h] using ht)))
        (fun H t ht => hNegBound t (H t (by simpa only [min_eq_right h,max_eq_left h] using ht))))

theorem rational_center_log_size {x s W δ ν : ℝ} (hW : 0 < W) (hU : 0 < U)
    (hν : 0 < ν) (hδ : 0 < δ) (hδL : ν/(2*U) ≤ δ) (hδU : δ ≤ 2*ν/U)
    (hHi : ∀ t ∈ Icc (min x (x+s)) (max x (x+s)), |Flow.liftJet v 2 t| ≤ C*W)
    (hLo : (∀ t ∈ Icc (min x (x+s)) (max x (x+s)), W/C ≤ Flow.liftJet v 2 t) ∨
      (∀ t ∈ Icc (min x (x+s)) (max x (x+s)), Flow.liftJet v 2 t ≤ -(W/C))) :
    let B := -(Real.log (Flow.liftJet v 1 (x+s))-Real.log (Flow.liftJet v 1 x))/δ
    (U*|s|/ν)*W/(4*C) ≤ |B| ∧ |B| ≤ 4*C*((U*|s|/ν)*W) := by
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have H := J.rational_logSlope_size hW hHi hLo
  rw [add_sub_cancel_left] at H
  dsimp only
  rw [abs_div,abs_of_pos hδ,abs_neg]
  constructor
  · have h := div_le_div₀ (by positivity) H.1 hδ hδU
    exact (show ((W/(2*C))*|s|)/(2*ν/U)=(U*|s|/ν)*W/(4*C) by rw [div_div_eq_mul_div]; ring).symm.le.trans h
  · have h := div_le_div₀ (by positivity) H.2 (by positivity : 0 < ν/(2*U)) hδL
    exact h.trans_eq (by rw [div_div_eq_mul_div]; ring)

end Flow.EndpointJets
end KAM.III
