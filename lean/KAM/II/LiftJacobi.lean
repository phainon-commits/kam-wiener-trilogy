import KAM.II.LiftDerivative

/-! Local existence of the physical column and its normalized inverse. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

theorem column_jacobi_exists (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) :
    HasDerivAt (fun y : ℝ => Shell.actual ω r s (f + y • H)) (column ω r s f H) 0 ∧
    ∃ b : Strip.Seq, Mem ((1/64:ℝ)/L) b ∧ size ((1/64:ℝ)/L) b ≤ 2 ∧
      conv (jacobi ω (axis ω r s f)) b = unit ∧ 1/2 ≤ ‖b 0‖ ∧
      Jet.unpack s (column ω r s f H) =
        JacobiResponse ω (axis ω r s f) b (compose (Jet.unpack r H) (axis ω r s f)) := by
  have hu := shrink_solution (finite_prefix h hw hs hL hf hp).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨b,hb,hb',ha,hn,_⟩ := slope_reciprocal_small ω (by positivity) hu.deriv hu.small
  exact ⟨column_derivative h hw hs hL hf hp hH,b,hb,hb',ha,hn,
    column_jacobi h hw hs hL hf hp hH hb ha hn⟩

end KAM.II
