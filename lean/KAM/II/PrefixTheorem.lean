import KAM.II.LiftJacobi
import KAM.II.ActualLimit
import KAM.I.JacobiWaveReal

/-! Paper II, uniform existence on closed balls, slope and differentiation.
The constant in the shell scheme can be chosen before the rotation. -/
noncomputable section
namespace KAM.II
open KAM.I Shell
open Wiener (X proj)
open Strip (Mem size D conv unit JacobiResponse)
open Newton (Solution jacobi)

variable {ω τ γ r s C : ℝ}

theorem common_regime (hτ : 1 ≤ τ) (hg : 0 < γ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ 0 < small τ C r ∧
      ∀ {ω s : ℝ}, Assumptions ω τ γ r s → Regime ω τ γ C r := by
  have ht := zero_le_one.trans hτ
  obtain ⟨B,hB,h⟩ := Newton.standard_bounds ht
  have hp := div_pos hB hg
  exact ⟨B/γ,hp,small_pos τ hp r,fun {_ _} a =>
    ⟨ht,hg,a.divisor,hp,h hg a.divisor,a.regular⟩⟩

theorem Assumptions.endpoint (a : Assumptions ω τ γ r s) :
    Assumptions ω τ γ r (r-2*τ) :=
  ⟨a.irr,a.tau,a.pos,a.divisor,a.regular,by linarith [a.regular],by linarith⟩

theorem prop_prefix (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (f : X) (hf : ‖f‖ ≤ small τ C r) :
    StrictMono (realLift (axis ω r s f)) ∧
    LiftSolution ω (realForce (Jet.unpack r f)) (realLift (axis ω r s f)) ∧
    (∀ H, LiftSolution ω (realForce (Jet.unpack r f)) H → H = realLift (axis ω r s f)) ∧
    ‖actual ω r (r-2*τ) f‖ ≤ shellCost r (r-2*τ)*(γ⁻¹)^2*‖f‖ ∧
    ∀ L : ℕ, 0 < L → proj L f = f →
      Solution ω ((1/32:ℝ)/L) (Jet.unpack r f) (axis ω r s f) ∧
      size ((1/32:ℝ)/L) (D (axis ω r s f)) ≤ Shell.K τ C r*‖f‖ ∧
      ∀ H : X, proj L H = H →
        HasDerivAt (fun y : ℝ => actual ω r s (f+y • H)) (column ω r s f H) 0 ∧
        ∃ b : Strip.Seq, Mem ((1/64:ℝ)/L) b ∧ size ((1/64:ℝ)/L) b ≤ 2 ∧
          conv (jacobi ω (axis ω r s f)) b = unit ∧ 1/2 ≤ ‖b 0‖ ∧
          Jet.unpack s (column ω r s f H) =
            JacobiResponse ω (axis ω r s f) b (Strip.compose (Jet.unpack r H) (axis ω r s f)) := by
  obtain ⟨_,_,hm,_,_,hs,hu⟩ := h.closed_ball a.irr a.out a.bdd hf
  refine ⟨hm,hs,hu,actual_bound a.endpoint h (small_pos τ h.positive r) le_rfl hf,?_⟩
  intro L hL hp
  obtain ⟨hs',hc⟩ := finite_prefix h a.irr a.out hL hf hp
  exact ⟨hs',hc,fun _ hv => column_jacobi_exists h a.irr a.out hL hf hp hv⟩

end KAM.II
