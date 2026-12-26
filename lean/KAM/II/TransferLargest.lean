import KAM.II.TransferCurvature
import KAM.II.TransferPhase

/-! Curvature control applied to the largest residue class. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

def largestFactor (τ γ r s : ℝ) :=
  Packet.residueConst * (1 + Real.sqrt (derivativeCost τ γ r s 2))

theorem largestFactor_pos (τ γ r s : ℝ) : 0 < largestFactor τ γ r s :=
  mul_pos Packet.residueConst_pos (by positivity)

theorem largest (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hr : w.InRange (r-s) L) (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (hp : proj N f = f) :
    ResidueBound w.P (carrier (L:ℤ) (axis ω r s f))
      (largestFactor τ γ r s * (1 + Real.sqrt (t*L*w.curvature r)/w.P)) := by
  have h₀ : 0 < L := Nat.zero_lt_of_lt hr.high
  have he : proj L f = f :=
    (congrArg (proj L) hp.symm).trans ((proj_embed hr.high.le f).trans hp)
  have hu := shrink_solution (finite_prefix h a.irr a.out h₀ (hf.trans ht) he).1
    (show (0:ℝ) ≤ (1/32:ℝ)/L by positivity)
  obtain ⟨hd,hd'⟩ := (curvature a h hr hf ht hp).1
  have hh := hd.restrict (show 0 ≤ thin L by unfold thin; positivity)
  have hb := residue_of_solution (n := L) w.u.hq hu
    (Jet.unpack_real _ _).2 hh.1 (hh.2.trans hd')
  intro i
  apply (hb i).trans
  rw [show L * (derivativeCost τ γ r s 2 * t * w.curvature r) =
    derivativeCost τ γ r s 2 * (t * L * w.curvature r) by ring,
    Real.sqrt_mul (derivativeCost_nn _ _ _ _ _),largestFactor,mul_assoc Packet.residueConst,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ Packet.residueConst_pos.le
  linarith [Real.sqrt_nonneg (derivativeCost τ γ r s 2),
    show 0 ≤ Real.sqrt (t*L*w.curvature r)/w.P by positivity]

end Transfer
end KAM.II
