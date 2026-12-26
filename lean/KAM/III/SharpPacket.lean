import KAM.III.SharpTotal
import KAM.III.CentralTruncate
import KAM.III.PairProjection

/-! The residue mass estimate at an arbitrary intermediate background. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def rowBudget (P L : ℕ) :=
  Packet.residueConst*(1+Real.sqrt (L*(Bands.D 2*(P:ℝ)^(0.495:ℝ)))/(P:ℝ))

theorem rowBudget_pos (P L : ℕ) : 0 < rowBudget P L :=
  mul_pos Packet.residueConst_pos (by positivity)

theorem exact_packet (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hl : 0 < L) (hL : L ≤ h.Q j) :
    let F := carrier (L:ℤ) (axis ω r 0 f)
    ResidueBound (h.P j) F (rowBudget (h.P j) L) ∧
      projectedMass (h.P j) L F ≤ rowBudget (h.P j) L := by
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hv := shrink_solution hu (by positivity : 0 ≤ (1/32:ℝ)/L)
  have hd := wide_second h reg hf ht he hL
  obtain ⟨hd₁,hd₂⟩ := hd.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hres := residue_of_solution (n := L) (p := h.P j) (SparsePairs.den_pos hw _) hv
    (Jet.unpack_real _ _).2 hd₁ (hd₂.trans hd.2)
  exact ⟨hres,SparsePairs.projected_residue (mem_carrier hv.mem le_rfl _) hres⟩

end KAM.III.Sharp
