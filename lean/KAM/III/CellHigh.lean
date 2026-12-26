import KAM.III.CellLate
import KAM.III.CellRadius

/-! The large-carrier portion for a projected force, followed by exact Fourier conversion. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

open Wiener (X proj)
open Filter
variable {hw : Irrational ω} {d : SparsePairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}


def NearAt (d : SparsePairs hw) (C R : ℝ) (j : ℕ) :=
  ∀ {L : ℕ} {l t : ℝ} {u v f g : Strip.Seq},
    Scale (d.P (j+1)) (d.U (j+1)) L l 0 →
    Actual (d.U (j+1)) ω (d.P (j+1)) t endpointCost u v f g →
    SlowSource ω (d.P (j+1)) C u →
    Signed (d.P (j+1)) (d.U (j+1)) L l endpointCost R u v f g

theorem high_truncated {R B : ℝ}
    (ht : Admissible C t) (s : Stage d C t j K N)
    (b : Threshold (d.P (j+1))) (hprep : Prepared (d.P (j+1)) R)
    (hnear : NearAt d C R j) (hB : LowEstimate B)
    (hL : (d.P (j+1):ℝ)^(1.505-b₀) ≤ L) (hmax : (L:ℝ) ≤ lStar (d.P (j+1)))
    (ha : ‖a‖ ≤ t) (hf : proj N a = a) :
    centralMass (d.P (j+1)) L (carrier (L:ℤ) (axis ω r 0 a)) ≤
      1+(B+2)*(1+(L:ℝ)/kStar (d.P (j+1)))*Positive.residualScale (d.P (j+1)) := by
  have hp := hprep.toLarge
  obtain ⟨l,hℓ⟩ := scale_exists d (j+1) hp hprep.strict hL hmax
  obtain ⟨ξ,hξ⟩ := s.new ha hf
  have act := actual s b hp hprep.price hprep.ready hξ
  have sg := hnear hℓ act (ht.source s ha)
  obtain ⟨layers,stack⟩ := hprep.levels hℓ.mesh_lo act.data
  have hN := s.Lpos
  have hm := on_axis (hξ.solution s) (by positivity)
  have hc : Continuous (Shell.realLift (axis ω r 0 a)) :=
    continuous_iff_continuousAt.mpr fun x => (Shell.axis_lift_deriv hm x).continuousAt
  rw [target_sum]
  simp_rw [carrier_coefficient hm.mem (Jet.unpack_real _ _).2]
  refine from_signed hℓ act.data hprep.endpoint hprep.count hB sg layers stack hc ?_
  intro x
  have he := (s.reduction b hξ).identity x
  rw [act.transmitted.diag] at he
  rw [model,← sub_sub,← sub_sub]
  exact he

end KAM.III.Cells
