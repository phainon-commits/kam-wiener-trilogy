import KAM.III.CellLevel
import KAM.III.CellReplacement
import KAM.III.Bright
import KAM.III.CellSpeed

/-! A uniform low-window constant for the very same lift and chart as in the high layers. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}

open KAM.III.Positive
variable {H H₀ : ℝ → ℝ} {S : Finset ℤ}


def low (p : ℝ) (v : Strip.Seq) := Bright.lowWeight (liftJet v 2) (kappa p)
def cutoff (p w : ℝ) (v : Strip.Seq) := Bright.weight (liftJet v 2) (level p w)

theorem model_one (u v f g : Strip.Seq) (x : ℝ) :
    model u v f g (x+1) = model u v f g x+1 := by
  have h₁ (u : Strip.Seq) (x : ℝ) : liftJet u 0 (x+1) = liftJet u 0 x+1 := by
    simp only [liftJet,value_periodic u x]
    ring
  rw [model,model,h₁ v,h₁ u,value_periodic f x,value_periodic g x]
  ring

def LowEstimate (B : ℝ) := ∀ {P U L : ℕ} {C : ℝ} {u v f g : Strip.Seq}, Large P →
    PhysicalData U P C u v f g → Under P C fee →
    mass P L (model u v f g) (low P v) ≤ 1+B*(1+(L:ℝ)/kStar P)*residualScale P

theorem low_estimate : ∃ B : ℝ, 0 < B ∧ LowEstimate B := by
  obtain ⟨B,hB,h⟩ := Bright.real_curvature_low_window
  refine ⟨B,hB,?_⟩
  intro P U L C u v f g hp d hC
  have hP : 0 < P := Nat.cast_pos (α:=ℝ) |>.mp hp.pos
  have hd : Continuous (liftJet v 3) :=
    continuous_iff_continuousAt.mpr fun x => (d.jets.dψ 3 x).continuousAt
  have hv : Function.Periodic (liftJet v 2) 1 := evalJet_periodic v 2
  obtain ⟨hs,ht⟩ := h (L:=L) hP d.first d.second (model_one u v f g)
    (d.jets.dψ 2) hd hv (d.fast_upper hp hC) (d.accel_le hp hC)
  exact (hs.sum_le_tsum (target P L) (fun i _ => norm_nonneg _)).trans ht

theorem PhysicalData.cutoff_periodic (h : PhysicalData U p C u v f g) (w : ℝ) (n : ℤ) :
    Function.Periodic (cutoff p w v) (node U n) := by
  intro x
  simp only [cutoff,Bright.weight,h.periodic_second]

theorem PhysicalData.weight_cont (h : PhysicalData U p C u v f g) (w : ℝ) :
    Continuous (low p v) ∧ Continuous (cutoff p w v) := by
  have hc : Continuous (liftJet v 2) :=
    continuous_iff_continuousAt.mpr fun x => (h.jets.dψ 2 x).continuousAt
  have hb (r : ℝ) := Bright.cutoff_smooth.continuous.comp (hc.div_const r)
  exact ⟨continuous_const.sub (hb _),(hb _).sub (hb _)⟩

end KAM.III.Cells
