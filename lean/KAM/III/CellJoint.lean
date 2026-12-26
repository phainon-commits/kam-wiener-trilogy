import KAM.III.CellRecombine
import KAM.III.CellWin
import KAM.III.CellCosts

/-! Uniform central bound assuming only the positive near-shift estimate for the smooth model. -/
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


def Signed (P U L : ℕ) (l C K : ℝ) (u v f g : Strip.Seq) :=
  ∀ w : ℝ, 0 ≤ w → w ≤ 0.00958 → ∀ M : ℝ,
    ∀ layer : Bright.Layer P U (level P w) (liftJet v 2) (cutoff P w v) M K,
    ∃ (cls : ℤ → Fin 8) (R E : ℝ), 1 ≤ R ∧ 32*C ≤ R ∧ Under P E 0.000005 ∧
      ∀ i : Fin 8, part (layout P U layer.arcs) (plan P id cls i) (cutoff P w v)
        (column L (model u v f g)) P (slowLag P l i) R w ≤ E*(P:ℝ)^(-w-0.00008)

def Layers (p : ℝ) (U : ℕ) (K : ℝ) (v : Strip.Seq) :=
  ∀ w : ℝ, 0 ≤ w → w ≤ 0.00958 → ∃ M : ℝ,
    Nonempty (Bright.Layer p U (level p w) (liftJet v 2) (cutoff p w v) M K)

def Stack (p : ℝ) (v : Strip.Seq) :=
  ∃ (m : ℕ) (w : ℕ → ℝ), (m:ℝ) ≤ p^(0.000005:ℝ) ∧
    (∀ i < m, 0 ≤ w i ∧ w i ≤ 0.00958) ∧
    ∀ x, low p v x + ∑ i ∈ range m, cutoff p (w i) v x = 1

theorem Scale.change (s : Scale P U L l 0) (h₁ : 0 ≤ w) (h₂ : w ≤ 0.00958) :
    Scale P U L l w := ⟨s.toLarge,s.mesh,s.mesh_hi,s.mesh_lo,s.size,s.lower,s.upper,h₁,h₂⟩

theorem from_signed {B : ℝ} (s : Scale P U L l 0) (h : PhysicalData U P C u v f g)
    (hC : Under P C fee) (hK : Under P K fee)
    (ha : LowEstimate B) (hs : Signed P U L l C K u v f g)
    (hl : Layers P U K v) (ht : Stack P v) (hh : Continuous H)
    (hr : ∀ x, |H x-model u v f g x| ≤ (P:ℝ)^(-2.18:ℝ)) :
    mass P L H (fun _ => 1) ≤ 1+(B+2)*(1+(L:ℝ)/kStar P)*residualScale P := by
  obtain ⟨m,w,hm,hw,he⟩ := ht
  have hp := s.toLarge
  have hc : Continuous (model u v f g) :=
    continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  refine total_cost hp (replace s hh hc hr)
    (split_mass (m:=m) (W:=fun i => cutoff P (w i) v) hc
      (h.weight_cont 0).1 (fun i _ => (h.weight_cont _).2) he P L)
    (ha hp h hC) (sum_cost s hm ?_)
  intro i hi
  obtain ⟨h₁,h₂⟩ := hw i hi
  obtain ⟨M,⟨d⟩⟩ := hl _ h₁ h₂
  obtain ⟨cls,R,E,hR,hc',hE,hb⟩ := hs _ h₁ h₂ M d
  exact high_rows (s.change h₁ h₂) h hC d hK cls (h.cutoff_periodic _) hR hc' hE
    (target_spec _ _) hb

end KAM.III.Cells
