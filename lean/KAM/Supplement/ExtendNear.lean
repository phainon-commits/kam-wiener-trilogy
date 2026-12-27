import KAM.Supplement.WideReady
import KAM.III.FlowUniform
import KAM.III.CellBoundary
import KAM.III.CellHigh
import KAM.III.CentralBase

/-! Uniform central and signed estimates for a retained sequence. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open Filter

theorem next_topR (h : ReadyPairs hw) : Tendsto (fun i : ℕ => (h.P (i+1):ℝ)) atTop atTop :=
  h.p_top.comp (tendsto_add_atTop_nat 1)

end KAM.III.Flow

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

def NearLawR (d : ReadyPairs hw) (C R Creg : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop,
    ∀ {L : ℕ} {l t : ℝ} {u v f g : Strip.Seq},
    Scale (d.P (j+1)) (d.U (j+1)) L l 0 →
    Actual (d.U (j+1)) ω (d.P (j+1)) t C u v f g →
    SlowSource ω (d.P (j+1)) Creg u →
    Signed (d.P (j+1)) (d.U (j+1)) L l C R u v f g

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

def NearAtR (d : ReadyPairs hw) (C R : ℝ) (j : ℕ) :=
  ∀ {L : ℕ} {l t : ℝ} {u v f g : Strip.Seq},
    Scale (d.P (j+1)) (d.U (j+1)) L l 0 →
    Actual (d.U (j+1)) ω (d.P (j+1)) t endpointCost u v f g →
    SlowSource ω (d.P (j+1)) C u →
    Signed (d.P (j+1)) (d.U (j+1)) L l endpointCost R u v f g

end KAM.III.Cells

namespace KAM.III
open I I.Strip II Filter
open Wiener (X proj)

variable {ω : ℝ} {hw : Irrational ω}

def CentralLawR (h : ReadyPairs hw) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ L : ℕ,
    h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) → ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 G)) ≤
        1+C*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)

def CentralThinR (h : ReadyPairs hw) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ L : ℕ,
    h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) → ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 G)) ≤
        1+C*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)

theorem CentralLawR.thinR {h : ReadyPairs hw} (a : CentralLawR h) : CentralThinR h := by
  obtain ⟨t,C,ht,hC,ha⟩ := a
  refine ⟨t,C,ht,hC,?_⟩
  filter_upwards [ha] with j hj
  intro L hL hu G hp hg
  exact (projected_le_central ..).trans (hj L hL hu G hp hg)

end KAM.III
