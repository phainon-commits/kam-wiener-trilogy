import KAM.III.CellActual
import KAM.III.CellJoint

/-! Uniform readiness of all analytic and power bounds. -/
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


structure Prepared (p R : ℝ) : Prop extends Large p where
  strict : 1 < p
  price : Under p jetCost 0.001
  ready : Slow.CoarseReady p
  endpoint : Under p endpointCost fee
  count : Under p R fee
  levels : ∀ {U : ℕ} {u v f g : Strip.Seq}, p^(0.5:ℝ) ≤ 2*U →
    PhysicalData U p endpointCost u v f g → Layers p U R v ∧ Stack p v

theorem prepared_late : ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ p : ℝ in atTop, Prepared p R := by
  obtain ⟨K,hK,h⟩ := Bright.physical_layers_eventually
  let R := max 44 (29*K)
  have hr : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 44).trans (le_max_left _ _)
  have hp : 0 < fee := by norm_num [fee]
  have hu := Under.late (zero_le_one.trans endpointCost_ge) hp
  have hc := Under.late (zero_le_one.trans hr) hp
  have hj := Under.late jetCost_pos.le (by norm_num : (0:ℝ) < 0.001)
  refine ⟨R,hr,?_⟩
  filter_upwards [large_late,eventually_gt_atTop (1:ℝ),hj,Slow.ready_late,hu,hc,
    h endpointCost,Bright.dyadic_layers_eventually endpointCost] with p hl h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨hl,h₁,h₂,h₃,h₄,h₅,?_⟩
  intro U u v f g hU d
  constructor
  · intro w hw _
    exact ⟨_,h₆ hw (by linarith) d.jets (d.fast_upper hl h₄)⟩
  obtain ⟨m,w,hm,hw,he⟩ := h₇
  exact ⟨m,w,hm,hw,he _ d.jets.sharp⟩

end KAM.III.Cells
