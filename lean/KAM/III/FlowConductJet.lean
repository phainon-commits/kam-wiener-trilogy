import KAM.III.FlowMismatch
import KAM.III.MomentRecipJet
import KAM.III.MomentProductJet
import KAM.III.MomentExtra

/-! Differentiating the inverse of the true two-endpoint slope product once. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

variable (s : Entry u ξ Z U ρ σ q p x y z m n)
include s
namespace Entry

theorem derivative_coefficient (hτ : 0 < τ) (ht : τ < ρ)
    (hprice : m*(1+τ⁻¹*x) ≤ U) (ω : ℝ) :
    Control 5 U (ρ-τ) (D (conduct ω u ξ)) (16*(U:ℝ)) := by
  have hR := sub_pos.mpr ht
  have hL : ρ-τ ≤ ρ := sub_le_self _ hτ.le
  have hξ := s.chart.lower s.scale le_rfl hL
  have hd := s.chart.derivative s.scale hτ
  have hz := hξ.plain s.scale
  have hu := hd.plain s.scale
  have he : ρ-τ + size (ρ-τ) ξ ≤ σ :=
    (add_le_add hL hz.2).trans s.room'
  have h₁ := (unstrip (s.slow.restrict_strip he)).1
  have h₂ := (unstrip (s.first.restrict_strip he)).1
  have h₃ := chain_rule hR hz.1 hu.1 h₁ h₂
  have hw : Regular (scaled 5 U (ρ-τ)) := scaled_good s.scale hR.le
  have h₄ : Control 5 U (ρ-τ) (compose (D (D u)) ξ) m := by
    refine scale_comp s.scale hR.le ?_ s.first hξ
    push_cast
    linarith only [hL,s.room]
  have hs : Control 5 U (ρ-τ) (Newton.slope ξ) (1+τ⁻¹*x) := (unit_bound hw).add hd hw.pos
  apply Bound.dual_jet hR s.scale ω (s.slopeA.lower s.scale le_rfl hL)
  rw [h₃]
  exact (h₄.mul hs hw).weaken hprice

theorem conduct_jets (hτ : 0 < τ) (ht : τ < ρ)
    (hprice : m*(1+τ⁻¹*x) ≤ U) (ω : ℝ) :
    Jets 6 (2*Real.pi*U) (conduct ω u ξ) 16 := by
  have hv := s.scale
  have hs : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  refine (((s.full_coefficient ω).jets hv s.start).weaken (by positivity) (by norm_num : (4:ℝ) ≤ 16)).extend ?_
  intro t
  rw [evalJet,fourierJet_succ_comm]
  have h := (s.derivative_coefficient hτ ht hprice ω).physical s.scale (sub_nonneg.mpr ht.le)
    (by norm_num : 5 ≤ 5) t
  refine h.trans ?_
  rw [pow_succ _ 5, mul_assoc _ (2*Real.pi*U)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hv.le hs) (by norm_num)

end Entry
end KAM.III.Flow
