import KAM.III.FlowJetEndpoints
import KAM.III.FlowEndpointUnits

/-! The physical endpoint bounds on the exact pair of analytic lifts. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g


theorem endpoints :
    EndpointJets (slowLift ω K f) (keep (h.U (j+1)) ξ) (h.U (j+1)) (h.P (j+1)) endpointCost := by
  let U := h.U (j+1)
  let p := (h.P (j+1):ℝ)
  have w := passage_of_stage s b
  have a := s.inputs b g
  have hV := w.scale
  have hp := b.pos
  have hK : (K:ℝ) ≤ U := by
    have hh : 2*High.H p ≤ p^(0.5:ℝ) :=
      ((b.two.mul (Under.power b.one 0.49999)).relax (by norm_num [slack])).le
    have hv : p^(0.5:ℝ) ≤ 2*U := root_P h _
    exact s.Ku.trans (by linarith)
  have hS := Relative.width_pos s.Kpos
  obtain ⟨hc,h₁,h₂,h₃,h₄⟩ := endpoint_costs
  refine ⟨endpointCost_ge, lift_jet_diff (reach_pos s.Lpos) (a.proj.plain hV).1,
    slope_jet_diff hS (unstrip a.slow).1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have he := ((a.proj.jets hV a.start) 1 (by decide) x).trans
      (first_small b (Under.pair h _) s.ht s.one)
    simp only [evalJet, fourierJet_succ, fourierJet_zero,abs_le] at he
    rw [liftJet,physicalSlope]
    constructor <;> linarith
  · intro k hk x
    exact (fast_jets s b g (k+2) (by omega) x).trans
      (fast_scale_seven b.one hV (by exact_mod_cast (h.P_bounds (j+1)).1) s.ht s.one hk)
  · intro x
    have he := abs_le.mp (a.slow.value_le hS.le x)
    rw [slope_jet_zero,physicalSlope]
    unfold value at he
    constructor <;> linarith
  · intro x
    rw [slope_jet_one]
    exact (a.first.value_le hS.le x).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  · intro k hk x
    exact (slow_scaled_jet s.Kpos hK hp a.second hk x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))
  · intro x
    have he := basic_jets s b g (by decide : 2 ≤ 2) (by decide) x
    rw [show (((2:ℕ):ℝ)-r+4)/2 = (0.495:ℝ) by norm_num [r]] at he
    have hB : 0 ≤ basicCost 2 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact he.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB s.one).trans h₃) (by positivity))
  · intro x
    have he := basic_jets s b g (by decide : 2 ≤ 3) (by decide) x
    rw [show (((3:ℕ):ℝ)-r+4)/2 = (0.995:ℝ) by norm_num [r]] at he
    have hB : 0 ≤ basicCost 3 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact he.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB s.one).trans h₄) (by positivity))

end KAM.III.Flow
