import KAM.III.CellUniform

/-! Deduction of the complete quarter-band estimate from the signed estimate on positive lags. -/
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


theorem central_of_near (d : SparsePairs hw)
    (near : ∀ {C R : ℝ}, Shell.Regime ω 2 1 C r → 1 ≤ R → NearLaw d endpointCost R C) :
    CentralLaw d := by
  obtain ⟨C,_,_,hc⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have reg := hc d.data
  obtain ⟨t,ht⟩ := choose_radius reg
  obtain ⟨R,hR,hr⟩ := prepared_late
  obtain ⟨B,hB,hb⟩ := low_estimate
  have he := ((late_stages d reg).and ((next_top d).eventually hr)).and (near reg hR)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  refine ⟨t,totalConstant B,ht.pos,total_pos hB,eventually_atTop.mpr ⟨J+1,?_⟩⟩
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨⟨h₁,h₂⟩,hs⟩ := hJ j (by omega)
    intro L hL hm a hf ha
    exact uniform ht (h₁.2 t ht.pos ht.fast) h₁.1 h₂ hs hB hb hL hm ha hf

end KAM.III.Cells
