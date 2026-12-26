import KAM.III.CellChart

/-! Consequences of the absolute physical estimates used at every sufficiently late scale. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem physical_ready (hp : Large p) (hU : Under p U 0.5)
    (hcost : Under p (jetCost*t) 0.001)
    (hg : Physical U ω p t g) (x : ℝ) :
    |iteratedDeriv 1 (value g) x| ≤ p^(-0.8:ℝ) ∧ |iteratedDeriv 2 (value g) x| ≤ 1 := by
  have hcut (k : ℕ) (hk : k ≤ 3) :
      Under p |iteratedDeriv k (value g) x| (0.001+0.5*(k+2:ℕ)+ -2.5049499) := by
    have he := hg.jets k hk x
    rw [High.gamma,show jetCost*(U:ℝ)^(k+2)*(t*(High.H p)^(-r)) =
      jetCost*t*(U:ℝ)^(k+2)*((High.H p)^(-r)) by ring] at he
    have hh : Under p (High.H p ^ (-r)) (-2.5049499) := by
      have hv := Under.gamma hp.one (by norm_num : (0:ℝ) ≤ 1) le_rfl
      simpa only [High.gamma,one_mul] using hv
    exact ((hcost.mul (hU.pow (k+2))).mul hh).lower (abs_nonneg _) he
  exact ⟨((hcut 1 (by decide)).relax (by norm_num)).le,(hcut 2 (by decide)).small (by norm_num)⟩

theorem physical_from_strips (hp : Large p) (hU : Under p U 0.5)
    (h : EndpointJets u v U p C) (hcost : Under p (jetCost*t) 0.001)
    (hu : ∀ x, HasDerivAt (liftJet u 0) (slopeJet u 0 x) x)
    (hv : ∀ i : ℤ, Function.Periodic (value v) (node U i))
    (hρ : 0 < ρ) (hf : Mem ρ f) (hg : Mem ρ g)
    (ht : Transmission U p f) (hd : Physical U ω p t g) :
    PhysicalData U p C u v f g :=
  physical_data hp h hu hv hρ hf hg ht
    (fun x => (physical_ready hp hU hcost hd x).1) (fun x => (physical_ready hp hU hcost hd x).2)

end KAM.III.Cells
