import KAM.III.CellModel

/-! Construction from the analytic strip data; no differentiability is inferred from a size bound alone. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem jet_cont (hρ : 0 < ρ) (hf : Mem ρ f) (n : ℕ) :
    Continuous (evalJet f n) :=
  continuous_iff_continuousAt.mpr fun x => (evalJet_hasDeriv hρ hf n x).continuousAt

theorem EndpointJets_curvature (h : EndpointJets u v U p C) :
    Continuous (curvature u v) := by
  have hv (j : ℕ) : Continuous (liftJet v j) :=
    continuous_iff_continuousAt.mpr fun x => (h.dψ j x).continuousAt
  have ha (j : ℕ) : Continuous (slopeJet u j) :=
    continuous_iff_continuousAt.mpr fun x => (h.dA j x).continuousAt
  exact (((ha 1).comp (hv 0)).mul ((hv 1).pow 2)).add (((ha 0).comp (hv 0)).mul (hv 2))

theorem physical_data (hp : Large p) (h : EndpointJets u v U p C)
    (hu : ∀ x, HasDerivAt (liftJet u 0) (slopeJet u 0 x) x)
    (hv : ∀ i : ℤ, Function.Periodic (value v) (node U i))
    (hρ : 0 < ρ) (hf : Mem ρ f) (hg : Mem ρ g)
    (hr : Transmission U p f)
    (hg₁ : ∀ x, |iteratedDeriv 1 (value g) x| ≤ p^(-0.8:ℝ))
    (hg₂ : ∀ x, |iteratedDeriv 2 (value g) x| ≤ 1) :
    PhysicalData U p C u v f g := by
  have hid (n : ℕ) (m : Strip.Seq) (hm : Mem ρ m) :
      iteratedDeriv n (value m) = evalJet m n := iteratedDeriv_evalJet hρ hm n
  refine ⟨h,hu,hv,?_,?_,?_,?_,?_⟩
  · intro x
    exact (((hu _).comp x (h.dψ 0 x)).add (value_deriv hρ hf x)).add (value_deriv hρ hg x)
  · intro x
    exact ((principal_deriv h x).add (evalJet_hasDeriv hρ hf 1 x)).add (evalJet_hasDeriv hρ hg 1 x)
  · exact ((EndpointJets_curvature h).add (jet_cont hρ hf 2)).add (jet_cont hρ hg 2)
  · intro x
    rw [velocity,add_assoc,add_sub_cancel_left,← hid 1 f hf,← hid 1 g hg]
    refine (abs_add_le ..).trans ((add_le_add (hr.first x) (hg₁ x)).trans ?_)
    rw [← two_mul]
    exact ((hp.two.mul (hp.power _)).relax (by norm_num [fee])).le
  · intro x
    rw [accel,add_assoc,add_sub_cancel_left,← hid 2 f hf,← hid 2 g hg]
    refine (abs_add_le ..).trans ((add_le_add (hr.second x) (hg₂ x)).trans ?_)
    norm_num
    exact (hp.two.relax (by norm_num [fee])).le

end KAM.III.Cells
