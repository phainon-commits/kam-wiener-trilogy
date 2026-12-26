import KAM.III.PairQuietEndpoints
import KAM.III.CellCarrier

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Moment KAM.III.Lattice

def cellPhase (u v J B : Seq) (L : ℝ) (x : ℝ) :=
  L*(liftJet u 0 (liftJet v 0 x)+value J x+value B x)

def cellSlope (u v J B : Seq) (L : ℝ) (x : ℝ) :=
  L*(liftJet u 1 (liftJet v 0 x)*liftJet v 1 x+evalJet J 1 x+evalJet B 1 x)

def cellCurvature (u v J B : Seq) (L : ℝ) (x : ℝ) :=
  L*(liftJet u 2 (liftJet v 0 x)*(liftJet v 1 x)^2+
    liftJet u 1 (liftJet v 0 x)*liftJet v 2 x+evalJet J 2 x+evalJet B 2 x)

theorem cellSignal {u v J B : Seq} {U P C L ρ : ℝ} (hu : Strip.Mem ρ u) (hJ : Strip.Mem ρ J)
    (hB : Strip.Mem ρ B) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (ht : EndpointJets u v U P C) (hp : 1 ≤ P)
    (hj : ∀ x, |iteratedDeriv 2 (value J) x| ≤ 1)
    (hb : ∀ x, |iteratedDeriv 2 (value B) x| ≤ 1)
    (hbound : L*(6*C+2)*P^(0.495:ℝ) ≤ P^(2.011:ℝ)) :
    Cells.Signal P (cellPhase u v J B L) (cellSlope u v J B L) (cellCurvature u v J B L) := by
  have hU₀ (x : ℝ) : HasDerivAt (liftJet u 0) (liftJet u 1 x) x := lift_jet_diff hρ hu 0 x
  have hJ₀ (x : ℝ) : HasDerivAt (value J) (evalJet J 1 x) x := by
    have he : evalJet J 0 = value J := funext fun y => by
      simp only [evalJet, fourierJet_zero, value]
    rw [← he]
    exact evalJet_hasDeriv hρ hJ 0 x
  have hB₀ (x : ℝ) : HasDerivAt (value B) (evalJet B 1 x) x := by
    have he : evalJet B 0 = value B := funext fun y => by
      simp only [evalJet, fourierJet_zero, value]
    rw [← he]
    exact evalJet_hasDeriv hρ hB 0 x
  have h₁ (x : ℝ) : HasDerivAt (liftJet u 1) (liftJet u 2 x) x := ht.dA 0 x
  have hC (x : ℝ) : HasDerivAt (cellSlope u v J B L) (cellCurvature u v J B L x) x := by
    have hA := (h₁ _).comp x (ht.dψ 0 x)
    have hD := (hA.mul (ht.dψ 1 x)).add (evalJet_hasDeriv hρ hJ 1 x) |>.add (evalJet_hasDeriv hρ hB 1 x)
    have heq : liftJet u 2 (liftJet v 0 x)*liftJet v 1 x*liftJet v 1 x+
        liftJet u 1 (liftJet v 0 x)*liftJet v 2 x =
        liftJet u 2 (liftJet v 0 x)*(liftJet v 1 x)^2+
        liftJet u 1 (liftJet v 0 x)*liftJet v 2 x := by ring
    simpa only [cellSlope,cellCurvature,Function.comp_apply,Pi.add_def,Pi.mul_apply,heq] using!
      hD.const_mul L
  refine ⟨?_,hC,?_,?_⟩
  · intro x
    have hA := (hU₀ _).comp x (ht.dψ 0 x)
    simpa only [cellPhase,cellSlope,Function.comp_apply,Pi.add_def] using!
      (((hA.add (hJ₀ x)).add (hB₀ x)).const_mul L)
  · unfold cellCurvature
    have h₀ : Continuous (liftJet v 0) := continuous_iff_continuousAt.mpr fun x => (ht.dψ 0 x).continuousAt
    have hV₁ : Continuous (liftJet v 1) := continuous_iff_continuousAt.mpr fun x => (ht.dψ 1 x).continuousAt
    have hV₂ : Continuous (liftJet v 2) := continuous_iff_continuousAt.mpr fun x => (ht.dψ 2 x).continuousAt
    have hU₁ : Continuous (liftJet u 1) := continuous_iff_continuousAt.mpr fun x => (ht.dA 0 x).continuousAt
    have hU₂ : Continuous (liftJet u 2) := continuous_iff_continuousAt.mpr fun x => (ht.dA 1 x).continuousAt
    have hJ₂ : Continuous (evalJet J 2) := continuous_iff_continuousAt.mpr fun x =>
      (evalJet_hasDeriv hρ hJ 2 x).continuousAt
    have hB₂ : Continuous (evalJet B 2) := continuous_iff_continuousAt.mpr fun x =>
      (evalJet_hasDeriv hρ hB 2 x).continuousAt
    exact continuous_const.mul (((((hU₂.comp h₀).mul (hV₁.pow 2)).add
      ((hU₁.comp h₀).mul hV₂)).add hJ₂).add hB₂)
  · intro x
    have hj' := hj x
    have hb' := hb x
    unfold value at hj' hb'
    rw [iteratedDeriv_evalJet hρ hJ] at hj'
    rw [iteratedDeriv_evalJet hρ hB] at hb'
    have hP := Real.one_le_rpow hp (by norm_num : (0:ℝ)≤0.495)
    have hP' := Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.0484:ℝ)≤0.495)
    have hC' : 0 ≤ C := zero_le_one.trans ht.positive
    have hSlow := (ht.first (liftJet v 0 x)).trans (mul_le_mul_of_nonneg_left hP' hC')
    have hv : |liftJet v 1 x| ≤ 2 := abs_le.mpr ⟨by linarith [(ht.psi x).1],(ht.psi x).2⟩
    have hu : |liftJet u 1 (liftJet v 0 x)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(show 1/2 ≤ liftJet u 1 (liftJet v 0 x) from (ht.slope (liftJet v 0 x)).1)],(ht.slope (liftJet v 0 x)).2⟩
    have h₁ : |liftJet u 2 (liftJet v 0 x)*(liftJet v 1 x)^2| ≤ C*P^(0.495:ℝ)*4 := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul hSlow (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
        (by positivity) (by positivity)
    have h₂ : |liftJet u 1 (liftJet v 0 x)*liftJet v 2 x| ≤ 2*(C*P^(0.495:ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul hu (ht.sharp x) (abs_nonneg _) (by norm_num)
    unfold cellCurvature
    rw [abs_mul,abs_of_nonneg hL]
    apply le_trans _ hbound
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL
    refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add h₁ h₂)) hj')) hb')).trans ?_
    nlinarith only [hP]

end KAM.III.History
