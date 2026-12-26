import KAM.III.RationalBandPartition
import KAM.III.SignedFineGrid

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def rationalClassCuts (p : ℝ[X]) (thresholds : Finset ℝ) : Finset ℝ :=
  thresholds.biUnion (fun t => rationalBandCuts p 0 t)

theorem rationalClassCuts_card (p : ℝ[X]) (thresholds : Finset ℝ) :
    (rationalClassCuts p thresholds).card ≤ thresholds.card*(2*p.natDegree) := by
  unfold rationalClassCuts
  have H := Finset.sum_le_sum (s := thresholds) (g := fun _ => 2*p.natDegree)
    (fun t _ => rationalBandCuts_card p 0 t)
  exact Finset.card_biUnion_le.trans (by simpa [sum_const,nsmul_eq_mul] using H)
theorem rationalClassCuts_constant {p : ℝ[X]} {thresholds : Finset ℝ} {a b x y : ℝ}
    (hcuts : ∀ z ∈ Set.Icc a b, z ∉ rationalClassCuts p thresholds)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ∀ t ∈ thresholds, |p.eval x| ≤ t ↔ |p.eval y| ≤ t := by
  intro t ht
  have H := rationalBand_on_component (p := p) (B := 0) (t := t)
    (fun z hz hz' => hcuts z hz (mem_biUnion.mpr ⟨t,ht,hz'⟩)) hx hy
  simpa only [sub_zero] using H

theorem physicalGrid_forward_overlap {U X₀ l r : ℝ} (hU : 0 < U) (ν : ℕ) :
    (physicalGrid U X₀ l r).filter (fun i => i+(ν:ℤ) ∈ physicalGrid U X₀ l r) =
      physicalGrid U X₀ l (r-(ν:ℝ)/U) := by
  have hν : 0 ≤ (ν:ℝ)/U := by positivity
  rw [physicalGrid_overlap hU (ν:ℤ)]
  simp only [Int.cast_natCast]
  rw [max_eq_left (by linarith : l-(ν:ℝ)/U ≤ l),min_eq_right (by linarith : r-(ν:ℝ)/U ≤ r)]

end KAM.III
