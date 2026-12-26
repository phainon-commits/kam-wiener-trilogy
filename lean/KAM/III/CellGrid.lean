import KAM.III.CellIntersection

/-! The common grid identity with zeros for all excluded cells. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


variable {S : Finset ℤ}

def shift (P U ν : ℕ) (j : ℤ) := node P j-node U ν

def pairs (S : Finset ℤ) (ν : ℕ) := S.filter fun n : ℤ => n+(ν:ℤ) ∈ S

namespace Arc
variable (I : Arc U) (A H : ℝ → ℝ)

def line (S : Finset ℤ) (n : ℤ) (x : ℝ) :=
  if n ∈ S then I.trace A H n x else 0

theorem line_field (S : Finset ℤ) (hA : Continuous A) (hH : Continuous H)
    (ha : ∀ x, |A x| ≤ 1) (n : ℤ) : Field (I.line A H S n) := by
  unfold line
  by_cases hn : n ∈ S
  · simpa only [if_pos hn] using I.field A H n hA hH ha
  simp only [if_neg hn]
  exact ⟨measurable_const,0,fun x => by simp⟩

theorem line_inside (hU : 0 < U) (hs : S ⊆ cells U) (n : ℤ) :
    Inside (I.line A H S n) := by
  by_cases hn : n ∈ S
  · unfold line
    simpa only [if_pos hn] using I.inside A H hU (hs hn)
  intro x _
  exact if_neg hn

def integral (P ν : ℕ) (j n : ℤ) :=
  ∫ u in I.lo (shift P U ν j)..I.hi (shift P U ν j),
    kernel (U:=U) A H n (node P j) (shift P U ν j) u

theorem grid (hp : 0 < P) (hU : 0 < U) (hs : S ⊆ cells U)
    (hA : Continuous A) (hH : Continuous H) (ha : ∀ x, |A x| ≤ 1) (ν : ℕ) :
    corr P S (I.line A H S) ν =
      ∑ j ∈ indices P, ∑ n ∈ pairs S ν, I.integral A H P ν j n := by
  rw [lag_poisson hp (I.line_field A H S hA hH ha) (I.line_inside A H hU hs)]
  refine sum_congr rfl fun j _ => ?_
  unfold pairs
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  by_cases hv : n+ν ∈ S
  · unfold line
    simp only [if_pos hn,if_pos hv]
    exact I.matched A H hU (hs hn) ν (node P j)
  simp [line,hv,cross]

end Arc
end KAM.III.Cells
