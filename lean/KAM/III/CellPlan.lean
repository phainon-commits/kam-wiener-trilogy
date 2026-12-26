import KAM.III.CellClass

/-! Choice of blocks, class masks and the nearby translation grid. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}


def width (P : ℕ) := ⌊(P:ℝ)^(0.43:ℝ)⌋₊

def blocks (P U : ℕ) := range (U / width P + 1)

def stop (P U b : ℕ) := min U (b*width P)

def portion (P U b : ℕ) :=
  Ico (stop P U b : ℤ) (stop P U (b+1) : ℤ)

def expanded (P U b : ℕ) :=
  Ico ((stop P U b : ℤ)-width P) (stop P U (b+1) : ℤ)

def mask (P U b : ℕ) (cls : ℤ → Fin 8) (i : Fin 8) :=
  (portion P U b).filter (fun n => cls n=i)

def plan (P : ℕ) (I : ι → Arc U) (cls : ℤ → Fin 8) (i : Fin 8) (k : ι×ℕ) : Chunk U where
  arc := I k.1
  members := mask P U k.2 cls i
  cover := expanded P U k.2

def layout (P U : ℕ) (T : Finset ι) := T ×ˢ blocks P U

def closeRadius (P U ν : ℕ) (C w : ℝ) :=
  C/P+C*node U ν*(P:ℝ)^(0.0484:ℝ)/(P:ℝ)^(0.5-rationalA+w)

def nearby (P U ν : ℕ) (C w : ℝ) :=
  if ν=0 then ({0} : Finset ℤ) else
    (indices P).filter (fun j => |shift P U ν j| ≤ closeRadius P U ν C w)

def nearSum (T : Finset ι) (J : ι → Chunk U) (A H : ℝ → ℝ)
    (P ν : ℕ) (C w : ℝ) :=
  ∑ i ∈ T, ‖∑ j ∈ nearby P U ν C w, ∑ n ∈ pairs (J i).members ν,
    (J i).arc.integral A H P ν j n‖

def part (T : Finset ι) (J : ι → Chunk U) (A H : ℝ → ℝ)
    (P D : ℕ) (C w : ℝ) :=
  (∑ ν ∈ Ico 1 D, nearSum T J A H P ν C w)/(D:ℝ)

theorem nearby_subset {ν : ℕ} {C : ℝ} : nearby P U ν C w ⊆ indices P := by
  unfold nearby
  split
  · simp [indices]
  exact filter_subset ..

end KAM.III.Cells
