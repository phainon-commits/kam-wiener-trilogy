import KAM.III.CellScale
import KAM.III.SignedGridCount

/-! Parameters of one layer and the row halo for a finite block. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}


structure Scale (P U L : ℕ) (l w : ℝ) : Prop extends Large P where
  mesh : 0 < U
  mesh_hi : (U:ℝ) ≤ (P:ℝ)^(0.5:ℝ)
  mesh_lo : (P:ℝ)^(0.5:ℝ) ≤ 2*U
  size : (L:ℝ) = (P:ℝ)^l
  lower : 1.505-b₀ ≤ l
  upper : l ≤ alpha+0.0008
  start : 0 ≤ w
  top : w ≤ 0.00958

/- The real phase already includes the carrier L. -/
structure Signal (p : ℝ) (H G B : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt H (G x) x
  second : ∀ x, HasDerivAt G (B x) x
  regular : Continuous B
  bound : ∀ x, |B x| ≤ p^(2.011:ℝ)

theorem Signal.cont (h : Signal p H G B) : Continuous H :=
  continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt

def rowExp (l w : ℝ) := 0.498074+l-alpha+w

namespace Scale
variable (s : Scale P U L l w)
include s

theorem coarse : 1.5049 ≤ l ∧ l ≤ 1.5154 := by
  constructor
  · exact le_trans (by norm_num [b₀]) s.lower
  exact s.upper.trans (by norm_num [alpha])

theorem pos : 0 < P := Nat.cast_pos (α:=ℝ) |>.mp s.toLarge.pos

theorem length : step U ≤ (P:ℝ)^(-0.4999999:ℝ) := by
  have g := s.toLarge
  have hu : 0 < (U:ℝ) := by exact_mod_cast s.mesh
  have h : step U ≤ 2/(P:ℝ)^(0.5:ℝ) := by
    rw [step,inv_eq_one_div,div_le_div_iff₀ hu (Real.rpow_pos_of_pos g.pos _),one_mul]
    exact s.mesh_lo
  exact h.trans ((g.two.div 0.5).relax (by norm_num [fee])).le

theorem span : 0.488 ≤ rowExp l w := by
  unfold rowExp
  have ha := s.coarse.1
  unfold alpha
  linarith [s.start]

end Scale
namespace Arc

def possible (I : Arc U) (p : ℝ) (G : ℝ → ℝ) (S : Finset ℤ) (m : ℤ) :=
  ∃ n ∈ S, ∃ x ∈ Set.Icc I.left I.right,
    |G (x+node U n)-p*m| ≤ p^(1.35:ℝ)

open Classical in
def rowsOn (I : Arc U) (p : ℝ) (G : ℝ → ℝ) (S R : Finset ℤ) :=
  R.filter (I.possible p G S)

variable (I : Arc U)

theorem row_mem {m : ℤ} : m ∈ I.rowsOn p G S R ↔ m ∈ R ∧ I.possible p G S m := by
  classical
  exact mem_filter

theorem length (s : Scale P U L l w) : I.right-I.left ≤ (P:ℝ)^(-0.49:ℝ) :=
  (sub_le_self _ I.start).trans (I.last.trans (s.length.trans (s.toLarge.raise (by norm_num))))

end Arc
end KAM.III.Cells
