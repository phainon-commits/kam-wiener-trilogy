import KAM.III.CellPlan

/-! Local restrictions on each translated overlap for a nonstationary shift. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


def common (I : Arc U) (t x : ℝ) : Prop :=
  x ∈ Set.Icc I.left I.right ∧ x+t ∈ Set.Icc I.left I.right

def Far (I : Arc U) (p : ℝ) (G B : ℝ → ℝ) (n : ℤ) (δ t : ℝ) :=
  ∀ x, common I t x →
    p^(1.99:ℝ)* |t| ≤ |Arc.diff (U:=U) G n δ x| ∧
    |Arc.diff (U:=U) B n δ x| ≤ p^(2.512:ℝ)* |t|+p^(1.717:ℝ)

def Away (J : Chunk U) (P D : ℕ) (G B : ℝ → ℝ) (C w : ℝ) :=
  ∀ ν ∈ range D, ∀ j ∈ indices P, j ∉ nearby P U ν C w →
    ∀ n ∈ pairs J.members ν, Far J.arc P G B n (node P j) (shift P U ν j)

theorem common_le (h : common I t x) : |t| ≤ I.right-I.left := by
  exact abs_le.mpr (by constructor <;> linarith only [h.1.1,h.1.2,h.2.1,h.2.2])

theorem Arc.mutual (h : I.lo t < I.hi t) (hx : x ∈ Set.Icc (I.lo t) (I.hi t)) : common I t x := by
  have he := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hm := hx.2
  rw [hi,max_eq_right he.le] at hm
  have hl := max_le_iff.mp hx.1
  have hu := le_min_iff.mp hm
  exact ⟨⟨hl.1,hu.1⟩,by constructor <;> linarith only [hl.2,hu.2]⟩

theorem Arc.void (I : Arc U) (ht : I.right-I.left < |shift P U ν j|) (A H : ℝ → ℝ) (n : ℤ) :
    I.integral A H P ν j n = 0 := by
  have he : I.lo (shift P U ν j) = I.hi (shift P U ν j) := by
    refine (I.lo_le_hi _).eq_or_lt.resolve_right ?_
    intro h
    exact ht.not_ge (common_le (Arc.mutual h ⟨le_rfl,h.le⟩))
  rw [integral,he,intervalIntegral.integral_same]

theorem derivative_diff (n : ℤ) (δ : ℝ) (U : ℕ)
    (h : ∀ x, HasDerivAt H (G x) x) (x : ℝ) :
    HasDerivAt (Arc.diff (U:=U) H n δ) (Arc.diff (U:=U) G n δ x) x :=
  (((h _).comp_add_const (x+node U n) δ).comp_add_const x (node U n)).sub
    ((h _).comp_add_const x (node U n))

theorem continuous_diff (n : ℤ) (δ : ℝ) (U : ℕ) (h : Continuous H) :
    Continuous (Arc.diff (U:=U) H n δ) := by
  have hc : Continuous (fun x => x+node U n) := continuous_id.add continuous_const
  exact (h.comp (hc.add continuous_const)).sub (h.comp hc)

end KAM.III.Cells
