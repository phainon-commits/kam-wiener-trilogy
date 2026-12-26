import KAM.III.CellField

/-! Periodization of a compact trace at the sampling period, using precisely P points. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


def step (P : ℕ) : ℝ := (P:ℝ)⁻¹
def node (P : ℕ) (i : ℤ) := (i:ℝ)*step P
def pack (P : ℕ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ q ∈ range P, F (x+node P q)

theorem step_pos (hp : 0 < P) : 0 < step P := inv_pos.mpr (Nat.cast_pos.mpr hp)
theorem node_eq (i : ℤ) (P : ℕ) : node P i = (i:ℝ)/P := (div_eq_mul_inv ..).symm

theorem node_add (i j : ℤ) (P : ℕ) : node P (i+j) = node P i+node P j := by
  simp [node,add_mul]

theorem last_node (hp : 0 < P) : node P P = 1 := by
  rw [node_eq,Int.cast_natCast,div_self (by positivity)]

theorem Field.fold (h : Field F) (P : ℕ) : Field (pack P F) :=
  Field.total (J:=range P) (f:=fun q x => F (x+node P q)) (fun q _ => h.shift (node P q))

theorem pack_integral (hp : 0 < P) (h : Field F) :
    (∫ y in (0:ℝ)..step P, pack P F y) = ∫ x in (0:ℝ)..1, F x := by
  let A := fun q : ℕ => node P q
  have hq (q : ℕ) : A (q+1) = step P + node P q := by
    simp [A,node,add_mul,add_comm]
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a:=A) (n:=P) (fun q _ => h.integrate (A q) (A (q+1)))
  rw [show A 0 = 0 by simp [A,node],show A P = 1 from last_node hp] at he
  unfold pack
  rw [intervalIntegral.integral_finsetSum (s:=range P) (fun q _ => (h.shift (node P q)).integrate _ _)]
  refine (sum_congr rfl ?_).trans he
  intro q _
  rw [intervalIntegral.integral_comp_add_right F,zero_add,hq]

theorem wave_node (hp : 0 < P) (hi : (P:ℤ) ∣ i) (k : ℤ) :
    wave i (node P k) = 1 := by
  obtain ⟨j,rfl⟩ := hi
  rw [← wave_one (j*k)]
  unfold wave
  congr 1
  rw [node_eq,mode,mode]
  push_cast
  have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

def moment (F : ℝ → ℂ) (k : ℤ) : ℂ := ∫ x in (0:ℝ)..1, F x*wave (-k) x

theorem moment_fold (hp : 0 < P) (h : Field F) (hi : (P:ℤ) ∣ i) :
    moment F i = ∫ x in (0:ℝ)..step P, pack P F x*wave (-i) x := by
  rw [moment,← pack_integral hp (h.product (Field.char (-i)))]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [pack,pack,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_add,wave_translate,wave_node hp (dvd_neg.mpr hi),mul_one]

end KAM.III.Cells
