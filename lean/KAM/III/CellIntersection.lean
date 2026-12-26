import KAM.III.CellTrace

/-! The signed lag kernel on a clipped arc. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


theorem wave_diff (a b : ℝ) : waveR a * conj (waveR b) = waveR (a-b) := by
  have h : waveR a = waveR (a-b)*waveR b := by rw [← waveR_add,sub_add_cancel]
  rw [h,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,waveR_norm]
  simp

namespace Arc
variable (I : Arc U) (A H : ℝ → ℝ)

def overlap (s : ℝ) := Set.Ioc I.left I.right ∩ Set.Ioc (I.left-s) (I.right-s)

def lo (s : ℝ) := max I.left (I.left-s)
def hi (s : ℝ) := max (I.lo s) (min I.right (I.right-s))

theorem lo_le_hi (s : ℝ) : I.lo s ≤ I.hi s := le_max_left .. 

theorem overlap_eq (s : ℝ) : I.overlap s = Set.Ioc (I.lo s) (I.hi s) := by
  rw [overlap,Set.Ioc_inter_Ioc]
  unfold hi lo
  rcases le_total (max I.left (I.left-s)) (min I.right (I.right-s)) with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,Set.Ioc_eq_empty (not_lt.mpr h),Set.Ioc_self]

def diff (H : ℝ → ℝ) (n : ℤ) (δ : ℝ) (u : ℝ) :=
  H (u+node U n+δ)-H (u+node U n)

def kernel (n : ℤ) (δ s : ℝ) (u : ℝ) : ℂ :=
  (A (u+s):ℂ)*A u * waveR (diff (U:=U) H n δ u)

theorem shifted (n ν : ℤ) (δ u : ℝ) :
    I.trace A H (n+ν) (u+node U n+δ) * conj ((A u:ℂ)*waveR (H (u+node U n))) =
    (Set.Ioc (I.left-(δ-node U ν)) (I.right-(δ-node U ν))).indicator
      (kernel (U:=U) A H n δ (δ-node U ν)) u := by
  rw [trace,clip,node_add]
  have he : u+node U n+δ ∈ Set.Ioc (I.left+(node U n+node U ν)) (I.right+(node U n+node U ν)) ↔
      u ∈ Set.Ioc (I.left-(δ-node U ν)) (I.right-(δ-node U ν)) := by
    simp only [Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  by_cases hx : u ∈ Set.Ioc (I.left-(δ-node U ν)) (I.right-(δ-node U ν))
  · rw [Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx,map_mul,Complex.conj_ofReal,
      show u+node U n+δ-(node U n+node U ν)=u+(δ-node U ν) by ring,kernel,diff,← wave_diff]
    ring
  rw [Set.indicator_of_notMem (mt he.mp hx),Set.indicator_of_notMem hx,zero_mul]

theorem matched (hU : 0 < U) (hn : n ∈ cells U) (ν : ℤ) (δ : ℝ) :
    cross 1 (fun x => I.trace A H (n+ν) (x+δ)) (I.trace A H n) =
    ∫ u in I.lo (δ-node U ν)..I.hi (δ-node U ν), kernel (U:=U) A H n δ (δ-node U ν) u := by
  rw [I.pairing A H hU hn]
  simp_rw [I.shifted A H n ν δ]
  rw [intervalIntegral.integral_of_le I.order,setIntegral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (I.lo_le_hi _),← I.overlap_eq]
  rfl

end Arc
end KAM.III.Cells
