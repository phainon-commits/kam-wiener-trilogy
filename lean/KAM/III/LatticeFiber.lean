import KAM.I.Arithmetic
import KAM.I.Spacing
import KAM.I.WienerProject
import KAM.II.ResidueSum

/-! The number of quotient blocks and their internal spacing. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

def bucket (U : ℕ) (i : ℤ) : ℤ := i / U

theorem bucket_span (hu : 0 < U) (he : bucket U i = bucket U k) : (i-k).natAbs < U := by
  have hp : 0 < (U:ℤ) := by exact_mod_cast hu
  have ha := Int.emod_add_mul_ediv i (U:ℤ)
  have hb := Int.emod_add_mul_ediv k (U:ℤ)
  unfold bucket at he
  rw [he] at ha
  have hi := Int.emod_nonneg i hp.ne'
  have hj := Int.emod_nonneg k hp.ne'
  have hh := Int.emod_lt_of_pos i hp
  have hl := Int.emod_lt_of_pos k hp
  omega

theorem bucket_range (hu : 0 < U) {B : ℝ} (hi : |(i:ℝ)| ≤ B) :
    bucket U i ∈ Wiener.indices ⌊B/U+1⌋₊ := by
  have hp : 0 < (U:ℤ) := by exact_mod_cast hu
  have he : (i:ℝ) = (i%(U:ℤ):ℤ)+(U:ℝ)*((bucket U i:ℤ):ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv i (U:ℤ)).symm
  have hr : (0:ℝ) ≤ (i%(U:ℤ):ℤ) := by exact_mod_cast Int.emod_nonneg i hp.ne'
  have ht : ((i%(U:ℤ):ℤ):ℝ) < U := by exact_mod_cast Int.emod_lt_of_pos i hp
  rw [Wiener.mem_indices]
  apply Nat.le_floor
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_le]
  have hpos : 0 < (U:ℝ) := by exact_mod_cast hu
  constructor
  · rw [neg_le,← sub_le_iff_le_add,le_div_iff₀ hpos]
    linarith [(abs_le.mp hi).1]
  · rw [← sub_le_iff_le_add,le_div_iff₀ hpos]
    linarith [(abs_le.mp hi).2]

theorem bucket_count (_hu : 0 < U) {B : ℝ} (hb : 0 ≤ B) :
    ((Wiener.indices ⌊B/U+1⌋₊).card:ℝ) ≤ 2*(B/U)+3 := by
  let a := ⌊B/U+1⌋₊
  have he : (Wiener.indices a).card = 2*a+1 := by rw [Wiener.indices,Int.card_Icc]; omega
  have ha : (a:ℝ) ≤ B/U+1 := Nat.floor_le (by positivity)
  rw [he]
  push_cast
  linarith

theorem bucket_space (s : Finset ℤ) {n : ℤ} (he : ∀ i ∈ s, bucket w.P i = n)
    (hz : ∀ i ∈ s, 1 ≤ (w.P:ℝ)*chord ω i) :
    (∑ i ∈ s, (chord ω i)⁻¹^2) ≤ 4*((w.P:ℝ)*(2*Real.pi))^2 := by
  refine spaced_chords ω s w.Ppos hz ?_
  intro i hi k hk hne
  have hx := bucket_span w.u.hq ((he i hi).trans (he k hk).symm)
  have ht := w.chord_before (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hx
  rw [chord_abs] at ht
  exact (by norm_num : (1:ℝ) ≤ 2).trans ht

theorem blocks_space (s : Finset ℤ) {B : ℝ} (hb : 0 ≤ B) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ B)
    (hz : ∀ i ∈ s, 1 ≤ (w.P:ℝ)*chord ω i) :
    (∑ i ∈ s, (chord ω i)⁻¹^2) ≤ (2*(B/w.P)+3)*(4*((w.P:ℝ)*(2*Real.pi))^2) := by
  let t := Wiener.indices ⌊B/w.P+1⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := bucket w.P) (t := t)
    (fun _ hi => bucket_range w.u.hq (hs _ hi))]
  refine (Finset.sum_le_sum (fun n _ => bucket_space (w := w) _
    (n := n) (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => hz i (Finset.mem_filter.mp hi).1))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (bucket_count w.u.hq hb) (by positivity)

end KAM.III.Lattice
