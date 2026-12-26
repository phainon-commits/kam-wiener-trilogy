import KAM.III.SharpPathTail
import KAM.III.SharpResTest
import KAM.III.SharpDiscard
import KAM.III.PairQuietDivisor

/-! The off-lattice and high-output costs on the middle observation path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {h : SparsePairs hw}

theorem abs_nat (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem Stages.cheap (a : Stages h j) (hF : Energy F) (i : ℤ) (hi : i.natAbs ≤ stop (h.P j)) :
    away (h.P j) i*‖flat ω F i‖ ≤ (h.P j:ℝ)^2 := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  by_cases hz : i = 0
  · rw [hz,flat_norm]
    simp [chord,symbol,wave,mode,sq_nonneg]
  by_cases hd : (h.P j:ℤ) ∣ i
  · rw [away,if_pos (lattice_row hp hz hi hd),zero_mul]
    positivity
  have hl : |(i:ℝ)| ≤ (h.Q j:ℝ)/2 := by
    rw [← abs_nat]
    exact (Nat.cast_le.mpr hi).trans a.half
  have hb : 1 ≤ (h.P j:ℝ)*chord ω i :=
    History.off_lattice_divisor (CF.pair hw (h.index j+1)) hd hl
  have hc : (chord ω i)⁻¹ ≤ (h.P j:ℝ) := (inv_le_iff_one_le_mul₀ (chord_pos hw hz)).mpr
    (by simpa only [mul_comm] using hb)
  apply (mul_le_of_le_one_left (norm_nonneg _) (away_le _ _)).trans
  rw [flat_norm]
  exact (mul_le_of_le_one_right (sq_nonneg _) (hF.row i)).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (chord_pos hw hz).le) hc 2)

theorem Stages.off_rows (a : Stages h j) (hF : Energy F) (s : Finset ℤ)
    (hs : ∀ i ∈ s, i.natAbs ≤ stop (h.P j)) :
    ∑ i ∈ s, away (h.P j) i*‖flat ω F i‖ ≤ 3*stop (h.P j)*(h.P j:ℝ)^2 := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hs' : s ⊆ Wiener.indices (stop (h.P j)) := fun i hi => (Wiener.mem_indices _ _).mpr (hs i hi)
  have hh := Finset.card_le_card hs'
  rw [Wiener.indices,Int.card_Icc] at hh
  have he : s.card ≤ 3*stop (h.P j) := by have := stop_pos hp; omega
  apply (Finset.sum_le_sum (fun i hi => a.cheap hF i (hs i hi))).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (sq_nonneg _)

def offCharge := 12 + tailCharge

theorem offCharge_pos : 0 < offCharge := add_pos (by norm_num) tailCharge_pos

theorem Stages.away_bound (a : Stages h j) (hl : start (h.P j) < L)
    (hm : PrefixMajorant ω L M r) (hm' : M^2 ≤ peakFactor*(h.Q j:ℝ)^2)
    (hF : Energy F) (hb : ∀ i, mass (wide L) F i ≤ ceiling) :
    Bound (away (h.P j)) (flat ω F)
      ((offCharge*unitScale (h.P j) (h.Q j)*decay (h.P j))/(L:ℝ)^(-r)) := by
  intro s
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl' := Nat.zero_lt_of_lt hl
  let p := fun i : ℤ => i.natAbs ≤ stop (h.P j)
  rw [← Finset.sum_filter_add_sum_filter_not s p,le_div_iff₀ (by positivity),mul_comm,mul_add]
  have he := a.off_rows hF (s.filter p) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hu := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (L:ℝ)^(-r))).trans
    (lattice_decay hp hl (h.Q_bounds j).1)
  have hv := big_rows hp hl' hm hm' hb (s.filter fun i => ¬p i) (by
    intro i hi
    rw [← abs_nat]
    exact Nat.cast_le.mpr (le_of_not_ge (Finset.mem_filter.mp hi).2))
  apply (add_le_add hu ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => mul_le_of_le_one_left (norm_nonneg _) (away_le (h.P j) i))) (by positivity)).trans hv)).trans_eq
  unfold offCharge
  ring

end KAM.III.Sharp
