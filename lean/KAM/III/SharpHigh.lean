import KAM.III.SharpLow
import KAM.III.SharpApprox

/-! A prefix at and above the large jump, including every future window. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def volume (Q L : ℕ) := (Q:ℝ)^(2-r)*(L:ℝ)^r

def prefactor : ℝ := spacingConstant*(4*8^r)

theorem prefactor_pos : 0 < prefactor := by
  have := spacingConstant_pos
  unfold prefactor
  positivity

theorem volume_pos (hq : 0 < Q) (hl : 0 < L) : 0 < volume Q L := by
  unfold volume
  positivity

theorem volume_Q (hq : 0 < Q) : volume Q Q = (Q:ℝ)^2 := by
  rw [volume,← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_two]

theorem volume_cancel (hl : 0 < L) : (L:ℝ)^(-r)*volume Q L = (Q:ℝ)^(2-r) := by
  rw [volume,mul_left_comm,← Real.rpow_add (by positivity),neg_add_cancel,Real.rpow_zero,mul_one]

theorem qvolume (hq : 0 < Q) (hl : Q ≤ 8*L) : (Q:ℝ)^2 ≤ 8^r*volume Q L := by
  rw [← volume_Q hq,volume,volume,mul_left_comm,← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl)
    (by norm_num [r])) (by positivity)

theorem high_prefix (h : SparsePairs hw) {j : ℕ} (hl : h.Q j ≤ 8*L) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω L m r ∧ m^2 = prefactor*volume (h.Q j) L := by
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have ht : 0 < L := by omega
  have ht' : (0:ℝ) < L := by positivity
  have hr : 0 ≤ r := by norm_num [r]
  rw [prefactor,mul_assoc]
  apply Slow.prefix_of_point hw ht' (by unfold volume; positivity) hr
  intro i hi
  apply (future_prefix h j i hi).trans
  have hmax : max (h.Q j:ℝ) i ≤ 8*L*(1+(i:ℝ)/L) := by
    rw [mul_assoc, mul_add,mul_one,mul_div_cancel₀ _ ht'.ne']
    exact max_le (by linarith [(show (h.Q j:ℝ) ≤ 8*L by exact_mod_cast hl),Nat.cast_nonneg (α:=ℝ) i])
      (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hm := Real.rpow_le_rpow (by positivity) hmax hr
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by unfold volume; ring)

end KAM.III.Sharp
