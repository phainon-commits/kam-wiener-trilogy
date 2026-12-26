import KAM.III.PairTail
import KAM.II.FixedBlock

noncomputable section
namespace KAM.III
open KAM.I KAM.II

def term {ω : ℝ} (hw : Irrational ω) (k t : ℝ) (i : ℕ) : ℝ :=
  CF.tailTerm r k (CF.pair hw i) *
    max 1 (Real.sqrt (t*max k (Fixed.P hw i)*(CF.pair hw i).W r))

def envelope {ω : ℝ} (hw : Irrational ω) (k t : ℝ) : ℝ :=
  ⨆ i : ℕ, term hw k t i

def active {ω : ℝ} (hw : Irrational ω) (k t : ℝ) (i : ℕ) : ℝ :=
  gain r (Fixed.P hw i) (Fixed.Q hw i) k *
    max 1 (Real.sqrt (t*k*(CF.pair hw i).W r))

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h
theorem W_budget (i : ℕ) : Fixed.P hw i*(CF.pair hw i).W r ≤ 4 := by
  have hp := Fixed.Ppos hw i
  have h₁ := Fixed.Pge hw i
  calc
    _ ≤ Fixed.P hw i*(4*(Fixed.P hw i)^(4-r)) :=
      mul_le_mul_of_nonneg_left (h.denW_global i) hp.le
    _ = 4*(Fixed.P hw i)^(5-r) := by
      rw [mul_left_comm]
      congr 1
      calc
        _ = (Fixed.P hw i)^(1:ℝ)*(Fixed.P hw i)^(4-r) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring
    _ ≤ 4 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num [r] : 5-r≤0)) (by norm_num : (0:ℝ)≤4)



theorem term_before {k t : ℝ} {i n : ℕ} (hk : 0 < k) (ht : t ≤ 1/4)
    (hi : i < n) (hPk : Fixed.P hw n ≤ k) (hkQ : k ≤ Fixed.Q hw n) :
    term hw k t i ≤ gain r (Fixed.P hw n) (Fixed.Q hw n) k := by
  let p := Fixed.P hw i
  let q := Fixed.Q hw i
  let P := Fixed.P hw n
  let Q := Fixed.Q hw n
  have hp : 0 < p := Fixed.Ppos hw i
  have hpP : p ≤ P := Fixed.P_mono hw hi.le
  have hqP : q ≤ P := Fixed.P_mono hw hi
  have hpq := Fixed.PQ hw i
  have hq0 : 0 ≤ q := (Fixed.Qpos hw i).le
  have hpK := hpP.trans hPk
  have hK : 1 ≤ k/p := (one_le_div hp).2 hpK
  have hW := h.W_budget i
  have hw₀ : 0 ≤ (CF.pair hw i).W r := ((CF.pair hw i).W_pos r).le
  have hb : t*k*(CF.pair hw i).W r ≤ k/p := by
    apply (le_div_iff₀ hp).2
    calc
      _ = k*(t*(p*(CF.pair hw i).W r)) := by ring
      _ ≤ k*((1/4:ℝ)*4) := mul_le_mul_of_nonneg_left
        (mul_le_mul ht hW (mul_nonneg hp.le hw₀) (by norm_num)) hk.le
      _ = _ := by ring
  have hs : Real.sqrt (t*k*(CF.pair hw i).W r) ≤ k/p :=
    (Real.sqrt_le_sqrt hb).trans (by
      have he := Real.sqrt_le_sqrt (show k/p ≤ (k/p)^2 by
        rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hK) hK)
      simpa only [Real.sqrt_sq (zero_le_one.trans hK)] using he)
  unfold term
  rw [max_eq_left hpK]
  refine (mul_le_mul (Fixed.tail_early _ (by norm_num [r]) hk)
    (max_le hK hs) (zero_le_one.trans (le_max_left _ _)) (by unfold gain; positivity)).trans ?_
  unfold gain
  change (p*q)^2*k^(-r-2)*(k/p) ≤ (P*Q)^2*k^(-r-2)
  have hpp : p*k ≤ Q^2 := by
    have hpQ := hpK.trans hkQ
    exact (mul_le_mul hpQ hkQ hk.le (Fixed.Qpos hw n).le).trans_eq (by ring)
  calc
    _ = (q^2*(p*k))*k^(-r-2) := by field_simp [hp.ne']
    _ ≤ (P^2*Q^2)*k^(-r-2) := by
      gcongr
    _ = _ := by ring

theorem term_after {k t : ℝ} {i n : ℕ} (hk : 0 < k) (ht : t ≤ 1/4)
    (hi : n < i) (hkQ : k ≤ Fixed.Q hw n) :
    term hw k t i = (CF.pair hw i).W r := by
  let p := Fixed.P hw i
  have hp : 0 < p := Fixed.Ppos hw i
  have hkp := hkQ.trans (Fixed.P_mono hw hi)
  have hs : t*p*(CF.pair hw i).W r ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul ht (h.W_budget i) (mul_nonneg hp.le ((CF.pair hw i).W_pos r).le) (by norm_num)).trans_eq (by norm_num)
  unfold term CF.tailTerm
  rw [max_eq_right hkp,max_eq_left (Real.sqrt_le_one.mpr hs)]
  change (CF.pair hw i).W r * (min 1 (p/k))^(r+2) * 1 = _
  rw [min_eq_left ((one_le_div hk).2 hkp),Real.one_rpow,mul_one,mul_one]

end SparsePairs
end KAM.III



