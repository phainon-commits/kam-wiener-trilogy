import KAM.III.PairHistoryIndex

noncomputable section
namespace KAM.III.History
open KAM.I Filter Topology

def ratio (v : DenState) : ℝ := (v.prev:ℝ)/v.curr

theorem ratio_nonneg (v : DenState) : 0 ≤ ratio v := by unfold ratio; positivity

theorem ratio_le_one {v : DenState} (h : Valid v) : ratio v ≤ 1 := by
  apply (div_le_one₀ (Nat.cast_pos.mpr (h.1.trans_le h.2))).2
  exact Nat.cast_le.mpr h.2

theorem ordinary_ratio {v : DenState} (hv : Valid v) (n : ℕ) :
    ratio (ordinary v n) = (ratioStep^[n]) (ratio v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply',← ih]
      let y := ordinary v n
      have hy : (0:ℝ) < y.curr := Nat.cast_pos.mpr ((ordinary_valid hv n).1.trans_le (ordinary_valid hv n).2)
      have hz : (0:ℝ) < (y.curr:ℝ)+y.prev := add_pos_of_pos_of_nonneg hy (by positivity)
      change ratio (advance 1 y)=ratioStep (ratio y)
      simp only [ratio,ratioStep,advance,one_mul,Nat.cast_add]
      field_simp [hy.ne',hz.ne']

theorem golden_iterate_uniform (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    |(ratioStep^[n]) x-golden| ≤ (1/4:ℝ)^(n/2) := by
  have hAbs : |x-golden| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hx,hx',golden_bounds.1,golden_bounds.2]
  have hpow : 0 ≤ (1/4:ℝ)^(n/2) := by positivity
  have hm := mul_le_mul_of_nonneg_left hAbs hpow
  rw [mul_one] at hm
  have he := (golden_iterate_even x hx (n/2)).trans hm
  by_cases hd : n%2 = 0
  · have hEq : n=2*(n/2) := by omega
    exact (congrArg (fun k : ℕ => |(ratioStep^[k]) x-golden|) hEq).le.trans he
  · have hh : n=2*(n/2)+1 := by omega
    have hnn (m : ℕ) : 0 ≤ (ratioStep^[m]) x := by
      induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact ratioStep_nonneg ih
    calc
      _ = |ratioStep ((ratioStep^[2*(n/2)]) x)-ratioStep golden| := by
        conv_lhs => rw [hh,Function.iterate_succ_apply',← golden_fixed]
      _ ≤ _ := (ratioStep_apart (hnn _) golden_bounds.1.le).trans he

theorem Block.ratio_bound (b : Block) :
    |ratio b.U-golden| ≤ (1/4:ℝ)^(b.onesLength/2) := by
  cases h : b.loud
  · simp only [Block.U,Block.onesLength,h,Bool.false_eq_true,if_false,Block.B]
    rw [ordinary_ratio b.before_valid]
    exact golden_iterate_uniform _ (ratio_nonneg _) (ratio_le_one b.before_valid) _
  · simp only [Block.U,Block.onesLength,h,if_true]
    rw [ordinary_ratio b.E_valid]
    exact golden_iterate_uniform _ (ratio_nonneg _) (ratio_le_one b.E_valid) _

theorem blocks_even_quiet (n : ℕ) : (blocks (2*n)).loud = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega]
      change Bool.not (Bool.not (blocks (2*n)).loud) = false
      rw [ih]
      rfl

theorem blocks_odd_loud (n : ℕ) : (blocks (2*n+1)).loud = true := by
  change Bool.not (blocks (2*n)).loud = true
  rw [blocks_even_quiet]
  rfl

theorem blocks_U_tendsto :
    Tendsto (fun j => ((blocks j).U.curr:ℝ)) atTop atTop := by
  obtain ⟨ω,hw,_,hR,hB⟩ := history_realized
  refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hI : j+1 ≤ uIndex j := (words_length j).trans (Nat.le_add_right _ _)
  have h := (CF.den_gt hw j).le.trans (KAM.II.den_mono hw hI)
  have he := congrArg DenState.curr (block_U hw hR hB j)
  change (blocks j).U.curr=CF.den hw (uIndex j) at he
  rw [← he] at h
  exact_mod_cast h

theorem ones_length_eventually :
    ∀ᶠ j in atTop, (mu/2)*Real.log (blocks j).U.curr ≤ ((blocks j).onesLength:ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp blocks_U_tendsto
  filter_upwards [(tendsto_atTop.mp hlog (2*Real.log 6))] with j hj
  let b := blocks j
  have hℓ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hℓ₀ : 0 ≤ Real.log b.U.curr :=
    Real.log_nonneg (Nat.one_le_cast.mpr (b.U_valid.1.trans_le b.U_valid.2))
  have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b.onesLength) hℓ
  cases h : b.loud
  · have hh := b.quiet_log h
    exact (mul_le_mul_of_nonneg_right (by norm_num [mu] : mu/2 ≤ 99/100) hℓ₀).trans (hh.trans hb)
  · obtain ⟨_,_,_,_,hm,_,_,hu⟩ := b.loud_scale h
    have hh := b.loud_log h hm hu
    change 2*Real.log 6 ≤ Real.log b.U.curr at hj
    have haux := mul_le_mul_of_nonneg_left
      (show Real.log b.U.curr/2 ≤ Real.log b.U.curr-Real.log 6 by linarith only [hj])
      (by norm_num [mu] : 0 ≤ mu)
    exact (le_of_eq (by ring : (mu/2)*Real.log b.U.curr = mu*(Real.log b.U.curr/2))).trans
      (haux.trans (hh.trans hb))

theorem ones_length_div_tendsto :
    Tendsto (fun j => (blocks j).onesLength/2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  have hl := Real.tendsto_log_atTop.comp blocks_U_tendsto
  filter_upwards [ones_length_eventually,
    tendsto_atTop.mp hl (2*(n:ℝ)/(mu/2))] with j hj hlog
  have hh := mul_le_mul_of_nonneg_left hlog (by norm_num [mu] : 0 ≤ mu/2)
  have h2 : (mu/2)*(2*(n:ℝ)/(mu/2)) = 2*(n:ℝ) := by
    norm_num [mu]; ring
  rw [h2] at hh
  have hn : 2*n ≤ (blocks j).onesLength := by exact_mod_cast hh.trans hj
  omega

theorem block_ratio_tendsto : Tendsto (fun j => ratio (blocks j).U) atTop (𝓝 golden) := by
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).comp ones_length_div_tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hgeom
  rw [Real.dist_eq]
  exact (blocks j).ratio_bound
end KAM.III.History
