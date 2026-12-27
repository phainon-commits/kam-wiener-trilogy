import KAM.Supplement.ColumnLoss
import KAM.III.ProfileLinearUpper

/-! A linear row cap on the original delayed sequence. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile KAM.III.Sharp

variable {hw : Irrational ω}

theorem lambda_to_W (h : SparsePairs hw) :
    Tendsto (fun j => clusterLambda (h.P j) (h.Q j) (cut (h.P j)) W /
      (h.Q j:ℝ)^(2-r)) atTop (𝓝 W) := by
  have hY := crossover_lambda_limit h _ W tendsto_const_nhds
    (le_trans (by norm_num : (1:ℝ) ≤ 6.85) peak_lower)
  have hh₀ : ContinuousAt (fun x : ℝ => x^(2-r)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  have hZ : Tendsto (fun j => ((h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ))^(2-r)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.one_rpow] using hh₀.tendsto.comp (sparse_Q_scale h)
  have hh := hY.div hZ one_ne_zero
  rw [div_one] at hh
  refine hh.congr fun j => ?_
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  simp only [Pi.div_apply,cut]
  rw [← normalized_outer_scale hp hq, div_div_div_cancel_right₀ (by positivity)]

theorem rowCap.mono {x y : ℝ} (hh : rowCap ω P Q x) (hxy : x ≤ y) :
    rowCap ω P Q y :=
  ⟨hh.1.trans (mul_le_mul_of_nonneg_left hxy (by positivity)),
    fun i hi => (hh.2 i hi).trans (mul_le_mul_of_nonneg_left hxy (by positivity))⟩

theorem rows_sparse (h : SparsePairs hw) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, rowCap ω (h.P j) (h.Q j) (W+ε) := by
  have he' := crossover_error_zero h (by norm_num : (0:ℝ)<0.01)
  have hf := ((lambda_to_W h).mul ((he'.const_mul 8192).const_add 1))
  rw [mul_zero,add_zero,mul_one] at hf
  filter_upwards [linear_cluster_rows_eventually h,crossover_bracket h,
    hf.eventually (eventually_le_nhds (lt_add_of_pos_right W he))] with j hj hk hlim

  let P := h.P j
  let Q := h.Q j
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have heq : cut P+1 = crossoverK P :=
    Nat.sub_add_cancel ((SparsePairs.den_pos hw (h.index j+1)).trans hk.1)
  have heq' : (cut P:ℝ)+1 = (crossoverK P:ℝ) := by exact_mod_cast heq
  let A := clusterLambda P Q (cut P) W
  have hA : 0 < A := clusterLambda_pos hp hq _ _
  have hb : A*(1+8192*clusterLinearError P (cut P)) ≤ (Q:ℝ)^(2-r)*(W+ε) := by
    rw [mul_comm ((Q:ℝ)^(2-r)), ← div_le_iff₀ (by positivity : 0 < (Q:ℝ)^(2-r)),
      mul_div_right_comm,clusterLinearError,heq']
    exact hlim
  refine ⟨(le_mul_of_one_le_right hA.le ?_).trans hb,
    fun i hi => ((hj (cut P) (heq.le.trans hk.2)).1 i hi).trans hb⟩
  exact le_add_of_nonneg_right (by unfold clusterLinearError; positivity)

end KAM.Supplement
