import KAM.Supplement.CountShift

/-! Comparing the two distinguished bandwidths with the shifted windows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {z : ℝ} {d : ℕ}

theorem cut_dominates (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) (d : ℕ) :
    ∀ᶠ j in atTop, d*p j ≤ cut (p j) := by
  have hlim := (tendsto_rpow_atTop (show 0 < alpha-1 by norm_num [alpha])).comp hp
  filter_upwards [hp.eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop ((d:ℝ)+2))] with j hp' hj
  have hp0 := zero_lt_one.trans_le hp'
  have he := mul_le_mul_of_nonneg_right hj hp0.le
  change ((d:ℝ)+2)*p j ≤ (p j:ℝ)^(alpha-1)*p j at he
  rw [Real.rpow_sub hp0,Real.rpow_one,div_mul_cancel₀ _ hp0.ne'] at he
  have hu := (abs_le.mp (crossover_nearest hp0)).1
  unfold kStar at hu
  have hℝ : (d:ℝ)*(p j:ℝ)+1 ≤ (crossoverK (p j):ℝ) := by linarith
  have hℕ : d*p j+1 ≤ crossoverK (p j) := by exact_mod_cast hℝ
  unfold cut
  omega

theorem first_offset (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, (↑(1:ℕ):ℝ)*(p j:ℝ)-((p j-1:ℕ):ℝ) ≤ c*rad (p j)*(p j:ℝ) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.996)).comp hp
  filter_upwards [hp.eventually_gt_atTop 0,
    (hlim.const_mul_atTop hc).eventually (eventually_ge_atTop 1)] with j hp' hj
  have hp1 := Nat.cast_pos.mp hp'
  rw [Nat.cast_sub hp1,Nat.cast_one,mul_assoc]
  have hr : rad (p j)*(p j:ℝ) = (p j:ℝ)^(0.996:ℝ) := by
    rw [show (0.996:ℝ) = -0.004+1 by norm_num,Real.rpow_add hp',Real.rpow_one]
    rfl
  rw [hr]
  change 1 ≤ c*(p j:ℝ)^(0.996:ℝ) at hj
  linarith

theorem outer_offset (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, (d:ℝ)*(p j:ℝ)-(cut (p j):ℝ) ≤ c*rad (p j)*(p j:ℝ) := by
  filter_upwards [cut_dominates hp d,hp.eventually_gt_atTop 0] with j hj hp'
  have hr := rad_pos (Nat.cast_pos.mp hp')
  refine le_trans (sub_nonpos.mpr ?_) (by positivity)
  exact_mod_cast hj

theorem degree_past {z : ℝ} (hz : z < Profile.K) : ∃ d : ℕ, 0 < d ∧ z < Zd d :=
  ((eventually_gt_atTop 0).and (Zd_tendsto_K.eventually (lt_mem_nhds hz))).exists

theorem log_first (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hl : lowerLaw ω p q) (ho : obstruction ω p q z)
    (hz : z < Zd 1) : logarithmic ω p q (fun j => p j-1) z := by
  obtain ⟨c,B,hc,hB,hw⟩ := shifted_count_bound hp hs hl ho (by decide : 0 < 1) hz
  refine ⟨countSlope,B,countSlope_pos,hB,?_⟩
  filter_upwards [hw,first_offset hp hc] with j hj he
  exact hj _ he

theorem log_last (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hl : lowerLaw ω p q) (ho : obstruction ω p q z)
    (hz : z < Profile.K) : logarithmic ω p q (fun j => cut (p j)) z := by
  obtain ⟨d,hd,hz⟩ := degree_past hz
  obtain ⟨c,B,hc,hB,hw⟩ := shifted_count_bound hp hs hl ho hd hz
  refine ⟨countSlope,B,countSlope_pos,hB,?_⟩
  filter_upwards [hw,outer_offset hp d hc] with j hj he
  exact hj _ he

end KAM.Supplement
