import KAM.III.PairQuietScaledInverse

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Flow Filter Topology

theorem high_cut_guard {A c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : ℝ in atTop, ∀ {ρ : ℝ}, c/p^(0.71:ℝ) ≤ ρ →
      ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^A ≤ weight ρ i := by
  let a := max 1 A
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hA : A ≤ a := le_max_right _ _
  have he : (0:ℝ) < 0.0005 := by norm_num
  have hh := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2000*a/c))
  filter_upwards [eventually_ge_atTop (1:ℝ),hh] with p hp hlarge
  intro ρ hρ i hi
  have hp' := zero_lt_one.trans_le hp
  have hP := Real.pi_pos
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp' (0.0005:ℝ))
  rw [Real.log_rpow hp'] at hlog
  have hlog' : Real.log p ≤ 2000*p^(0.0005:ℝ) := by linarith only [hlog]
  have h₁ : a*Real.log p ≤ c*p^(0.001:ℝ) := by
    have h := (div_le_iff₀ hc).mp hlarge
    have hh₁ := mul_le_mul_of_nonneg_left hlog' ha.le
    have hh₂ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp'.le (0.0005:ℝ))
    calc
      _ ≤ (2000*a)*p^(0.0005:ℝ) := hh₁.trans_eq (by ring)
      _ ≤ (p^(0.0005:ℝ)*c)*p^(0.0005:ℝ) := hh₂
      _ = c*(p^(0.0005:ℝ)*p^(0.0005:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp']; norm_num
  have hρ' : 0 ≤ ρ := (div_nonneg hc.le (by positivity)).trans hρ
  have h₂ : c*p^(0.001:ℝ) ≤ ρ*|(i:ℝ)| := by
    have h := mul_le_mul hρ hi (by positivity) hρ'
    refine (le_of_eq ?_).trans h
    rw [div_mul_eq_mul_div,mul_div_assoc,← Real.rpow_sub hp']
    norm_num
  have h₃ : A*Real.log p ≤ 2*Real.pi*ρ*|(i:ℝ)| :=
    ((mul_le_mul_of_nonneg_right hA (Real.log_nonneg hp)).trans (h₁.trans h₂)).trans
      ((le_mul_of_one_le_left (mul_nonneg hρ' (abs_nonneg _)) (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])).trans_eq (by ring))
  rw [weight,Real.rpow_def_of_pos hp']
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm A (Real.log p)] using h₃)

theorem high_cut_tail {p ρ R A : ℝ} (hp : 1 ≤ p)
    (hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^A ≤ weight R i)
    {f : Seq} (hf : Mem (ρ+R) f) :
    let S : Set ℤ := {i | ⌊p^(0.711:ℝ)⌋₊ < i.natAbs}
    Mem ρ (S.indicator f) ∧ size ρ (S.indicator f) ≤ p^(-A)*size (ρ+R) f := by
  let S : Set ℤ := {i | ⌊p^(0.711:ℝ)⌋₊ < i.natAbs}
  have hp' := zero_lt_one.trans_le hp
  have ht := Flow.restrict_tail (S:=S) hf (Real.rpow_pos_of_pos hp' A) (fun i hi => hg i (by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact (Nat.lt_floor_add_one (p^(0.711:ℝ))).le.trans (by simpa only [Nat.cast_succ] using Nat.cast_le.mpr (show _+1 ≤ _ by exact hi))))
  rw [← Real.rpow_neg hp'.le] at ht
  exact ht

end KAM.III.History
