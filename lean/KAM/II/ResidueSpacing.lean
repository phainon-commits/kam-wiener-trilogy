import KAM.II.PacketRange

/-! Spacing immediately before a genuine convergent. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω : ℝ} {N i : ℕ}

theorem den_mono (hw : Irrational ω) : Monotone (CF.den hw) :=
  monotone_nat_of_le_succ fun n => (CF.pair hw n).hQ

theorem pair_before (hw : Irrational ω) {n : ℕ}
    (hi : 0 < i) (hn : i < CF.den hw n) :
    ∃ k : ℕ, CF.den hw k ≤ i ∧ i < CF.den hw (k+1) ∧ CF.den hw (k+1) ≤ CF.den hw n := by
  obtain ⟨k,ha,hb⟩ := CF.bracket hw hi
  have hk : k < n := lt_of_not_ge fun h => hn.not_ge ((den_mono hw h).trans ha)
  exact ⟨k,ha,hb,den_mono hw hk⟩

namespace Window
variable (w : Window ω N)

theorem previous (hi : 0 < i) (hp : i < w.P) :
    ∃ v : CF.Pair ω, v.q < v.Q ∧ i < v.Q ∧ v.Q ≤ w.P := by
  obtain ⟨hw,n,hu⟩ := w.genuine
  have he : w.P = CF.den hw n := congrArg CF.Pair.q hu
  rw [he] at hp ⊢
  obtain ⟨k,ha,hb,hc⟩ := pair_before hw hi hp
  exact ⟨CF.pair hw k,ha.trans_lt hb,hb,hc⟩

theorem err_before (hi : 0 < i) (hp : i < w.P) :
    1 ≤ 2*(w.P:ℝ)*err ω i := by
  obtain ⟨v,hv,hb,hc⟩ := w.previous hi hp
  have he := v.err_best hv hi hb
  rw [v.err_eq hv] at he
  have hu : (v.q:ℝ)+v.Q ≤ 2*(w.P:ℝ) := by
    have hq : (v.q:ℝ) ≤ v.Q := Nat.cast_le.mpr hv.le
    linarith [show (v.Q:ℝ) ≤ w.P from Nat.cast_le.mpr hc]
  exact v.x_lower.le.trans (mul_le_mul hu he v.xp.le (by positivity))

theorem chord_before (hi : 0 < i) (hp : i < w.P) :
    2 ≤ (w.P:ℝ) * chord ω i := by
  linarith only [w.err_before hi hp,
    mul_le_mul_of_nonneg_left (chord_lower ω i) w.Ppos.le]

theorem inv_before (hi : 0 < i) (hp : i < w.P) :
    (chord ω i)⁻¹ ≤ w.P := by
  have hl := w.chord_before hi hp
  have h := pos_of_mul_pos_right (show 0 < (w.P:ℝ) * chord ω i by linarith) w.Ppos.le
  exact (inv_le_iff_one_le_mul₀ h).mpr (by linarith)

end Window
end KAM.II
