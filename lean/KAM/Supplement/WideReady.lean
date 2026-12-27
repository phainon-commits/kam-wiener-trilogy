import KAM.Supplement.WideBase
import KAM.II.JumpIsolated
import KAM.II.FixedBase
import Mathlib.Algebra.Order.Ring.Star

noncomputable section
namespace KAM.III.WidePairs

open KAM.I KAM.I.Strip Filter

variable {ω : ℝ} {hw : Irrational ω} (h : KAM.III.WidePairs hw)

theorem den_pos (hw : Irrational ω) (i : ℕ) : 1 ≤ CF.den hw i := (CF.pair hw i).hq

theorem P_bounds (j : ℕ) : (h.U j)^2 ≤ h.P j ∧ h.P j ≤ 2*(h.U j)^2 := by
  rw [h.P_eq]
  have he := KAM.II.den_mono hw (Nat.sub_le (h.index j) 1)
  change h.V j ≤ h.U j at he
  have hp := den_pos hw (h.index j)
  change 1 ≤ h.U j at hp
  have hh : h.U j ≤ h.U j*h.U j := Nat.le_mul_of_pos_left _ hp
  rw [pow_two]
  omega

theorem Q_bounds (j : ℕ) :
    (h.P j:ℝ)^(1.72:ℝ)/2 ≤ h.Q j ∧ (h.Q j:ℝ) ≤ 2*(h.P j:ℝ)^(1.72:ℝ) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw (h.index j+1))
  have hu : (h.U j:ℝ) ≤ p := Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.le_succ _))
  have hl : 1 ≤ p^(18/25:ℝ) := Real.one_le_rpow hp (by norm_num)
  obtain ⟨hfloor,hfloor'⟩ := KAM.II.Jump.digit_floor_bounds _ hl
  have hx : p^(18/25:ℝ)*p = p^(1.72:ℝ) := by
    calc
      _ = p^(18/25:ℝ)*p^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hp)]; norm_num
  have hlow := mul_le_mul_of_nonneg_right hfloor (zero_le_one.trans hp)
  rw [div_mul_eq_mul_div,hx] at hlow
  have hhigh := mul_le_mul_of_nonneg_right hfloor' (zero_le_one.trans hp)
  rw [hx] at hhigh
  have hlarge : p ≤ p^(1.72:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ)≤1.72)
  rw [h.Q_eq,Nat.cast_add,Nat.cast_mul]
  change p^(1.72:ℝ)/2 ≤ (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+(h.U j:ℝ) ∧
    (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+(h.U j:ℝ) ≤ 2*p^(1.72:ℝ)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (h.U j)]


/-- The universal bound away from the finite exceptional prefix. -/
theorem successor_sharp (i : ℕ) (hi : h.index 0 ≤ i) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) := by
  by_cases he : ∃ j, i=h.index j ∨ i=h.index j+1
  · obtain ⟨j,hj|hj⟩ := he
    · subst i
      rw [Real.rpow_two,← Nat.cast_pow]
      exact_mod_cast (h.P_bounds j).2
    · subst i
      exact (h.Q_bounds j).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (den_pos hw _)) (by norm_num)) (by norm_num))
  · rw [h.ordinary i hi (fun j => ⟨fun eq => he ⟨j,Or.inl eq⟩,fun eq => he ⟨j,Or.inr eq⟩⟩)]
    have hm := KAM.II.den_mono hw (Nat.sub_le i 1)
    have hp : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (den_pos hw i)
    have hm' : (CF.den hw (i-1):ℝ) ≤ CF.den hw i := Nat.cast_le.mpr hm
    rw [Nat.cast_add,Real.rpow_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) (CF.den hw i))]

theorem p_top : Tendsto (fun j : ℕ => (h.P j:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  have hi : h.index j < h.P j := CF.den_gt hw _
  exact Nat.cast_le.mpr (by have := h.index_ge j; omega)

theorem q_top : Tendsto (fun j : ℕ => (h.Q j:ℝ)) atTop atTop := by
  exact tendsto_atTop_mono (fun j => Nat.cast_le.mpr (KAM.II.den_mono hw
    (Nat.le_succ (h.index j+1)))) h.p_top

/-- One constant handles the finite initial digits and the delay on the original rotation. -/
theorem exists_ready : ∃ (n : ℕ) (g : ReadyPairs hw), g.toWidePairs = h.drop n := by
  obtain ⟨M,hM⟩ := h.delay
  let H : ℝ := max 1 (max M (CF.den hw (h.index 0):ℝ))
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hsplit (i : ℕ) : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) ∨
      (CF.den hw (i+1):ℝ) ≤ H := by
    by_cases hi : h.index 0 ≤ i
    · exact Or.inl (h.successor_sharp i hi)
    · have hd : (CF.den hw (i+1):ℝ) ≤ CF.den hw (h.index 0) :=
        Nat.cast_le.mpr (KAM.II.den_mono hw (by omega))
      exact Or.inr (hd.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hcap (i : ℕ) : (CF.den hw (i+1):ℝ) ≤ 2*H*(CF.den hw i:ℝ)^(2:ℝ) := by
    have hq : 1 ≤ (CF.den hw i:ℝ) := Nat.one_le_cast.mpr (den_pos hw _)
    have hq₂ : 1 ≤ (CF.den hw i:ℝ)^(2:ℝ) := Real.one_le_rpow hq (by norm_num)
    rcases hsplit i with hs|hs
    · exact hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hH]) (by positivity))
    · refine hs.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ 2*H by positivity)
      linarith only [h₂,hH₀]
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000001)).comp h.p_top).eventually_ge_atTop H
  obtain ⟨n,hn⟩ := eventually_atTop.mp hlarge
  let g : ReadyPairs hw := {
    toWidePairs := h.drop n
    H := H
    H_ge := hH
    H_small := fun j => hn (j+n) (Nat.le_add_left _ _)
    successor_cap := hcap
    successor_split := hsplit
    delayBound := fun j => by
      have hh := (hM (j+n)).trans
        (mul_le_mul_of_nonneg_right (show M ≤ H from (le_max_left _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa only [drop_index,Nat.add_right_comm] using hh }
  exact ⟨n,g,rfl⟩

theorem exists_ready_aligned : ∃ (n : ℕ) (g : ReadyPairs hw), ∀ j,
    g.index j = h.index (j+n) ∧ g.V j = h.V (j+n) ∧ g.U j = h.U (j+n) ∧
      g.P j = h.P (j+n) ∧ g.Q j = h.Q (j+n) := by
  obtain ⟨n,g,hg⟩ := h.exists_ready
  refine ⟨n,g,fun j => ?_⟩
  change g.toWidePairs.index j = _ ∧ g.toWidePairs.V j = _ ∧ g.toWidePairs.U j = _ ∧
    g.toWidePairs.P j = _ ∧ g.toWidePairs.Q j = _
  rw [hg]
  simp

theorem drop_eventually_iff (n : ℕ) (f : ℕ → Prop) :
    (∀ᶠ j in atTop, f (j+n)) ↔ ∀ᶠ j in atTop, f j := by
  change (∀ᶠ j in Filter.map (fun k : ℕ => k+n) atTop, f j) ↔ _
  rw [map_add_atTop_eq_nat]

theorem drop_tendsto_iff {α : Type*} (n : ℕ) (f : ℕ → α) (l : Filter α) :
    Tendsto (fun j => f (j+n)) atTop l ↔ Tendsto f atTop l :=
  tendsto_add_atTop_iff_nat n

end KAM.III.WidePairs

namespace KAM.III.ReadyPairs

open KAM.I KAM.I.Strip Filter

variable {ω : ℝ} {hw : Irrational ω} (h : KAM.III.ReadyPairs hw)

theorem P_bounds (j : ℕ) : (h.U j)^2 ≤ h.P j ∧ h.P j ≤ 2*(h.U j)^2 :=
  h.toWidePairs.P_bounds j

theorem Q_bounds (j : ℕ) :
    (h.P j:ℝ)^(1.72:ℝ)/2 ≤ h.Q j ∧ (h.Q j:ℝ) ≤ 2*(h.P j:ℝ)^(1.72:ℝ) :=
  h.toWidePairs.Q_bounds j

theorem successor_sharp (i : ℕ) (hi : h.index 0 ≤ i) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) :=
  h.toWidePairs.successor_sharp i hi

theorem p_top : Tendsto (fun j : ℕ => (h.P j:ℝ)) atTop atTop := h.toWidePairs.p_top

theorem q_top : Tendsto (fun j : ℕ => (h.Q j:ℝ)) atTop atTop := h.toWidePairs.q_top

theorem divisor : dioph ω 2 h.γ := by
  intro i hi
  let k := i.natAbs
  have hk : 1 ≤ k := Int.natAbs_pos.mpr hi
  obtain ⟨n,hn,hQ⟩ := CF.bracket hw hk
  let p := CF.pair hw n
  have hpq : p.q ≤ k := hn
  have hqp : k < p.Q := hQ
  have hpQ : p.q < p.Q := hpq.trans_lt hqp
  have hpow : (p.q:ℝ)^(2:ℝ) ≤ (k:ℝ)^(2:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hpq) (by norm_num)
  have hH : 0 < h.H := zero_lt_one.trans_le h.H_ge
  have hQ' : (p.Q:ℝ) ≤ 2*h.H*(k:ℝ)^(2:ℝ) := (h.successor_cap n).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hcord := p.chord_best hpQ hk hqp
  have hh := (p.chord_pair hpQ).1.trans (mul_le_mul_of_nonneg_left hcord p.Qpos.le)
  have he := mul_le_mul_of_nonneg_right hQ' (norm_nonneg (symbol ω (k:ℤ)))
  change (p.Q:ℝ)*chord ω (k:ℤ) ≤ 2*h.H*(k:ℝ)^(2:ℝ)*chord ω (k:ℤ) at he
  have ht : 1 ≤ h.H*(chord ω (k:ℤ)*(k:ℝ)^(2:ℝ)) := by nlinarith only [hh,he]
  rw [show |(i:ℝ)| = (k:ℝ) by unfold k; rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
  rw [show ‖symbol ω i‖ = chord ω (k:ℤ) from (chord_abs ω i).symm]
  apply (inv_le_iff_one_le_mul₀ hH).2
  simpa only [mul_comm h.H] using ht

theorem data : KAM.II.Assumptions ω 2 h.γ r 0 :=
  ⟨hw,by norm_num,h.γ_pos,h.divisor,by norm_num [r],le_rfl,by norm_num [r]⟩

end KAM.III.ReadyPairs
