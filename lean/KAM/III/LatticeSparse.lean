import KAM.III.LatticeDamp

/-! The refined inverse on every translate of the lattice. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}


variable {hw : Irrational ω} {σ c : ℝ}
def earlyCost (p : ℝ) := p^(0.168:ℝ)
def translateCost (c : ℝ) := single c+2*Real.pi
theorem translateCost_pos (c : ℝ) : 0 < translateCost c :=
  add_pos (single_pos c) (by positivity)

theorem cost_one (h : SparsePairs hw) (j : ℕ) :
    1 ≤ earlyCost (h.P j) :=
  Real.one_le_rpow (Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)) (by norm_num)

theorem before_transition (h : SparsePairs hw) (j n : ℕ) (hn : n < h.index (j+1)) :
    (CF.den hw (n+1):ℝ) ≤ earlyCost (h.P (j+1)) + 2*CF.den hw n := by
  by_cases he : ∃ k, n = h.index k ∨ n = h.index k+1
  · obtain ⟨k,hk⟩ := he
    have hq := Slow.past_Q h (j := j) (k := k)
      (show h.index k < h.index (j+1) by omega)
    have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
    have hc : (h.Q k:ℝ) ≤ earlyCost (h.P (j+1)) :=
      hq.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
    have h₀ : (CF.den hw (n+1):ℝ) ≤ h.Q k :=
      Nat.cast_le.mpr (den_mono hw (by omega : n+1 ≤ h.index k+2))
    exact (h₀.trans hc).trans (le_add_of_nonneg_right (by positivity))
  have h₀ := cost_one h (j+1)
  by_cases hn₀ : n = 0
  · subst n
    rw [h.initial,CF.den_zero]
    push_cast
    linarith
  rw [h.ordinary n (by omega) (fun k => ⟨fun e => he ⟨k,.inl e⟩,fun e => he ⟨k,.inr e⟩⟩),
    Nat.cast_add,two_mul]
  exact le_trans (add_le_add_right (Nat.cast_le.mpr (den_mono hw (Nat.sub_le n 1))) _)
    (le_add_of_nonneg_left (zero_le_one.trans h₀))

theorem early_inverse (h : SparsePairs hw) (j : ℕ) (hk : k ≠ 0) (hb : k.natAbs < h.U (j+1)) :
    (chord ω k)⁻¹ ≤ 2*(earlyCost (h.P (j+1)) + |(k:ℝ)|) := by
  obtain ⟨n,ha,hc⟩ := CF.bracket hw (Int.natAbs_pos.mpr hk)
  have hn : n < h.index (j+1) := lt_of_not_ge fun h' => hb.not_ge ((den_mono hw h').trans ha)
  have ht := High.before_den hw (Int.natAbs_pos.mpr hk) hc
  rw [chord_abs] at ht
  refine (le_of_sq_le_sq ht (Nat.cast_nonneg _)).trans ((before_transition h j n hn).trans ?_)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  linarith only [show (CF.den hw n:ℝ) ≤ k.natAbs from Nat.cast_le.mpr ha,cost_one h (j+1)]

def jumpWindow (h : SparsePairs hw) (j : ℕ) (hu : 8*h.U j < h.P j) :
    Window ω (h.U j-1) :=
  let hU : 0 < h.U j := SparsePairs.den_pos hw _
  ⟨CF.pair hw (h.index j),show h.U j ≤ 8*(h.U j-1+1) by omega,
   show 8*(h.U j-1+1) < h.P j by omega,hw,h.index j,rfl⟩

theorem refined_damp (h : SparsePairs hw) (j : ℕ)
    (hu : 8*h.U (j+1) < h.P (j+1)) (hl : 0 < L) (hm : (L:ℝ) ≤ High.M (h.P (j+1)))
    (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ off (h.U (j+1)))
    (hd : (h.U (j+1):ℤ) ∣ i-k) :
    damp ω σ i ≤ translateCost c * (earlyCost (h.P (j+1)) + |(k:ℝ)|) := by
  let w := jumpWindow h (j+1) hu
  have h₀ : 8*(w.P:ℝ) ≤ w.Q := by exact_mod_cast hu.le
  have h₁ := cost_one h (j+1)
  have h₂ := single_pos c
  have h₃ := abs_nonneg (k:ℝ)
  have h₄ := Real.pi_pos
  by_cases hk : k.natAbs < h.U (j+1)
  · have hn : k ≠ 0 := by rintro rfl; rw [sub_zero] at hd; exact hi hd
    by_cases ht : 8*|(i:ℝ)| ≤ h.P (j+1)
    · have hi' := (damp_le ((div_pos hc (Nat.cast_pos.mpr hl)).le.trans hs) i).trans
        (off_compare hw h₀ ht hi hk hd)
      have hq := mul_le_mul_of_nonneg_left (early_inverse h j hn hk) h₄.le
      have hx := mul_nonneg h₂.le (add_nonneg (zero_le_one.trans h₁) h₃)
      unfold translateCost
      linarith only [hi',hq,hx]
    have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
    have hv := tail_damp h hp hl hm hc hs (le_of_not_ge ht)
    refine hv.trans (le_trans ?_ (le_mul_of_one_le_right (translateCost_pos c).le
      (h₁.trans (le_add_of_nonneg_right h₃))))
    unfold translateCost single
    linarith
  have hU : (w.P:ℝ) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_of_not_gt hk)
  exact (single_damp h h₀ hl hm hc hs hi).trans (mul_le_mul
    (le_add_of_nonneg_right (by positivity)) (hU.trans (le_add_of_nonneg_left
    (zero_le_one.trans h₁))) w.Ppos.le (translateCost_pos c).le)

end KAM.III.Lattice
