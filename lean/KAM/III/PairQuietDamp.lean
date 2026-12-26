import KAM.III.PairQuietSixth
import KAM.III.LatticeTransmit

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ τ c σ B : ℝ} {hw : Irrational ω} {L U P : ℕ} {i k : ℤ}

theorem Realization.whole_inverse_sum (h : Realization hw) {B : ℝ} (hb : 0 < B)
    (s : Finset ℤ) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ B) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ spacingConstant*B^4 := by
  have ht : s ⊆ Wiener.indices ⌊B⌋₊ := by
    intro k hk
    rw [Wiener.mem_indices]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hs k hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans ?_
  refine prefix_sum hw (by positivity) ?_
  intro i hi hB
  have hz := h.global_point i hi
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hz
  exact hz.trans (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hB).trans (Nat.floor_le hb.le)) 4)

theorem Realization.quiet_tail_blocks (h : Realization hw) (hp : 1 ≤ (P:ℝ)) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) : BlockBound ω 14 L farCost (tailSet P) := by
  intro j s hs hr
  rcases s.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [Finset.sum_empty]
    exact mul_nonneg far_pos.le (by positivity)
  have hi : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have ht := large_prefix hp hi (Nat.cast_nonneg L) hm
    (le_trans (hs k hk) (mul_le_mul_of_nonneg_left (hr k hk) (by norm_num)))
  refine (h.whole_inverse_sum (by positivity) s hr).trans
    ((mul_le_mul_of_nonneg_left ht spacingConstant_pos.le).trans_eq ?_)
  rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,Real.rpow_natCast,farCost,mul_assoc]

theorem Realization.quiet_tail_damp (h : Realization hw) (hp : 1 ≤ (P:ℝ)) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ tailSet P) :
    damp ω σ i ≤ tailCost c := by
  have ht := (h.quiet_tail_blocks hp hl hm).damped (by norm_num) hc (Nat.cast_pos.mpr hl)
    far_pos.le hs {i} (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hi)
  rw [Finset.sum_singleton] at ht
  exact Real.le_sqrt_of_sq_le ht

theorem Realization.quiet_single_damp (h : Realization hw) {N : ℕ} {w : Window ω N}
    (hw' : 8*(w.P:ℝ) ≤ w.Q) (hl : 0 < L) (hm : (L:ℝ) ≤ High.M w.Q)
    (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ off w.P) :
    damp ω σ i ≤ single c*w.P := by
  have hp : 1 ≤ (w.Q:ℝ) := by exact_mod_cast w.u.hq.trans w.u.hQ
  rcases le_total (w.Q:ℝ) (8*|(i:ℝ)|) with he|he
  · exact (h.quiet_tail_damp hp hl hm hc hs he).trans
      ((show tailCost c ≤ single c from le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (single_pos c).le w.Pge))
  have hv := off_lower hw' he hi
  have hb := (inv_le_iff_one_le_mul₀ (chord_pos hw (off_ne hi))).mpr hv
  exact (damp_le (le_trans (by positivity : (0:ℝ) ≤ c/L) hs) i).trans (hb.trans
    (le_mul_of_one_le_left w.Ppos.le (le_add_of_nonneg_right (tail_pos hc).le)))

def Realization.quiet_window (h : Realization hw) (j : ℕ)
    (hu : 8*(blocks j).U.curr < (blocks j).P.curr) : Window ω ((blocks j).U.curr-1) := by
  let b := blocks j
  have hp : 0 < b.U.curr := b.U_valid.1.trans_le b.U_valid.2
  let u := CF.pair hw (uIndex j)
  have hq : u.q=b.U.curr := (h.U j).symm
  have hP : u.Q=b.P.curr := (h.P j).symm
  refine ⟨u,?_,?_,hw,uIndex j,rfl⟩
  · rw [hq]; change b.U.curr ≤ 8*(b.U.curr-1+1); omega
  · rw [hP]; change 8*(b.U.curr-1+1)<b.P.curr
    rw [Nat.sub_add_cancel hp]; exact hu

theorem Realization.quiet_early_inverse (h : Realization hw) (j : ℕ)
    (hq : (blocks j).loud=false) (hk : k ≠ 0) (hb : k.natAbs < (blocks j).U.curr) :
    (chord ω k)⁻¹ ≤ 2*(earlyCost (blocks j).P.curr+|(k:ℝ)|) := by
  let b := blocks j
  have hp : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have he := h.below_U_quiet j k.natAbs hq (Int.natAbs_pos.mpr hk) hb
  rw [chord_abs,← Int.cast_natCast k.natAbs,Int.natCast_natAbs,Int.cast_abs] at he
  have hPrev := (b.previous_bound).trans (Real.rpow_le_rpow_of_exponent_le hp
    (by norm_num : (0.005:ℝ) ≤ 0.168))
  exact he.trans ((add_le_add hPrev le_rfl).trans
    (le_mul_of_one_le_left (show 0 ≤ earlyCost b.P.curr+|(k:ℝ)| by unfold earlyCost; positivity)
      (by norm_num : (1:ℝ) ≤ 2)))

theorem Realization.quiet_refined_damp (h : Realization hw) (j : ℕ)
    (hq : (blocks j).loud=false)
    (hu : 8*(blocks j).U.curr < (blocks j).P.curr) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M (blocks j).P.curr) (hc : 0 < c) (hs : c/L ≤ σ)
    (hi : i ∈ off (blocks j).U.curr) (hd : ((blocks j).U.curr:ℤ) ∣ i-k) :
    damp ω σ i ≤ translateCost c*(earlyCost (blocks j).P.curr+|(k:ℝ)|) := by
  let b := blocks j
  let w := h.quiet_window j hu
  have hP : w.P=b.U.curr := (h.U j).symm
  have hQ : w.Q=b.P.curr := (h.P j).symm
  have h₀ : 8*(w.P:ℝ) ≤ w.Q := by rw [hP,hQ]; exact_mod_cast hu.le
  have hp : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have h₁ : 1 ≤ earlyCost b.P.curr := Real.one_le_rpow hp (by norm_num)
  have h₂ := single_pos c
  have h₃ := abs_nonneg (k:ℝ)
  have h₄ := Real.pi_pos
  by_cases hk : k.natAbs < b.U.curr
  · have hn : k ≠ 0 := by rintro rfl; rw [sub_zero] at hd; exact hi hd
    by_cases ht : 8*|(i:ℝ)| ≤ b.P.curr
    · rw [← hP] at hk hi hd
      rw [← hQ] at ht
      have hi' := (damp_le ((div_pos hc (Nat.cast_pos.mpr hl)).le.trans hs) i).trans
        (off_compare hw h₀ ht hi hk hd)
      rw [hP] at hk
      have hq' := mul_le_mul_of_nonneg_left (h.quiet_early_inverse j hq hn hk) h₄.le
      have hx := mul_nonneg h₂.le (add_nonneg (zero_le_one.trans h₁) h₃)
      unfold translateCost
      linarith only [hi',hq',hx]
    have hv := h.quiet_tail_damp hp hl hm hc hs (le_of_not_ge ht)
    refine hv.trans (le_trans ?_ (le_mul_of_one_le_right (translateCost_pos c).le
      (h₁.trans (le_add_of_nonneg_right h₃))))
    unfold translateCost single
    linarith
  have hU : (w.P:ℝ) ≤ |(k:ℝ)| := by
    rw [hP,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_of_not_gt hk)
  have hm' : (L:ℝ) ≤ High.M w.Q := by rwa [hQ]
  have hi' : i ∈ off w.P := by rw [hP]; exact hi
  exact (h.quiet_single_damp h₀ hl hm' hc hs hi').trans (mul_le_mul
    (le_add_of_nonneg_right (by positivity)) (hU.trans (le_add_of_nonneg_left
    (zero_le_one.trans h₁))) w.Ppos.le (translateCost_pos c).le)

end KAM.III.History
