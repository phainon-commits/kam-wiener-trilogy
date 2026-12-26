import KAM.III.LatticeInverse

/-! Pointwise damped off-lattice multipliers, including unrestricted tails. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}


variable {hw : Irrational ω} {σ c : ℝ}

def tailSet (P : ℕ) : Set ℤ := {i | (P:ℝ) ≤ 8*|(i:ℝ)|}
def tailCost (c : ℝ) := Real.sqrt (farCost*decayCost 14 c)
def single (c : ℝ) := 1+tailCost c

theorem tail_pos (hc : 0 < c) : 0 < tailCost c :=
  Real.sqrt_pos_of_pos (mul_pos far_pos (decayCost_pos (by norm_num) hc))
theorem single_pos (c : ℝ) : 0 < single c := by unfold single tailCost; positivity

theorem tail_blocks (h : SparsePairs hw) (hp : 1 ≤ (P:ℝ)) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) :
    BlockBound ω 14 L farCost (tailSet P) := by
  intro j s hs hr
  rcases s.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [Finset.sum_empty]
    exact mul_nonneg far_pos.le (by positivity)
  have hi : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have ht := large_prefix hp hi (Nat.cast_nonneg L) hm
    (le_trans (hs k hk) (mul_le_mul_of_nonneg_left (hr k hk) (by norm_num)))
  refine (whole_sum h (by positivity) s hr).trans
    ((mul_le_mul_of_nonneg_left ht spacingConstant_pos.le).trans_eq ?_)
  rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,Real.rpow_natCast,farCost,mul_assoc]

theorem tail_damp (h : SparsePairs hw) (hp : 1 ≤ (P:ℝ)) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ tailSet P) :
    damp ω σ i ≤ tailCost c := by
  have ht := (tail_blocks h hp hl hm).damped (by norm_num) hc (Nat.cast_pos.mpr hl)
    far_pos.le hs {i} (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hi)
  rw [Finset.sum_singleton] at ht
  exact Real.le_sqrt_of_sq_le ht

theorem damp_le (hs : 0 ≤ σ) (i : ℤ) :
    damp ω σ i ≤ (chord ω i)⁻¹ := by
  have hw := weight_mono (neg_nonpos.mpr hs) i
  rw [weight_real] at hw
  exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hw

theorem single_damp (h : SparsePairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M w.Q)
    (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ off w.P) :
    damp ω σ i ≤ single c * w.P := by
  have hp : 1 ≤ (w.Q:ℝ) := by exact_mod_cast w.u.hq.trans w.u.hQ
  rcases le_total (w.Q:ℝ) (8*|(i:ℝ)|) with he|he
  · exact (tail_damp h hp hl hm hc hs he).trans
      ((show tailCost c ≤ single c from le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (single_pos c).le w.Pge))
  have hv := off_lower hw' he hi
  have hb := (inv_le_iff_one_le_mul₀ (chord_pos hw (off_ne hi))).mpr hv
  exact (damp_le (le_trans (by positivity : (0:ℝ) ≤ c/L) hs) i).trans (hb.trans
    (le_mul_of_one_le_left w.Ppos.le (le_add_of_nonneg_right (tail_pos hc).le)))

end KAM.III.Lattice
