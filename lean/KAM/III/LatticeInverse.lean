import KAM.III.LatticeTail
import KAM.III.FlowBands

/-! An off-lattice inverse with no cutoff and explicit strip loss. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

variable {hw : Irrational ω} {ρ σ c B : ℝ} {f v : Strip.Seq}

theorem off_blocks (h : SparsePairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M w.Q) :
    BlockBound ω 14 L (blockCost*((w.P:ℝ)+L)^2) (off w.P) := by
  intro j s hs hr
  let D := (j:ℝ)+1
  have hd : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hd' := zero_lt_one.trans_le hd
  have hU := w.Ppos
  have hl' : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have ht : 1 ≤ (w.P:ℝ)+L := w.Pge.trans (le_add_of_nonneg_right hl'.le)
  have hq : 1 ≤ (w.Q:ℝ) := by exact_mod_cast w.u.hq.trans w.u.hQ
  rw [show (14:ℝ)=((14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  by_cases he : 8*(D*L) ≤ (w.Q:ℝ)
  · have hh := blocks_space (w := w) s (by positivity) hr (fun i hi =>
      off_lower hw' ((mul_le_mul_of_nonneg_left (hr _ hi) (by norm_num : (0:ℝ) ≤ 8)).trans he) (hs _ hi))
    refine (hh.trans (short_cost hU hl'.le hd)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right far_pos.le)
      (sq_nonneg _)) (by positivity)
  have he' := large_prefix hq hd hl'.le hm (le_of_not_ge he)
  have he₁ := (whole_sum h (by positivity) s hr).trans
    (mul_le_mul_of_nonneg_left he' spacingConstant_pos.le)
  rw [← mul_assoc] at he₁
  refine he₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_trans (show farCost ≤ blockCost from le_add_of_nonneg_left near_pos.le)
    (le_mul_of_one_le_right block_pos.le (one_le_pow₀ ht))

def offCost (c : ℝ) := 2*Real.sqrt (blockCost * decayCost 14 c)
theorem offCost_pos (hc : 0 < c) : 0 < offCost c := by
  unfold offCost
  have hb := block_pos
  have hd := decayCost_pos (by norm_num : (0:ℝ) ≤ 14) hc
  positivity

theorem off_inverse (h : SparsePairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Energy ρ f B) (hrel : ∀ k ∈ off w.P, mass (ρ-σ) v k ≤ damp ω σ k * mass ρ f k) :
    Mem (ρ-σ) ((off w.P).indicator v) ∧
      size (ρ-σ) ((off w.P).indicator v) ≤ offCost c*((w.P:ℝ)+L)*B := by
  have hh := off_blocks h hw' hl hm
  have ht := block_pos
  have hu := w.Ppos
  have hD := decayCost_pos (by norm_num : (0:ℝ) ≤ 14) hc
  let A := Real.sqrt (blockCost*decayCost 14 c)*((w.P:ℝ)+L)
  have hA : 0 ≤ A := by unfold A; positivity
  have hd (s : Finset ℤ) (hS : ∀ k ∈ s, k ∈ off w.P) :
      ∑ k ∈ s, (damp ω σ k)^2 ≤ A^2 := by
    refine (hh.damped (by norm_num) hc (Nat.cast_pos.mpr hl) (by positivity) hs s hS).trans_eq ?_
    rw [show A^2 = _ from mul_pow _ _ 2,Real.sq_sqrt (by positivity)]
    ring
  rw [offCost,mul_assoc (2:ℝ)]
  refine hf.of_bound hA _ hd ?_ (fun i hi => Set.indicator_of_notMem hi _)
  intro k hk
  rw [mass,Set.indicator_of_mem hk]
  exact hrel k hk

theorem off_current (h : SparsePairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Energy ρ f B) (he : v-translate (-ω) v = f) :
    Mem (ρ-σ) ((off w.P).indicator v) ∧
      size (ρ-σ) ((off w.P).indicator v) ≤ offCost c*((w.P:ℝ)+L)*B := by
  refine off_inverse h hw' hl hm hc hs hf ?_
  intro k hk
  have hz := Flow.backward_mass (ρ := ρ) (off_ne hk) hw he
  rw [mass] at hz
  rw [mass,sub_eq_add_neg,weight_split,mul_right_comm,hz,damp]
  exact le_of_eq (by ring)

end KAM.III.Lattice
