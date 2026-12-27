import KAM.Supplement.ExtendHigh
import KAM.III.LatticeTail
import KAM.III.LatticeInverse
import KAM.III.LatticeDamp
import KAM.III.LatticeOff

/-! Damped lattice estimates beyond the initial continued-fraction prefix. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

variable {p D a b : ℝ}

theorem whole_sumR {hw : Irrational ω} (h : ReadyPairs hw) {B : ℝ} (hb : 0 < B) (hB₀ : (h.U 0:ℝ) ≤ B)
    (s : Finset ℤ) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ B) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ spacingConstant * B^4 := by
  have ht : s ⊆ Wiener.indices ⌊B⌋₊ := by
    intro k hk
    rw [Wiener.mem_indices]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hs k hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans ?_
  refine prefix_sum hw (by positivity) ?_
  intro i hi hB
  have hib := (Nat.cast_le.mpr hB).trans (Nat.floor_le hb.le)
  by_cases hu : i < h.U 0
  · have hU : 1 ≤ (h.U 0:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
    refine (High.before_den (k := h.index 0) hw hi hu).trans ?_
    exact (pow_le_pow_left₀ (zero_le_one.trans hU) hB₀ 2).trans
      (pow_le_pow_right₀ (hU.trans hB₀) (by norm_num))
  have hz := Slow.late_global_pointR h 0 i hi (le_of_not_gt hu)
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hz
  exact hz.trans (pow_le_pow_left₀ (by positivity) hib 4)

end KAM.III.Lattice

namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

variable {hw : Irrational ω} {ρ σ c B : ℝ} {f v : Strip.Seq}

theorem off_blocksR (h : ReadyPairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hu₀ : h.U 0 ≤ w.P) (hl : 0 < L)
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
  have hB₀ : (h.U 0:ℝ) ≤ D*L := by
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu₀) (by norm_num : (0:ℝ) ≤ 8)
    linarith only [ht,hw',le_of_not_ge he]
  have he₁ := (whole_sumR h (by positivity) hB₀ s hr).trans
    (mul_le_mul_of_nonneg_left he' spacingConstant_pos.le)
  rw [← mul_assoc] at he₁
  refine he₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_trans (show farCost ≤ blockCost from le_add_of_nonneg_left near_pos.le)
    (le_mul_of_one_le_right block_pos.le (one_le_pow₀ ht))

theorem off_inverseR (h : ReadyPairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hu₀ : h.U 0 ≤ w.P) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Energy ρ f B) (hrel : ∀ k ∈ off w.P, mass (ρ-σ) v k ≤ damp ω σ k * mass ρ f k) :
    Mem (ρ-σ) ((off w.P).indicator v) ∧
      size (ρ-σ) ((off w.P).indicator v) ≤ offCost c*((w.P:ℝ)+L)*B := by
  have hh := off_blocksR h hw' hu₀ hl hm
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

theorem off_currentR (h : ReadyPairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hu₀ : h.U 0 ≤ w.P) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Energy ρ f B) (he : v-translate (-ω) v = f) :
    Mem (ρ-σ) ((off w.P).indicator v) ∧
      size (ρ-σ) ((off w.P).indicator v) ≤ offCost c*((w.P:ℝ)+L)*B := by
  refine off_inverseR h hw' hu₀ hl hm hc hs hf ?_
  intro k hk
  have hz := Flow.backward_mass (ρ := ρ) (off_ne hk) hw he
  rw [mass] at hz
  rw [mass,sub_eq_add_neg,weight_split,mul_right_comm,hz,damp]
  exact le_of_eq (by ring)

end KAM.III.Lattice

namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

variable {hw : Irrational ω} {σ c : ℝ}

theorem tail_blocksR (h : ReadyPairs hw) (hp : 1 ≤ (P:ℝ)) (hu₀ : 8*(h.U 0:ℝ) ≤ P) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) :
    BlockBound ω 14 L farCost (tailSet P) := by
  intro j s hs hr
  rcases s.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [Finset.sum_empty]
    exact mul_nonneg far_pos.le (by positivity)
  have hi : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have ht := large_prefix hp hi (Nat.cast_nonneg L) hm
    (le_trans (hs k hk) (mul_le_mul_of_nonneg_left (hr k hk) (by norm_num)))
  have hB₀ : (h.U 0:ℝ) ≤ ((j:ℝ)+1)*L := by
    have h₀ := hu₀.trans ((show (P:ℝ) ≤ 8*|(k:ℝ)| from hs k hk).trans
      (mul_le_mul_of_nonneg_left (hr k hk) (by norm_num)))
    linarith only [h₀]
  refine (whole_sumR h (by positivity) hB₀ s hr).trans
    ((mul_le_mul_of_nonneg_left ht spacingConstant_pos.le).trans_eq ?_)
  rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,Real.rpow_natCast,farCost,mul_assoc]

theorem tail_dampR (h : ReadyPairs hw) (hp : 1 ≤ (P:ℝ)) (hu₀ : 8*(h.U 0:ℝ) ≤ P) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M P) (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ tailSet P) :
    damp ω σ i ≤ tailCost c := by
  have ht := (tail_blocksR h hp hu₀ hl hm).damped (by norm_num) hc (Nat.cast_pos.mpr hl)
    far_pos.le hs {i} (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hi)
  rw [Finset.sum_singleton] at ht
  exact Real.le_sqrt_of_sq_le ht

theorem single_dampR (h : ReadyPairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hu₀ : h.U 0 ≤ w.P)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M w.Q)
    (hc : 0 < c) (hs : c/L ≤ σ) (hi : i ∈ off w.P) :
    damp ω σ i ≤ single c * w.P := by
  have hp : 1 ≤ (w.Q:ℝ) := by exact_mod_cast w.u.hq.trans w.u.hQ
  rcases le_total (w.Q:ℝ) (8*|(i:ℝ)|) with he|he
  · exact (tail_dampR h hp ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu₀)
      (by norm_num : (0:ℝ) ≤ 8)).trans hw') hl hm hc hs he).trans
      ((show tailCost c ≤ single c from le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (single_pos c).le w.Pge))
  have hv := off_lower hw' he hi
  have hb := (inv_le_iff_one_le_mul₀ (chord_pos hw (off_ne hi))).mpr hv
  exact (damp_le (le_trans (by positivity : (0:ℝ) ≤ c/L) hs) i).trans (hb.trans
    (le_mul_of_one_le_left w.Ppos.le (le_add_of_nonneg_right (tail_pos hc).le)))

end KAM.III.Lattice

namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}
open KAM.III.Moment
open scoped ComplexConjugate

variable {f g : Strip.Seq} {a ρ σ c : ℝ} {d : ℕ} {hw : Irrational ω}

theorem inverse_controlR (h : ReadyPairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hu₀ : h.U 0 ≤ w.P)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Control d w.P ρ f a) :
    Control d w.P (ρ-σ) (inverseOff w.P ω f) (single c*w.P*a) := by
  have hu := w.Ppos
  have ht := single_pos c
  refine hf.compare (scaled_pos hu) (by positivity) ?_
  intro k
  by_cases hk : k ∈ off w.P
  · rw [inv_mass ω ρ σ f hk]
    exact mul_le_mul_of_nonneg_right (single_dampR h hw' hu₀ hl hm hc hs hk)
      (mul_nonneg (scaled_pos hu _).le (norm_nonneg _))
  rw [inverseOff,drop,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (scaled_pos hu _).le (norm_nonneg _))

end KAM.III.Lattice
