import KAM.III.LatticeWeights
import KAM.III.LatticeSparse

/-! A second, residue-sensitive inverse without truncating either frequency. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

variable {hw : Irrational ω}

theorem repr_dvd (U : ℕ) (k : ℤ) : (U:ℤ) ∣ k - slow U k :=
  ⟨fast U k, sub_sub_cancel _ _⟩

theorem residue_mul (hp : 0 < p) (U : ℕ) (k : ℤ) :
    p * residue U p k = p + len U k := by
  rw [residue, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']

theorem inverse_hybrid (h : SparsePairs hw) (j : ℕ) (hu : 8*h.U (j+1) < h.P (j+1))
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M (h.P (j+1))) (hc : 0 < c) (hs : c/L ≤ σ)
    (hr : σ ≤ ρ) (hq : 0 < q)
    (hf : Bound (enriched d (h.U (j+1)) q (earlyCost (h.P (j+1))) ρ) f a) :
    Bound (hybrid d (h.U (j+1)) q (ρ-σ)) (inverseOff (h.U (j+1)) ω f)
      (translateCost c * earlyCost (h.P (j+1)) * a) := by
  have hU : 0 < h.U (j+1) := SparsePairs.den_pos hw _
  have hp := zero_lt_one.trans_le (cost_one h (j+1))
  have ht := translateCost_pos c
  have hy : Regular (hybrid d (h.U (j+1)) q (ρ-σ)) := hybrid_good hU hq (sub_nonneg.mpr hr)
  have hr' := le_trans (div_nonneg hc.le (Nat.cast_nonneg _)) (hs.trans hr)
  have he : Regular (enriched d (h.U (j+1)) q (earlyCost (h.P (j+1))) ρ) :=
    enriched_good hU hq hp hr'
  refine hf.compare hy.pos (mul_pos ht hp).le ?_
  intro k
  by_cases hk : k ∈ off (h.U (j+1))
  · have hd := refined_damp h j hu hl hm hc hs hk (repr_dvd _ k)
    change _ ≤ translateCost c * (earlyCost (h.P (j+1)) + len (h.U (j+1)) k) at hd
    rw [← residue_mul hp] at hd
    rw [hybrid, mul_right_comm, inv_mass ω ρ σ f hk]
    have hU' : (0:ℝ) < h.U (j+1) := by exact_mod_cast hU
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (mul_nonneg (scaled_pos hU' _).le (norm_nonneg _))) (residue_pos hq _ _).le).trans_eq ?_
    unfold enriched hybrid
    ring
  rw [inverseOff,drop,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (mul_pos ht hp).le (mul_nonneg (he.pos _).le (norm_nonneg _))

end KAM.III.Lattice
