import KAM.III.PairQuietDamp
import KAM.III.FlowInputs

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω : ℝ} {hw : Irrational ω} {L d : ℕ} {ρ σ c a q : ℝ} {f : Seq}

theorem Realization.quiet_inverse_control (h : Realization hw) (j : ℕ)
    (hu : 8*(blocks j).U.curr < (blocks j).P.curr) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M (blocks j).P.curr) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Control d (blocks j).U.curr ρ f a) :
    Control d (blocks j).U.curr (ρ-σ) (inverseOff (blocks j).U.curr ω f)
      (single c*(blocks j).U.curr*a) := by
  let w := h.quiet_window j hu
  have hP : w.P=(blocks j).U.curr := (h.U j).symm
  have hQ : w.Q=(blocks j).P.curr := (h.P j).symm
  have hw' : 8*(w.P:ℝ) ≤ w.Q := by rw [hP,hQ]; exact_mod_cast hu.le
  have hm' : (L:ℝ) ≤ High.M w.Q := by rwa [hQ]
  have hU : (0:ℝ) < (blocks j).U.curr := by rw [← hP]; exact w.Ppos
  have ht := single_pos c
  refine hf.compare (scaled_pos hU) (by positivity) ?_
  intro k
  by_cases hk : k ∈ off (blocks j).U.curr
  · rw [inv_mass ω ρ σ f hk]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (scaled_pos hU _).le (norm_nonneg _))
    rw [← hP] at hk ⊢
    exact h.quiet_single_damp hw' hl hm' hc hs hk
  rw [inverseOff,drop,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (scaled_pos hU _).le (norm_nonneg _))

theorem Realization.quiet_inverse_relay (h : Realization hw) (j : ℕ) (hq₀ : (blocks j).loud=false)
    (hu : 8*(blocks j).U.curr < (blocks j).P.curr) (hl : 0 < L)
    (hm : (L:ℝ) ≤ High.M (blocks j).P.curr) (hc : 0 < c) (hs : c/L ≤ σ)
    (hr : σ ≤ ρ) (hq : 0 < q)
    (hf : Bound (enriched d (blocks j).U.curr q (earlyCost (blocks j).P.curr) ρ) f a) :
    Bound (hybrid d (blocks j).U.curr q (ρ-σ)) (inverseOff (blocks j).U.curr ω f)
      (translateCost c*earlyCost (blocks j).P.curr*a) := by
  let U := (blocks j).U.curr
  let p := ((blocks j).P.curr:ℝ)
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hp : 0 < earlyCost p := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)) _
  have ht := translateCost_pos c
  have hy : Regular (hybrid d U q (ρ-σ)) := hybrid_good hU hq (sub_nonneg.mpr hr)
  have hr' := le_trans (div_nonneg hc.le (Nat.cast_nonneg _)) (hs.trans hr)
  have he : Regular (enriched d U q (earlyCost p) ρ) := enriched_good hU hq hp hr'
  refine hf.compare hy.pos (mul_pos ht hp).le ?_
  intro k
  by_cases hk : k ∈ off U
  · have hd := h.quiet_refined_damp j hq₀ hu hl hm hc hs hk (repr_dvd _ k)
    change _ ≤ translateCost c*(earlyCost p+len U k) at hd
    rw [← residue_mul hp] at hd
    rw [hybrid,mul_right_comm,inv_mass ω ρ σ f hk]
    have hU' : (0:ℝ) < U := Nat.cast_pos.mpr hU
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (mul_nonneg (scaled_pos hU' _).le (norm_nonneg _))) (residue_pos hq _ _).le).trans_eq ?_
    unfold enriched hybrid
    ring
  rw [inverseOff,drop,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (mul_pos ht hp).le (mul_nonneg (he.pos _).le (norm_nonneg _))

end KAM.III.History
