import KAM.I.CoeffTails
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp

namespace KAM.I.Coeff

/-- Discrete tail majorant of the normalized inverse-square divisors. -/
noncomputable def tailProfile (z : ℂ) (σ : ℝ) (N : ℕ) : ℝ :=
  sSup (kernelWeight z σ '' Set.Ici N)

theorem tailProfile_set_bounded (z : ℂ) (σ : ℝ) (N : ℕ)
    (hb : BddAbove (Set.range (kernelWeight z σ))) :
    BddAbove (kernelWeight z σ '' Set.Ici N) := by
  refine hb.mono ?_
  rintro _ ⟨q,_,rfl⟩
  exact ⟨q,rfl⟩

theorem weight_le_tailProfile (z : ℂ) (σ : ℝ) (N q : ℕ) (hq : N ≤ q)
    (hb : BddAbove (Set.range (kernelWeight z σ))) :
    kernelWeight z σ q ≤ tailProfile z σ N := by
  apply le_csSup (tailProfile_set_bounded z σ N hb)
  exact ⟨q,hq,rfl⟩

/-- Supremum comparison at different tail cutoffs via multiples.
The nonzero denominators are the nonresonance condition on the phase. -/
theorem tailProfile_scale (z : ℂ) (hz : ‖z‖ = 1) (σ : ℝ) (l N M : ℕ)
    (hl : 0 < l) (hN : 0 < N) (hM : M ≤ l*N)
    (hd : ∀ q > 0, 0 < divisor z q)
    (hb : BddAbove (Set.range (kernelWeight z σ))) :
    ((l : ℝ)^(-σ)/(l : ℝ)^2)*tailProfile z σ N ≤ tailProfile z σ M := by
  let c := (l : ℝ)^(-σ)/(l : ℝ)^2
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hlR _) (sq_pos_of_pos hlR)
  have hbound : tailProfile z σ N ≤ tailProfile z σ M / c := by
    have hne : (kernelWeight z σ '' Set.Ici N).Nonempty := ⟨_,⟨N,Set.mem_Ici.mpr le_rfl,rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨q,hq,rfl⟩
    have hqp : 0 < l*q := Nat.mul_pos hl (lt_of_lt_of_le hN hq)
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact (kernelWeight_multiple z hz σ l q hl (hd _ hqp)).trans
      (weight_le_tailProfile z σ M (l*q) (hM.trans (Nat.mul_le_mul_left l hq)) hb)
  change c * tailProfile z σ N ≤ tailProfile z σ M
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp hbound

/-- A majorant at the output and carrier of the tail test controls the
unshifted divisor profile, with the same fixed-multiple factor. -/
theorem tail_test_sup_lower (z : ℂ) (hz : ‖z‖ = 1) (σ : ℝ) (n N : ℕ)
    (hn : 0 < n) (hd : ∀ q > 0, 0 < divisor z q)
    (hb : BddAbove (Set.range (kernelWeight z σ))) (Y : ℝ)
    (test : ∀ Q : ℕ, 2*(n-1) < Q → N < Q-(n-1) → N < Q →
        kernelWeight z σ Q ≤ Y) :
    (((2*n+1 : ℕ) : ℝ)^(-σ)/((2*n+1 : ℕ) : ℝ)^2)*tailProfile z σ (N+1) ≤ Y := by
  let l := 2*n+1
  have hl : 0 < l := by dsimp [l]; omega
  have hscale := tailProfile_scale z hz σ l (N+1) (l*(N+1)) hl (by omega) le_rfl hd hb
  refine hscale.trans ?_
  have hne : (kernelWeight z σ '' Set.Ici (l*(N+1))).Nonempty := ⟨_,⟨l*(N+1),Set.mem_Ici.mpr le_rfl,rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨Q,hQ,rfl⟩
  obtain ⟨ha,hb',hc⟩ := star_tail_indices n N (N+1) hn (by omega)
  apply test Q
  · exact ha.trans_le hQ
  · exact hb'.trans_le (Nat.sub_le_sub_right hQ _)
  · exact hc.trans_le hQ

end KAM.I.Coeff
