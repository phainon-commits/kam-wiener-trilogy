import KAM.I.Arithmetic
import KAM.I.FitShell
import KAM.I.GridEnvelope

/-! The scale envelope for the physical multiplier and the dyadic cutoff. -/
namespace KAM.I.Fit
open Strip Envelope Grid
variable {ω A t c : ℝ} {q m : ℕ}

theorem M_nonneg (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t) (m : ℕ) :
    0 ≤ M m (K ω A) t := by
  have h := (K_weight ω A).le_M (m := m) hb ht.le 0
  simpa using h

theorem phi_M (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t) (hq : 0 < q)
    (m : ℕ) :
    phi ω A (min (q:ℝ) (1/t)) * cut t q ^ m ≤ M m (K ω A) t := by
  rw [mul_comm]
  have hp : 0 < cut t q := by unfold cut; positivity
  apply scaled_sup_le (pow_pos hp m)
  intro k
  split
  · rename_i hk
    have hcut : cut t q ≤ cut t k := by
      unfold cut
      rcases min_le_iff.mp hk with hk|hk
      · exact min_le_min_left _ (mul_le_mul_of_nonneg_left hk ht.le)
      · apply le_min (min_le_left _ _)
        exact (min_le_left _ _).trans ((div_le_iff₀' ht).mp hk)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hcut m)
      (K_nonneg ω A k)).trans ((K_weight ω A).le_M hb ht.le k)
  · rw [mul_zero]
    exact M_nonneg hb ht m

theorem phi_half (hω : Irrational ω) (hb : BddAbove (Set.range (K ω A)))
    (ht : 0 < t) (hq : 0 < q)
    (h : weight m (K ω A) t / 2 < K ω A q * min 1 (t*q)^m) :
    phi ω A (min (q:ℝ) (1/t)) ≤ 2 * K ω A q := by
  rw [weight_eq_M m (K_weight ω A) (fun _ hn => K_pos hω A hn) hb ht] at h
  have hp : 0 < cut t q := by unfold cut; positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp m)
  apply (phi_M hb ht hq m).trans
  rw [mul_assoc]
  unfold cut
  linarith

theorem choose_cutoff (ht : 0 < t) (hs : t ≤ c) :
    ∃ N : ℕ, t * size N ≤ c ∧ c < t * size (N+1) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (c/t)
  have he : ∃ n, c < t * size n := by
    refine ⟨b,(div_lt_iff₀' ht).mp (hb.trans ?_)⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := b))
  have hn := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h] at hn
    simp [size] at hn
    exact False.elim ((not_lt.mpr hs) hn)
  | succ n =>
    rw [h] at hn
    exact ⟨n,le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega)),hn⟩

theorem size_step (n : ℕ) : (size (n+1) : ℝ) = 2 * size n := by
  simp [size,pow_succ,mul_comm]

end KAM.I.Fit
