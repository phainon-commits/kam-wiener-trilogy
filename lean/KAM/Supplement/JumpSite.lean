import KAM.Supplement.JumpCases
import KAM.Supplement.JumpOffset
import KAM.Supplement.WideLower

/-! Recovery when a single observed frequency is specified in advance. -/
noncomputable section
namespace KAM.Supplement

open KAM.I KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X)

/-- The observed real force is supported on the conjugate pair at the prescribed frequency. -/
def oneSite (q : ℕ) (G : X) : Prop :=
  ∀ k : ℤ, k.natAbs ≠ q → G.val k = 0

private theorem oneSite_zero (q : ℕ) : oneSite q 0 := by
  intro k _
  simp

private theorem oneSite_sparse {q : ℕ} {G : X} (h : oneSite q G) : Sparse 1 G := by
  refine ⟨{q}, by simp, ?_⟩
  intro k _ hk
  exact Finset.mem_singleton.mpr (by
    by_contra hne
    exact hk (h k (by simpa only [Int.natAbs_natCast] using hne)))

private theorem oneSite_of_lattice_band {P : ℕ} {G : X} (hb : band P G)
    (hl : ∀ k : ℤ, ¬(P : ℤ) ∣ k → G.val k = 0) : oneSite P G := by
  intro k hk
  by_cases hz : k = 0
  · rw [hz]
    exact G.property.1
  by_cases hp : k.natAbs ≤ P
  · apply hl
    intro hd
    have hd' : P ∣ k.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    exact hk (hp.antisymm (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd'))
  · exact hb k (lt_of_not_ge hp)

private theorem oneSite_avoids {q P : ℕ} {G : X} (hq : ¬ P ∣ q)
    (hg : oneSite q G) : avoid P G := by
  intro k _
  apply hg
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  intro he
  exact hq (he ▸ dvd_mul_left P k.natAbs)

variable {ω : ℝ} {hw : Irrational ω}

private theorem oneSite_P_tests (h : WidePairs hw) :
    testsBelow ω h.P h.Q (fun j => oneSite (h.P j)) (Zd 1) := by
  obtain ⟨n, k, hk⟩ := h.exists_ready
  have ht := lattice_band_testsR k (d := 1) (fun j => oneSite (k.P j))
    (Eventually.of_forall fun _ _ hB hL =>
      oneSite_of_lattice_band (by simpa only [one_mul] using hB) hL)
  intro z hz
  have he : ∀ᶠ j in atTop, pairGap ω (k.toWidePairs.P j) (k.toWidePairs.Q j)
      (oneSite (k.toWidePairs.P j)) z := ht z hz
  rw [hk] at he
  exact (WidePairs.drop_eventually_iff n _).mp he

/-- A prescribed first lattice site realizes the degree-one score. -/
theorem oneSite_P_risk (h : WidePairs hw) (u : JumpInputs ω h.P h.Q h.delayRatio) :
    asymptoticRisk ω h.P h.Q (fun j => oneSite (h.P j))
      (fun j => max (Zd 1) (h.delayRatio j)) := by
  have hcap : caps ω h.P h.Q (fun j => oneSite (h.P j)) (Zd 1) := by
    rw [← Zsharp_one_eq_Zd_one]
    exact (u.sparseUpper 1).mono (Eventually.of_forall fun _ _ hG => oneSite_sparse hG)
  exact recover_max u.transfer u.lower u.delayed (W_le_Zd 1)
    (fun _ => oneSite_zero _) hcap (oneSite_P_tests h)

/-- A prescribed site eventually off the P lattice leaves the central score at its floor. -/
theorem oneSite_off_lattice_risk (h : WidePairs hw)
    (u : JumpInputs ω h.P h.Q h.delayRatio) (q : ℕ → ℕ)
    (hq : ∀ᶠ j in atTop, ¬ h.P j ∣ q j) :
    asymptoticRisk ω h.P h.Q (fun j => oneSite (q j))
      (fun j => max W (h.delayRatio j)) := by
  have hcap : caps ω h.P h.Q (fun j => oneSite (q j)) W := by
    apply u.thin.mono
    filter_upwards [fixed_count_eventually u.top 1, hq] with j hb hd
    intro G hG
    exact ⟨avoid_lattice_zero (oneSite_avoids hd hG),
      count_sparse_mono (count_sparse_low _ (oneSite_sparse hG)) hb⟩
  exact recover_max u.transfer u.lower u.delayed le_rfl (fun _ => oneSite_zero _)
    hcap (u.flat _ (fun _ => oneSite_zero _))

end KAM.Supplement
