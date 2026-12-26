import KAM.III.ProfileBesselPositive
import KAM.III.ProfileCertificateActual

/-! The small-budget profile as the maximum of the real Bessel series. -/
noncomputable section
namespace KAM.III.Profile
open Set

def firstHarmonicBesselScore (z : ℝ) : ℝ :=
  W*besselJ 0 z + ∑' n : ℕ, (w (1-((n:ℤ)+1))+w (1+((n:ℤ)+1)))*besselJ (n+1) z

theorem firstHarmonicBesselScore_eq {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    firstHarmonicBesselScore z = B 1 (cosinePhase z) := by
  let f := fun k : ℤ => w k*besselJ (k-1).natAbs z
  let a := fun k : ℤ => f (k+1)
  have hdom (k : ℤ) : besselJ (k-1).natAbs z ≤ 1 := by
    rw [← bessel_norm hz hz' (k-1)]
    exact coeff_bound (fun x => (phaseExp_norm (cosinePhase z) x).le) _
  have hf : Summable f := weight_summable.of_nonneg_of_le
    (fun k => mul_nonneg (weight_nonneg k) (besselJ_nonneg hz hz' _))
    (fun k => (mul_le_mul_of_nonneg_left (hdom k) (weight_nonneg k)).trans_eq (mul_one _))
  let E : ℤ ≃ ℤ := Equiv.addRight 1
  have ha : Summable a := hf.comp_injective E.injective
  have hu : Summable (fun n : ℕ => a n) := ha.comp_injective Nat.cast_injective
  have hv : Summable (fun n : ℕ => a (-((n:ℤ)+1))) :=
    ha.comp_injective (fun i j h => by omega)
  rw [cosine_score_bessel hz hz']
  change _ = ∑' k, f k
  rw [← E.tsum_eq f]
  change _ = ∑' k, a k
  rw [tsum_of_nat_of_neg_add_one hu hv,← hu.sum_add_tsum_nat_add 1]
  have h0 : (∑ n ∈ Finset.range 1, a n) = W*besselJ 0 z := by simp [a,f,W]
  have hplus (n : ℕ) : a ((n+1:ℕ):ℤ) = w (1+((n:ℤ)+1))*besselJ (n+1) z := by
    dsimp only [a,f]
    push_cast
    rw [add_sub_cancel_right,show ((n:ℤ)+1).natAbs = n+1 by omega]
    exact congrArg (fun k : ℤ => w k*besselJ (n+1) z) (add_comm _ _)
  have hminus (n : ℕ) : a (-((n:ℤ)+1)) = w (1-((n:ℤ)+1))*besselJ (n+1) z := by
    dsimp only [a,f]
    rw [add_sub_cancel_right,Int.natAbs_neg,show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
    exact congrArg (fun k : ℤ => w k*besselJ (n+1) z) (by ring)
  rw [h0,add_assoc,← Summable.tsum_add ((summable_nat_add_iff 1).2 hu) hv]
  unfold firstHarmonicBesselScore
  congr 1
  exact tsum_congr fun n => by rw [hplus,hminus,add_mul,add_comm]

theorem small_budget_bessel_max {T : ℝ} (hT : 0 < T) (hT' : T ≤ 40) :
    ∃ z ∈ Ico (0:ℝ) 0.35, C T = penalty T z*firstHarmonicBesselScore z ∧
      ∀ y ∈ Icc (0:ℝ) 0.35, penalty T y*firstHarmonicBesselScore y ≤ C T := by
  have hK : K ≤ 7.241 :=
    Certificate.cluster_constant_interval.2.1.le.trans (by norm_num)
  obtain ⟨z,hz,heq,hmax⟩ := small_budget_cosine_max hT hT' hK
  have hB (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 0.35) :
      objective T 1 (cosinePhase y) = penalty T y*firstHarmonicBesselScore y := by
    rw [objective,cosine_cost,abs_of_nonneg hy,firstHarmonicBesselScore_eq hy (hy'.trans (by norm_num))]
  exact ⟨z,hz,heq.trans (hB _ hz.1 hz.2.le),
    fun y hy => (hB y hy.1 hy.2).symm.le.trans ((hmax y hy).trans_eq heq.symm)⟩

end KAM.III.Profile
