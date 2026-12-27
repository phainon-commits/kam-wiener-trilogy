import KAM.Supplement.BandLowJets
import KAM.Supplement.SlopePhase
import KAM.Supplement.VarBounds

/-! A fixed support bounds the phase cost by either its largest
coefficient or the total mass of its third derivative. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile

def bandPhaseWeight (d : ℕ) : ℝ := ((d:ℝ)+1)^Profile.s

theorem band_phaseWeight_pos (d : ℕ) : 0 < bandPhaseWeight d := by
  unfold bandPhaseWeight
  positivity

theorem band_phaseWeight_bound {d : ℕ} {i : ℤ} (hi : i.natAbs≤d) :
    Wiener.weight Profile.s i ≤ bandPhaseWeight d := by
  have hAbs : |(i:ℝ)|≤d := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr hi
  apply Real.rpow_le_rpow (by positivity)
    (max_le (le_add_of_nonneg_left (Nat.cast_nonneg d))
      (hAbs.trans (le_add_of_nonneg_right zero_le_one)))
    (by norm_num [Profile.s,r])

theorem band_phase_cost {d : ℕ} {p : Phase} (hp : degree d p) {M : ℝ} (_hM : 0≤M)
    (h : ∀ i : ℤ, ‖p.seq i‖≤M) :
    p.cost≤(2*(d:ℝ)+1)*bandPhaseWeight d*M := by
  unfold Phase.cost Wiener.size
  rw [tsum_eq_sum (s := Wiener.indices d) (fun i hi => by
    rw [hp i (lt_of_not_ge fun hh => hi ((Wiener.mem_indices _ _).mpr hh)),norm_zero,mul_zero])]
  refine (Finset.sum_le_sum (s := Wiener.indices d) fun i hi =>
    mul_le_mul (band_phaseWeight_bound ((Wiener.mem_indices _ _).mp hi)) (h i)
      (norm_nonneg _) (band_phaseWeight_pos d).le).trans_eq ?_
  have hCard : (Wiener.indices d).card=2*d+1 := by rw [Wiener.indices,Int.card_Icc]; omega
  rw [Finset.sum_const,nsmul_eq_mul,hCard]
  push_cast
  ring

theorem band_phase_mem {d : ℕ} {p : Phase} (hp : degree d p) (n : ℕ) :
    Mem 0 (bandDerivative n p.seq) := by
  apply summable_of_ne_finset_zero (s := Wiener.indices d)
  intro i hi
  rw [Strip.mass,bandDerivative,Coeff.diagonal_apply,
    hp i (lt_of_not_ge fun h => hi ((Wiener.mem_indices _ _).mpr h)),mul_zero,norm_zero,mul_zero]

theorem band_phase_slope_real (p : Phase) :
    RealSeq (bandDerivative 3 p.seq) := by
  intro i
  simp only [bandDerivative,Coeff.diagonal_apply,mode_flip,p.real i,map_mul,map_pow]

theorem band_phase_cost_lower {d : ℕ} {p : Phase} (hp : degree d p) :
    p.cost ≤ bandPhaseWeight d*(∑' i : ℤ, ‖bandDerivative 3 p.seq i‖) := by
  unfold Phase.cost Wiener.size
  rw [← tsum_mul_left]
  refine p.weighted.tsum_le_tsum (fun i => ?_) (((band_phase_mem hp 3).abs_summable le_rfl).mul_left _)
  by_cases hi : i.natAbs≤d
  · by_cases hi₀ : i=0
    · simp [hi₀,p.mean_zero,bandDerivative,Coeff.diagonal_apply]
    have hAbs : 1≤|(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    have hMode : 1≤‖mode i‖ := by
      rw [norm_mode]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hAbs
    rw [bandDerivative,Coeff.diagonal_apply,norm_mul,norm_pow]
    have h := le_mul_of_one_le_left (norm_nonneg (p.seq i))
      (one_le_pow₀ hMode (n := 3))
    exact mul_le_mul (band_phaseWeight_bound hi) h (norm_nonneg _) (band_phaseWeight_pos d).le
  · simp [hp i (lt_of_not_ge hi),bandDerivative,Coeff.diagonal_apply]

theorem band_normalized_third {d : ℕ} {p : Phase} (hp : degree d p)
    (h : 0 < p.cost) :
    let R := ∑' i : ℤ, ‖bandDerivative 3 p.seq i‖
    0 < R ∧ SparseSlope d d (normalizeSlope R (bandDerivative 3 p.seq)) := by
  let R := ∑' i : ℤ, ‖bandDerivative 3 p.seq i‖
  have hR : 0<R := by
    by_contra! hR
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (band_phaseWeight_pos d).le hR))
      (h.trans_le (band_phase_cost_lower hp))
  refine ⟨hR,normalized_sparse hR (band_phase_slope_real p) ?_ ?_ ?_ (half_le_self hR.le) le_rfl⟩
  · simp [bandDerivative,Coeff.diagonal_apply,p.mean_zero]
  · intro i hi
    simp [bandDerivative,Coeff.diagonal_apply,hp i hi]
  · obtain ⟨T,hT,hTmem⟩ := degree_sparse hp
    refine ⟨T,hT,fun q hq h => hTmem q hq ?_⟩
    intro hz
    exact h (by simp [bandDerivative,Coeff.diagonal_apply,hz])

theorem band_phase_real_deriv {d : ℕ} {p : Phase} (hp : degree d p) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (eval (bandDerivative n p.seq) (t:ℂ)).re)
      (eval (bandDerivative (n+1) p.seq) (x:ℂ)).re x := by
  have he : D (bandDerivative n p.seq) = bandDerivative (n+1) p.seq := by
    funext i
    simp only [D,bandDerivative,Coeff.diagonal_apply,pow_succ]
    ring
  rw [← he]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Shell.deriv_at_axis (band_phase_mem hp n) (he.symm ▸ band_phase_mem hp (n+1)) x)

end KAM.Supplement
