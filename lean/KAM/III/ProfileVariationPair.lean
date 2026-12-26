import KAM.III.ProfileFinite
import KAM.III.ProfileVariation

/-! Vary the amplitude of a single real Fourier pair. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

def pairSeq (p : Phase) (j k : ℤ) : ℂ := if pair j k then p.seq k else 0

def pairPhase (p : Phase) (j : ℤ) : Phase where
  seq := pairSeq p j
  weighted := p.weighted.of_nonneg_of_le
    (fun k => mul_nonneg (KAM.I.Wiener.weight_pos s k).le (norm_nonneg _)) (fun k => by
      unfold pairSeq
      split
      · exact le_rfl
      · rw [norm_zero,mul_zero]
        exact mul_nonneg (KAM.I.Wiener.weight_pos s k).le (norm_nonneg _))
  real := fun k => by
    unfold pairSeq
    by_cases h : pair j k
    · rw [if_pos h,if_pos ((pair_neg j k).mpr h),p.real]
    · exact by
        rw [if_neg h,if_neg (fun h' => h ((pair_neg j k).mp h')),map_zero]
  mean_zero := by simp [pairSeq,p.mean_zero]

def shrinkPair (p : Phase) (j : ℤ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Phase where
  seq := fun k => if pair j k then ((1-t:ℝ):ℂ)*p.seq k else p.seq k
  weighted := p.weighted.of_nonneg_of_le
    (fun k => mul_nonneg (KAM.I.Wiener.weight_pos s k).le (norm_nonneg _)) (fun k => by
      dsimp only
      split
      · have ht'' : |1-t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht')]; linarith
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right ht'' (norm_nonneg _)).trans_eq (one_mul _))
          (KAM.I.Wiener.weight_pos s k).le
      · exact le_rfl)
  real := fun k => by
    dsimp only
    by_cases h : pair j k
    · rw [if_pos h,if_pos ((pair_neg j k).mpr h),map_mul,Complex.conj_ofReal,p.real]
    · rw [if_neg h,if_neg (fun h' => h ((pair_neg j k).mp h')),p.real]
  mean_zero := by simp [p.mean_zero]

theorem shrinkPair_seq (p : Phase) (j k : ℤ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (shrinkPair p j t ht ht').seq k = p.seq k-(t:ℂ)*(pairPhase p j).seq k := by
  change (if pair j k then ((1-t:ℝ):ℂ)*p.seq k else p.seq k) =
    p.seq k-(t:ℂ)*(pairSeq p j k)
  unfold pairSeq
  split_ifs <;> push_cast <;> ring

theorem shrinkPair_cost (p : Phase) (j : ℤ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (shrinkPair p j t ht ht').cost = p.cost-t*(KAM.I.Wiener.weight s j*pairSize p j) := by
  let F := KAM.I.Wiener.weight s j
  have h (k : ℤ) : KAM.I.Wiener.weight s k * ‖(shrinkPair p j t ht ht').seq k‖ +
      (t*F)*(if pair j k then ‖p.seq k‖ else 0) =
      KAM.I.Wiener.weight s k * ‖p.seq k‖ := by
    change _*‖(if pair j k then ((1-t:ℝ):ℂ)*p.seq k else p.seq k)‖ + _ = _
    split_ifs with h
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'),pair_weight h]
      change F*((1-t)*‖p.seq k‖)+t*F*‖p.seq k‖ = _
      ring
    · simp
  have hp := (shrinkPair p j t ht ht').weighted
  have hs := (pairSize_summable p j).mul_left (t*F)
  have he := tsum_congr (L:=SummationFilter.unconditional ℤ) h
  rw [Summable.tsum_add hp hs,tsum_mul_left] at he
  change (shrinkPair p j t ht ht').cost + t*F*pairSize p j = p.cost at he
  linarith only [he]

theorem shrinkPair_value (p : Phase) (j : ℤ) {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (shrinkPair p j t ht ht').val x = p.val x-t*(pairPhase p j).val x := by
  let q := pairPhase p j
  have he : (shrinkPair p j t ht ht').seq = p.seq - (t:ℂ) • q.seq :=
    funext fun k => shrinkPair_seq p j k ht ht'
  unfold Phase.val
  rw [he,p.stripMem.eval_sub (q.stripMem.scale (t:ℂ)).1 (z:=x) (by simp),
    eval_scale,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem pairSize_two {p : Phase} {j : ℤ} (hj : j ≠ 0) : pairSize p j = 2*‖p.seq j‖ := by
  have hne : j ≠ -j := by omega
  unfold pairSize
  rw [tsum_eq_sum (s:=({j,-j}:Finset ℤ)) (fun k hk => if_neg (by
    unfold pair
    simpa using hk))]
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
  simp [pair,p.real j]
  ring

theorem pair_l2_eq {p : Phase} {j : ℤ} (hj : j ≠ 0) :
    (∫ x in (0:ℝ)..1, (pairPhase p j).val x^2) = 2*‖p.seq j‖^2 := by
  let S : Finset ℤ := {j,-j}
  let q := pairPhase p j
  have hp (x : ℝ) : eval q.seq x = poly S p.seq x := by
    unfold eval poly
    rw [tsum_eq_sum (s:=S) (fun k hk => by
      change pairSeq p j k*wave k x = 0
      have h : ¬ pair j k := by simpa [S,pair] using hk
      rw [pairSeq,if_neg h,zero_mul])]
    exact Finset.sum_congr rfl fun k hk => by
      have h : pair j k := by simpa [S,pair] using hk
      change pairSeq p j k*wave k x = _
      rw [pairSeq,if_pos h]
  have he (x : ℝ) : poly S p.seq x*conj (poly S p.seq x) =
      ((q.val x^2:ℝ):ℂ) := by
    rw [← hp,← q.real.eval_real x,Complex.conj_ofReal,← Complex.ofReal_mul,pow_two]
    rfl
  have ht := poly_parseval S p.seq
  simp_rw [he] at ht
  have hh : (∫ x in (0:ℝ)..1, ((q.val x^2:ℝ):ℂ)) =
      Complex.ofReal (∫ x in (0:ℝ)..1, q.val x^2) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm ((q.continuous.pow 2).intervalIntegrable _ _)
  rw [hh] at ht
  have hs := Complex.ofReal_injective ht
  have hn : j ≠ -j := by omega
  rw [hs]
  unfold S
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,p.real j,Complex.norm_conj]
  ring

end KAM.III.Profile
