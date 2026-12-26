import KAM.III.RationalCutoffNested

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set Finset MeasureTheory intervalIntegral

def rationalIBPCost (M K : ℝ) := 4*M+M*(10*K+10)*(15*Real.pi+1)

theorem rational_cutoff_grid_ibp {χ χ' φ : ℝ → ℝ} {A A' : ℝ → ℂ}
    {η Λ M K C₅ : ℝ} (hη : 0 < η) (hΛ : 0 < Λ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C₅)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (D : ℕ → ℝ → ℝ) (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D 0 x) x)
    (hD : ∀ k ≤ 4, ∀ x, HasDerivAt (D k) (D (k+1) x) x)
    (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ)
    (hB : ∀ x ∈ Icc (a 0) (a n), ‖A x‖ ≤ M)
    (hC₅ : ∀ x ∈ Icc (a 0) (a n), |D 5 x| ≤ C₅)
    (hwidth : ∀ k < n, C₅*(a (k+1)-a k)^5 ≤ η) :
    let F := fun x => ((1-χ (D 0 x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)
    ‖∫ x in a 0..a n, F x‖ ≤
      ((n:ℝ)*rationalIBPCost M K+2*(∫ x in a 0..a n, ‖A' x‖))/(η*(‖mode 1‖*Λ)) := by
  let F := fun x => ((1-χ (D 0 x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)
  have hDc (k : ℕ) (hk : k ≤ 4) : Continuous (D k) :=
    continuous_iff_continuousAt.mpr (fun x => (hD k hk x).continuousAt)
  have hχ₀ : Continuous χ := continuous_iff_continuousAt.mpr (fun x => (hχ x).continuousAt)
  have hAc₀ : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hEc : Continuous (fun x => KAM.II.Packet.waveR (φ x)) :=
    continuous_iff_continuousAt.mpr (fun x => (KAM.II.Packet.waveR_deriv (hφ x)).continuousAt)
  have hFc : Continuous F :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub
      (hχ₀.comp ((hDc 0 (by omega)).div_const η)))).mul hAc₀).mul hEc
  have hDen₀ : 0 < ‖mode 1‖*Λ := by
    rw [norm_mode]
    norm_num
    positivity
  have hLocal (k : ℕ) (hk : k < n) :
      ‖∫ x in a k..a (k+1), F x‖ ≤
        (rationalIBPCost M K+2*(∫ x in a k..a (k+1), ‖A' x‖))/(η*(‖mode 1‖*Λ)) := by
    have hkk := ha (Nat.le_succ k)
    have hS := Icc_subset_Icc (ha (Nat.zero_le k)) (ha (Nat.succ_le_of_lt hk))
    obtain ⟨T,hT,hT₀,hT₁,hE⟩ := fastTaylor_C5 D hkk hC hη.le
      (fun i hi x _ => hD i hi x) (fun x hx => hC₅ x (hS hx)) (hwidth k hk)
    have H := rational_cutoff_taylor_ibp hkk hη hΛ hM hK (by positivity) hχ hχc hχB hχD
      hOne hZero (D 0) (D 1) T hA hAc hφ (hD 0 (by omega)) (hDc 1 (by omega))
      (fun x hx => hB x (hS hx)) hT₀ hT₁ hE
    refine H.trans ?_
    have T' : (T.natDegree:ℝ) ≤ 4 := by exact_mod_cast hT
    have hBound : M*((10*K+10)*(3*(T.natDegree+1)*Real.pi+1)/η) ≤
        M*((10*K+10)*(15*Real.pi+1)/η) := by
      gcongr
      linarith only [T']
    refine (div_le_div_of_nonneg_right
      (add_le_add (add_le_add le_rfl hBound) le_rfl) hDen₀.le).trans_eq ?_
    unfold rationalIBPCost
    ring
  change ‖∫ x in a 0..a n, F x‖ ≤ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hFc.intervalIntegrable _ _)]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun k hk => hLocal k (mem_range.mp hk))).trans_eq ?_)
  rw [← sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hAc.norm.intervalIntegrable _ _)]

end KAM.III
