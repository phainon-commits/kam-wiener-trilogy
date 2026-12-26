import KAM.III.Profile

noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

theorem coeff_bound_ae {f : ℝ → ℂ} (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) (j : ℤ) :
    ‖unitCoeff f j‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=(0:ℝ)) (b:=1)
    (f:=fun x => f x*wave (-j) x) (C:=1)
    (hf.mono fun x hx _ => by rw [norm_mul,wave_real,mul_one]; exact hx)
  simpa [unitCoeff] using h

theorem weightedScore_le {f : ℝ → ℂ} (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    weightedScore f ≤ mass := by
  have hd (j : ℤ) : w j*‖unitCoeff f j‖ ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (coeff_bound_ae hf j) (weight_nonneg j)
  have hs := weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hd
  exact hs.tsum_le_tsum hd weight_summable

theorem weightedScore_bdd :
    BddAbove (weightedScore '' {f : ℝ → ℂ | Measurable f ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ 1}) :=
  ⟨mass, by rintro _ ⟨f,h,rfl⟩; exact weightedScore_le h.2⟩

theorem B_eq_weightedScore (b : ℤ) (p : Phase) :
    B b p = weightedScore (fun x => wave b x*phaseExp p x) := by
  unfold B weightedScore
  apply tsum_congr
  intro j
  congr 2
  unfold unitCoeff
  apply intervalIntegral.integral_congr
  intro x _
  change phaseExp p x * wave (-(j-b)) x = wave b x * phaseExp p x * wave (-j) x
  rw [show -(j-b) = b + -j by omega,wave_add]
  ring

theorem B_le_K (b : ℤ) (p : Phase) : B b p ≤ K := by
  rw [B_eq_weightedScore,K]
  apply le_csSup weightedScore_bdd
  refine ⟨_,⟨?_,?_⟩,rfl⟩
  · exact ((wave_continuous b).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const))).measurable
  · exact Filter.Eventually.of_forall fun x => by simp [wave_real,phaseExp_norm]

theorem C_le_K {T : ℝ} (hT : 0 < T) : C T ≤ K := by
  rw [C,if_neg hT.ne']
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨⟨b,p⟩,rfl⟩
  exact ((mul_le_mul_of_nonneg_right (penalty_le_one hT p.cost_nonneg)
    (B_nonneg b p)).trans_eq (one_mul _)).trans (B_le_K b p)

theorem penalty_diff {T U z : ℝ} (hT : 0 < T) (hTU : T ≤ U) :
    penalty U z ≤ penalty T z + (U-T)/U := by
  have hU := hT.trans_le hTU
  have hn : 0 ≤ (U-T)/U := div_nonneg (sub_nonneg.mpr hTU) hU.le
  unfold penalty
  apply max_le
  · let a := 2*Real.pi*z
    change 1-a/U ≤ max (1-a/T) 0 + (U-T)/U
    rcases le_total a T with ha|ha
    · have hdiff : a/T - a/U ≤ (U-T)/U := by
        have hscale : a/T ≤ 1 := (div_le_one₀ hT).2 ha
        calc
          _ = (a/T)*((U-T)/U) := by field_simp [hT.ne',hU.ne']
          _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale hn
      linarith [le_max_left (1-a/T) 0]
    · have hdiv := div_le_div_of_nonneg_right ha hU.le
      have he : (U-T)/U = 1-T/U := by rw [sub_div,div_self hU.ne']
      linarith [le_max_right (1-a/T) 0]
  · exact add_nonneg (le_max_right _ _) hn

theorem C_diff {T U : ℝ} (hT : 0 < T) (hTU : T ≤ U) :
    C U ≤ C T + mass*((U-T)/U) := by
  have hU := hT.trans_le hTU
  rw [C,if_neg hU.ne']
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨⟨b,p⟩,rfl⟩
  have hh := mul_le_mul_of_nonneg_right (penalty_diff (z:=p.cost) hT hTU) (B_nonneg b p)
  have hc := mul_le_mul_of_nonneg_left (B_le_mass b p)
    (div_nonneg (sub_nonneg.mpr hTU) hU.le)
  change penalty U p.cost * B b p ≤ C T + mass * ((U - T) / U)
  have hobj := objective_le hT b p
  unfold objective at hobj
  nlinarith only [hh,hc,hobj]

/-- The budget comparison used once the short convolution bound and the
relative cost of the phase have been established. -/
theorem retain_budget {T x ε : ℝ} (hT : 0 < T) (_hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 ≤ ε) (p : Phase) (hp : 2*Real.pi*p.cost/T ≤ (1+ε)*x) (b : ℤ) :
    (1-x)*B b p ≤ C T + ε*mass := by
  have h : 1-x ≤ penalty T p.cost + ε := by
    have hε := mul_le_mul_of_nonneg_left hx' he
    have hmax := le_max_left (1-2*Real.pi*p.cost/T) (0:ℝ)
    unfold penalty
    nlinarith only [hp,hε,hmax]
  calc
    _ ≤ (penalty T p.cost+ε)*B b p := mul_le_mul_of_nonneg_right h (B_nonneg b p)
    _ = objective T b p + ε*B b p := by unfold objective; ring
    _ ≤ _ := add_le_add (objective_le hT b p) (mul_le_mul_of_nonneg_left (B_le_mass b p) he)

end KAM.III.Profile
