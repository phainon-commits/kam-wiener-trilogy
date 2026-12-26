import KAM.III.CellSmooth

/-! An integration by parts estimate with the denominator controlled only on the integration arc. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


variable {A H G₁ G₂ : ℝ → ℝ} {M r Z : ℝ}

theorem ibp (ha : Weight A M) (hab : a ≤ b) (hr : 0 < r)
    (hh : ∀ x, HasDerivAt H (G₁ x) x) (hg : ∀ x, HasDerivAt G₁ (G₂ x) x)
    (hc : Continuous G₂)
    (h₁ : ∀ x ∈ Set.Icc a b, r ≤ |G₁ x|) (h₂ : ∀ x ∈ Set.Icc a b, |G₂ x| ≤ Z) :
    ‖∫ x in a..b, (A x:ℂ)*waveR (H x)‖ ≤ 2*(1/r)+(M/r+Z/r^2)*(b-a) := by
  let R := A/G₁
  let R' := fun x => (deriv A x*G₁ x-A x*G₂ x)/(G₁ x)^2
  let E := fun x => waveR (H x)
  let E' := fun x => mode 1*(G₁ x:ℂ)*E x
  have hG : Continuous G₁ := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have hE (x : ℝ) : HasDerivAt E (E' x) x := waveR_deriv (hh x)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun x => (hE x).continuousAt)
  have hEc' : Continuous E' :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hG)).mul hEc
  have hpos (x : ℝ) (hx : x ∈ Set.Icc a b) : G₁ x ≠ 0 :=
    abs_pos.mp (hr.trans_le (h₁ x hx))
  have hR (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt R (R' x) x :=
    (ha.smooth x).hasDerivAt.div (hg x) (hpos x hx)
  have hRc : ContinuousOn R (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ha.cont.continuousOn.div hG.continuousOn hpos
  have hRc' : ContinuousOn R' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ((ha.regular.mul hG).sub (ha.cont.mul hc)).continuousOn.div (hG.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hpos x hx))
  have hb (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖(R x:ℂ)*E x‖ ≤ 1/r := by
    rw [norm_mul,show ‖E x‖=1 from waveR_norm _,mul_one,Complex.norm_real,Real.norm_eq_abs]
    unfold R
    rw [Pi.div_apply,abs_div]
    exact div_le_div₀ zero_le_one (ha.bound x) hr (h₁ x hx)
  have hs := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=fun x => (R x:ℂ)) (u':=fun x => (R' x:ℂ)) (v:=E) (v':=E')
    (Complex.continuous_ofReal.comp_continuousOn hRc) hEc.continuousOn
    (fun x hx => (hR x (by rw [min_eq_left hab,max_eq_right hab] at hx; exact Set.Ioo_subset_Icc_self hx)).ofReal_comp)
    (fun x _ => hE x) (Complex.continuous_ofReal.comp_continuousOn hRc').intervalIntegrable
    (hEc'.intervalIntegrable _ _)
  have hi : mode 1*(∫ x in a..b, (A x:ℂ)*waveR (H x)) =
      ∫ x in a..b, (R x:ℂ)*E' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hne := Complex.ofReal_ne_zero.mpr (hpos x hx)
    simp only [R,Pi.div_apply,E',E,Complex.ofReal_div]
    field_simp
  have hq : ‖∫ x in a..b, (R' x:ℂ)*E x‖ ≤ (M/r+Z/r^2)*(b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have ht := Set.Ioc_subset_Icc_self hx
    rw [norm_mul,show ‖E x‖=1 from waveR_norm _,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact quotient_estimate hr (ha.bound _) (ha.rate _) (h₁ x ht) (h₂ x ht)
  have hn : 1 ≤ ‖mode 1‖ := by
    rw [norm_mode]
    norm_num
    linarith [Real.pi_gt_three]
  refine (le_mul_of_one_le_left (norm_nonneg _) hn).trans ?_
  rw [← norm_mul,hi,hs,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (hb b ⟨hab,le_rfl⟩) (hb a ⟨le_rfl,hab⟩))) hq)

end KAM.III.Cells
