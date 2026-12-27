import KAM.Supplement.NumBesselDeriv

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile Set
open scoped ComplexConjugate

theorem modeHarmonic_even (k : ℕ) (j : ℤ) (z : ℝ) :
    harmonicDerivative k (-j) z = harmonicDerivative k j z := by
  induction k generalizing j with
  | zero => simpa only [harmonicDerivative_zero] using cosineExp_fourier_even z j
  | succ k ih =>
    rw [modeHarmonic_step,modeHarmonic_step,show -j-1= -(j+1) by omega,
      show -j+1= -(j-1) by omega,ih,ih,add_comm]

theorem modeHarmonicScore_second {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    harmonicScore 2 z ≤ -1.4 := by
  have hm : z ≤ 1.5 := hz'.trans (by norm_num)
  have h0 := (modeBessel_bounds hz hm 0 1).1
  have h1 := (modeBessel_bounds hz hm 1 1).1
  have h2 := (modeBessel_head hz hm 2).2
  have h3 := (modeBessel_head hz hm 3).2
  norm_num [modeBesselPartial,besselTerm,Finset.sum_range_succ,Nat.factorial_succ] at h0 h1 h2 h3
  have hz2 : z^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hz hz' 2
  have hz3 : z^3 ≤ z := by
    rw [show z^3=z^2*z by ring]
    simpa using mul_le_mul_of_nonneg_right hz2 hz
  have hj0 : (harmonicDerivative 2 0 z).re ≤ -(5/16:ℝ) := by
    rw [modeJ0_second]
    linarith only [h0,h2,hz2]
  have hj1 : (conj Complex.I*harmonicDerivative 2 1 z).re ≤ 0 := by
    rw [modeJ1_second]
    linarith only [h1,h3,hz3,hz]
  let c (j : ℤ) := (if j=1 then (13/16:ℝ)*W else 0)+
    (if j=0 then w 0/2 else 0)+(if j=2 then w 2/2 else 0)
  have hcs : Summable c := by
    apply summable_of_ne_finset_zero (s:=({0,1,2}:Finset ℤ))
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [c,hj.1,hj.2.1,hj.2.2]
  have hcsum : (∑' j, c j) = (13/16:ℝ)*W+w 0/2+w 2/2 := by
    rw [tsum_eq_sum (s:=({0,1,2}:Finset ℤ))]
    · norm_num [c,Finset.sum_insert]
      ring
    · intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      simp [c,hj.1,hj.2.1,hj.2.2]
  have hb (j : ℤ) : harmonicScoreTerm 2 j z ≤ w j/2-c j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ (j≠0 ∧ j≠1 ∧ j≠2) by omega) with rfl|rfl|rfl|⟨h0',h1',h2'⟩
    · have h := mul_nonpos_of_nonneg_of_nonpos (weight_nonneg 0) hj1
      norm_num [harmonicScoreTerm,c,modeHarmonic_even] at h ⊢
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left hj0 (weight_nonneg 1)
      norm_num [harmonicScoreTerm,c,W] at h ⊢
      linarith only [h]
    · have h := mul_nonpos_of_nonneg_of_nonpos (weight_nonneg 2) hj1
      norm_num [harmonicScoreTerm,c] at h ⊢
      linarith only [h]
    · have h : (conj (Complex.I^(j-1).natAbs) * harmonicDerivative 2 (j-1) z).re ≤ 1/2 := by
        refine (Complex.re_le_norm _).trans ?_
        simpa only [norm_mul,Complex.norm_conj,norm_pow,Complex.norm_I,one_pow,one_mul] using
          harmonicDerivative_second_norm (j-1) z
      simpa [harmonicScoreTerm,c,h0',h1',h2',div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left h (weight_nonneg j)
  have hs := (Summable.of_norm_bounded weight_summable (fun j => harmonicScoreTerm_norm 2 j z)).tsum_le_tsum hb
    ((weight_summable.div_const 2).sub hcs)
  change harmonicScore 2 z ≤ _ at hs
  rw [Summable.tsum_sub (weight_summable.div_const 2) hcs,tsum_div_const,hcsum] at hs
  change harmonicScore 2 z ≤ mass/2-((13/16:ℝ)*W+w 0/2+w 2/2) at hs
  have hw : (0.52:ℝ) ≤ w 2 := by
    have hq : (0.52:ℚ) ≤ Certificate.weightLower 2 := by decide +kernel
    have hR : ((0.52:ℚ):ℝ) ≤ (Certificate.weightLower 2:ℝ) := Rat.cast_le.mpr hq
    norm_num at hR ⊢
    exact hR.trans (Certificate.weight_lower_sound 2)
  linarith only [hs,mass_lt_1137,peak_interval.1,w0_bounds.1,hw]

theorem modeHarmonicScore_tangent {z₀ z : ℝ} (hz₀ : z₀ ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) :
    harmonicScore 0 z ≤ harmonicScore 0 z₀+(harmonicScore 1 z₀)^2/2.8 := by
  let g := fun x => harmonicScore 0 x+(0.7:ℝ)*(x-z₀)^2
  let g' := fun x => harmonicScore 1 x+1.4*(x-z₀)
  let h := fun x => g x-g z₀-g' z₀*(x-z₀)
  have hd (x : ℝ) : HasDerivAt g (g' x) x := by
    have hd := (harmonicScore_hasDeriv 0 x).add
      ((((hasDerivAt_id x).sub_const z₀).pow 2).const_mul (0.7:ℝ))
    convert hd using 1 <;> first | rfl | (norm_num; ring)
  have hd' (x : ℝ) : HasDerivAt g' (harmonicScore 2 x+1.4) x := by
    have hd := (harmonicScore_hasDeriv 1 x).add (((hasDerivAt_id x).sub_const z₀).const_mul (1.4:ℝ))
    convert hd using 1 <;> first | rfl | norm_num
  have hanti : AntitoneOn g' (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x => (hd' x).continuousAt).continuousOn
    · intro x _
      exact (hd' x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxx := interior_subset hx
      rw [(hd' x).deriv]
      linarith only [modeHarmonicScore_second hxx.1 hxx.2]
  have hder (x : ℝ) : HasDerivAt h (g' x-g' z₀) x := by
    have hd₀ := ((hd x).sub_const (g z₀)).sub
      (((hasDerivAt_id x).sub_const z₀).const_mul (g' z₀))
    convert hd₀ using 1 <;> first | rfl | norm_num
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hb : h z ≤ h z₀ := by
    rcases le_total z z₀ with hl|hu
    · have hmono : MonotoneOn h (Icc (0:ℝ) z₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        · intro x _
          exact (hder x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hder x).deriv,sub_nonneg]
          exact hanti ⟨hx'.1,hx'.2.trans hz₀.2⟩ hz₀ hx'.2
      exact hmono ⟨hz.1,hl⟩ ⟨hz₀.1,le_rfl⟩ hl
    · have hmono : AntitoneOn h (Icc z₀ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
        · intro x _
          exact (hder x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hder x).deriv,sub_nonpos]
          exact hanti hz₀ ⟨hz₀.1.trans hx'.1,hx'.2⟩ hx'.1
      exact hmono ⟨le_rfl,hz₀.2⟩ ⟨hu,hz.2⟩ hu
  dsimp [h,g,g'] at hb
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hb
  let d := harmonicScore 1 z₀
  have hquad : d*(z-z₀)-0.7*(z-z₀)^2 ≤ d^2/2.8 := by
    apply sub_nonneg.mp
    rw [show d^2/2.8-(d*(z-z₀)-0.7*(z-z₀)^2) = (d-1.4*(z-z₀))^2/2.8 by norm_num; ring]
    positivity
  change d*(z-z₀)-0.7*(z-z₀)^2 ≤ _ at hquad
  dsimp [d] at hquad
  linarith only [hb,hquad]

end KAM.Supplement
