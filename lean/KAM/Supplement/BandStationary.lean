import KAM.Supplement.BandTransfer
import KAM.Supplement.SlopeOsc

/-! A simultaneous stationary-phase estimate on an arithmetic progression.
The rational cutoff has total mass close to one over all the rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.II KAM.III.Profile MeasureTheory

def bandDenominator (δ z : ℝ) : ℝ := δ^2+z^2

private theorem bandDenominator_pos {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    0 < bandDenominator δ z := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg z)

theorem band_stationary_row_function {F : ℝ → ℂ} {z z' m : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ x, HasDerivAt z (z' x) x) (hz' : Continuous z') (hzp : z 1=z 0)
    (hF : ∀ x, HasDerivAt F (Complex.I*(z x:ℂ)*F x) x)
    (hFp : F 1=F 0) (hu : ∀ x, ‖F x‖=1) (hm : Continuous m) (hM : ∀ x, |z' x| ≤ m x) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ ∫ x in (0:ℝ)..1, (δ^2+m x)/bandDenominator δ (z x) := by
  let d x := bandDenominator δ (z x)
  let a x := z x / d x
  let a' x := (δ^2-z x^2)*z' x/(d x)^2
  have hd (x : ℝ) : 0 < d x := bandDenominator_pos hδ _
  have hcZ : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hz x).continuousAt)
  have hcF : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hcD : Continuous d := continuous_const.add (hcZ.pow 2)
  have hcA : Continuous a := hcZ.div hcD (fun x => (hd x).ne')
  have hcA' : Continuous a' := ((continuous_const.sub (hcZ.pow 2)).mul hz').div
    (hcD.pow 2) (fun x => pow_ne_zero _ (hd x).ne')
  have ha (x : ℝ) : HasDerivAt a (a' x) x := by
    have hD : HasDerivAt d (2*z x*z' x) x := by
      simpa only [d,bandDenominator, Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_assoc] using
        (((hz x).pow 2).const_add (δ^2))
    have h := (hz x).div hD (hd x).ne'
    rw [show (z' x * d x - z x * (2*z x*z' x)) / d x ^ 2 = a' x by
      dsimp [a',d,bandDenominator]; ring] at h
    exact h
  let R x := Complex.I*(z x:ℂ)*F x*(a x:ℂ)+F x*(a' x:ℂ)
  have hcR : Continuous R := ((continuous_const.mul (Complex.continuous_ofReal.comp hcZ)).mul
    hcF).mul (Complex.continuous_ofReal.comp hcA) |>.add (hcF.mul (Complex.continuous_ofReal.comp hcA'))
  have hR : (∫ x in (0:ℝ)..1, R x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F x*(a x:ℂ))
      (fun x _ => (hF x).mul ((ha x).ofReal_comp)) (hcR.intervalIntegrable _ _)]
    simp only [hFp,a,d,hzp,sub_self]
  have hPt (x : ℝ) : ‖Complex.I*F x-R x‖ ≤ (δ^2+m x)/d x := by
    have hID : Complex.I*F x-R x = Complex.I*F x*((δ^2/d x:ℝ):ℂ)-F x*(a' x:ℂ) := by
      simp only [R,a,Complex.ofReal_div,Complex.ofReal_pow]
      have hd' : (d x:ℂ) ≠ 0 := by exact_mod_cast (hd x).ne'
      field_simp [hd']
      have he : (d x:ℂ) = (δ:ℂ)^2+(z x:ℂ)^2 := by simp [d,bandDenominator]
      rw [he]
      ring
    rw [hID]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_I,one_mul,hu x,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hd x).le),add_div]
    refine add_le_add le_rfl ?_
    unfold a'
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (d x))]
    apply (div_le_iff₀ (sq_pos_of_pos (hd x))).mpr
    have ha' : |δ^2-z x^2| ≤ d x := by
      dsimp [d,bandDenominator]
      exact abs_le.mpr ⟨by linarith only [sq_nonneg δ],by linarith only [sq_nonneg (z x)]⟩
    have hb := mul_le_mul ha' (hM x) (abs_nonneg _) (hd x).le
    exact hb.trans_eq (by field_simp [(hd x).ne'])
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => Complex.I*F x-R x)
    (g := fun x => (δ^2+m x)/d x) zero_le_one
    (Filter.Eventually.of_forall fun x _ => hPt x)
    (((continuous_const.add hm).div hcD (fun x => (hd x).ne')).intervalIntegrable (μ := volume) _ _)
  have hIF : IntervalIntegrable (fun x : ℝ => Complex.I*F x) volume 0 1 :=
    (continuous_const.mul hcF).intervalIntegrable _ _
  rwa [intervalIntegral.integral_sub hIF (hcR.intervalIntegrable _ _),hR,sub_zero,
    intervalIntegral.integral_const_mul,norm_mul,Complex.norm_I,one_mul] at hb

theorem band_stationary_row {F : ℝ → ℂ} {z z' : ℝ → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hz : ∀ x, HasDerivAt z (z' x) x) (hz' : Continuous z') (hzp : z 1=z 0)
    (hF : ∀ x, HasDerivAt F (Complex.I*(z x:ℂ)*F x) x)
    (hFp : F 1=F 0) (hu : ∀ x, ‖F x‖=1) (hM : ∀ x, |z' x| ≤ M) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ ∫ x in (0:ℝ)..1, (δ^2+M)/bandDenominator δ (z x) :=
  band_stationary_row_function (m := fun _ => M) hδ hz hz' hzp hF hFp hu continuous_const hM

theorem band_stationary_denominator {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (z : ℝ) (V : Finset ℤ) :
    (∑ i ∈ V, (bandDenominator δ (z-D*(i:ℝ)))⁻¹) ≤ (δ^2)⁻¹+(16*mass)/D^2 := by
  let m : ℤ := round (z/D)
  let V' := V.erase m
  let f (i : ℤ) := (bandDenominator δ (z-D*(i:ℝ)))⁻¹
  have hnear : |z/D-(m:ℝ)| ≤ 1/2 := abs_sub_round _
  have hOne : f m ≤ (δ^2)⁻¹ := inv_anti₀ (sq_pos_of_pos hδ)
    (by unfold bandDenominator; exact le_add_of_nonneg_right (sq_nonneg _))
  have hfar (i : ℤ) (hi : i ≠ m) : f i ≤ (16/D^2)*w (i-m) := by
    let t := (i:ℝ)-m
    have hn : 1 ≤ |t| := by
      change 1 ≤ |(i:ℝ)-(m:ℝ)|
      rw [← Int.cast_sub]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    have hTri := abs_sub_le (i:ℝ) (z/D) (m:ℝ)
    have hL : |t|/2 ≤ |z/D-(i:ℝ)| := by
      rw [abs_sub_comm (i:ℝ) (z/D)] at hTri
      change |t| ≤ _ at hTri
      linarith only [hTri,hnear,hn]
    have hAbs : D*(|t|/2) ≤ |z-D*(i:ℝ)| := by
      refine (mul_le_mul_of_nonneg_left hL hD.le).trans_eq ?_
      calc
        D*|z/D-(i:ℝ)| = |D*(z/D-(i:ℝ))| := by rw [abs_mul,abs_of_pos hD]
        _ = _ := by congr 1; field_simp [hD.ne']
    have hW : |t-golden| ≤ 2*|t| := by
      have h₁ := abs_sub t golden
      rw [abs_of_nonneg (by linarith [golden_bounds.1] : 0 ≤ golden)] at h₁
      linarith only [h₁,hn,golden_bounds.2]
    have hWS : D^2*(t-golden)^2 ≤ 16*bandDenominator δ (z-D*(i:ℝ)) := by
      have hT := pow_le_pow_left₀ (abs_nonneg _) hW 2
      have hA := pow_le_pow_left₀ (show 0 ≤ D*(|t|/2) by positivity) hAbs 2
      rw [sq_abs,mul_pow,sq_abs] at hT
      rw [mul_pow,div_pow,sq_abs,sq_abs] at hA
      have hh := mul_le_mul_of_nonneg_left hT (sq_nonneg D)
      unfold bandDenominator
      nlinarith only [hh,hA,sq_nonneg δ]
    have hzero : t-golden ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,abs_of_nonneg (by linarith [golden_bounds.1] : 0 ≤ golden)] at hn
      linarith only [hn,golden_bounds.2]
    unfold f w
    rw [Int.cast_sub]
    change (bandDenominator δ (z-D*(i:ℝ)))⁻¹ ≤ (16/D^2)*((t-golden)^2)⁻¹
    rw [show (16/D^2)*((t-golden)^2)⁻¹ = 16/(D^2*(t-golden)^2) by
      field_simp [hD.ne',hzero],inv_eq_one_div]
    apply (div_le_div_iff₀ (bandDenominator_pos hδ _) (mul_pos (sq_pos_of_pos hD) (sq_pos_of_ne_zero hzero))).mpr
    simpa only [one_mul] using hWS
  have hV (i : ℤ) (hi : i ∈ V') : f i ≤ (16/D^2)*w (i-m) := hfar i (Finset.mem_erase.mp hi).1
  have hTail : (∑ i ∈ V', f i) ≤ (16/D^2)*mass := by
    refine (Finset.sum_le_sum hV).trans ?_
    rw [← Finset.mul_sum,← show (∑ i ∈ V'.image (fun i => i-m), w i) =
      ∑ i ∈ V', w (i-m) from Finset.sum_image (fun i _ k _ h => by omega)]
    exact mul_le_mul_of_nonneg_left (weight_summable.sum_le_tsum _ (fun _ _ => weight_nonneg _)) (by positivity)
  have h' : (∑ i ∈ V, f i) ≤ f m + ∑ i ∈ V', f i := by
    by_cases hm : m ∈ V
    · rw [add_comm,Finset.sum_erase_add _ _ hm]
    · rw [show V' = V from Finset.erase_eq_of_notMem hm]
      exact le_add_of_nonneg_left (inv_nonneg.mpr (bandDenominator_pos hδ _).le)
  exact h'.trans ((add_le_add hOne hTail).trans_eq (by ring))

end KAM.Supplement
