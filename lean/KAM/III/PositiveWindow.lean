import KAM.III.PositiveFreeze

/-! The positive low-curvature progression bound. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def integrand (H a : ℝ → ℝ) (L : ℕ) (j : ℤ) (x : ℝ) : ℂ :=
  (a x : ℂ)*waveR ((L:ℝ)*H x)*wave (-j) x

def coefficient (H a : ℝ → ℝ) (L : ℕ) (j : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, integrand H a L j x

def centered (H a : ℝ → ℝ) (L : ℕ) (j : ℤ) (ell x : ℝ) : ℂ :=
  ∫ z in (-1:ℝ)..1, bumpC z*integrand H a L j (x+ell*z)

def row (P : ℕ) (b j : ℤ) : ℤ := b+(P:ℤ)*j

def beta (L P : ℕ) (b : ℤ) (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((L:ℝ)*d x-(b:ℝ))/(P:ℝ)

theorem continuous_integrand {H a : ℝ → ℝ} (hH : Continuous H) (ha : Continuous a)
    (L : ℕ) (j : ℤ) : Continuous (integrand H a L j) :=
  ((Complex.continuous_ofReal.comp ha).mul
    ((wave_continuous 1).comp (continuous_const.mul hH))).mul (wave_continuous (-j))

theorem periodic_integrand {H a : ℝ → ℝ} (hH : ∀ x, H (x+1) = H x+1)
    (ha : Function.Periodic a 1) (L : ℕ) (j : ℤ) :
    Function.Periodic (integrand H a L j) 1 := by
  intro x
  have hphase : waveR ((L:ℝ)*H (x+1)) = waveR ((L:ℝ)*H x) := by
    rw [hH, mul_add, mul_one, waveR_add]
    have he : waveR (L:ℝ) = 1 := by
      rw [show (L:ℝ) = ((L:ℤ):ℝ)*1 by push_cast; ring, waveR_cast_mul, Complex.ofReal_one,wave_one]
    rw [he,mul_one]
  unfold integrand
  rw [ha x,hphase,Complex.ofReal_add,Complex.ofReal_one, KAM.II.wave_period_lag]

theorem centered_continuous {H a : ℝ → ℝ} (hH : Continuous H) (ha : Continuous a)
    (L : ℕ) (j : ℤ) (ell : ℝ) : Continuous (centered H a L j ell) := by
  unfold centered
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : ℝ × ℝ => bumpC z.2 * integrand H a L j (z.1+ell*z.2))
  exact ((Complex.continuous_ofReal.comp bump_continuous).comp continuous_snd).mul
    ((continuous_integrand hH ha L j).comp (continuous_fst.add (continuous_const.mul continuous_snd)))

theorem centered_average {H a : ℝ → ℝ} (hH : Continuous H) (ha : Continuous a)
    (hHp : ∀ x, H (x+1) = H x+1) (hap : Function.Periodic a 1)
    (L : ℕ) (j : ℤ) (ell : ℝ) :
    (∫ x in (0:ℝ)..1, centered H a L j ell x) = coefficient H a L j := by
  let G := integrand H a L j
  let F : ℝ → ℝ → ℂ := fun x z => bump z • G (x+ell*z)
  have hp := periodic_integrand hHp hap L j
  have hF : Continuous F.uncurry := by
    exact (bump_continuous.comp continuous_snd).smul
      ((continuous_integrand hH ha L j).comp (continuous_fst.add (continuous_const.mul continuous_snd)))
  have hi : IntegrableOn F.uncurry (uIoc 0 1 ×ˢ uIoc (-1) 1) := by
    apply (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    rw [uIoc_of_le zero_le_one,uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  change (∫ x in (0:ℝ)..1, ∫ z in (-1:ℝ)..1, (bump z:ℂ)*G (x+ell*z)) = _
  simp only [← Complex.real_smul]
  change (∫ x in (0:ℝ)..1, ∫ z in (-1:ℝ)..1, F x z) = _
  rw [intervalIntegral_intervalIntegral_swap hi]
  have he (z : ℝ) : (∫ x in (0:ℝ)..1, F x z) = bump z • coefficient H a L j := by
    unfold F
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right,
      zero_add,add_comm 1 (ell*z)]
    unfold coefficient
    rw [show (∫ x in ell*z..ell*z+1, G x) = ∫ x in (0:ℝ)..1, G x by
      simpa only [zero_add] using hp.intervalIntegral_add_eq (ell*z) 0]
  simp_rw [he]
  rw [intervalIntegral.integral_smul_const, bump_normalized, one_smul]

theorem centered_split {H d a : ℝ → ℝ} (hH : Continuous H)
    (ha : Continuous a) (L P : ℕ) (hP : 0 < P) (b j : ℤ) (T x : ℝ) :
    let ell := T/(P:ℝ)
    let ξ := freq T (beta L P b d x) j
    centered H a L (row P b j) ell x =
      (waveR ((L:ℝ)*H x)*wave (-(row P b j)) x) *
        ((a x:ℂ)*sample bumpC ξ + sample (windowError L H d a ell x) ξ) := by
  dsimp only
  let ell := T/(P:ℝ)
  let J := row P b j
  let ξ := freq T (beta L P b d x) j
  let v := waveR ((L:ℝ)*H x)*wave (-J) x
  change centered H a L J ell x =
    v*((a x:ℂ)*sample bumpC ξ + sample (windowError L H d a ell x) ξ)
  have hφ (z : ℝ) : (L:ℝ)*H (x+ell*z)+(-(J:ℝ))*(x+ell*z) =
      ((L:ℝ)*H x+(-(J:ℝ))*x) + remainder L H d ell x z + (-ξ*z) := by
    dsimp [J,ell,ξ,row,freq,beta,remainder]
    push_cast
    field_simp [ne_of_gt (Nat.cast_pos.mpr hP : (0:ℝ)<P)]
    ring
  have hraw (z : ℝ) : integrand H a L J (x+ell*z) =
      v*(frozen L H d a ell x z*waveR (-ξ*z)) := by
    unfold integrand frozen v
    rw [← waveR_cast_mul,← mul_assoc, mul_assoc (a _ : ℂ),← waveR_add,
      Int.cast_neg, hφ, waveR_add, waveR_add, waveR_add, ← Int.cast_neg, waveR_cast_mul]
    ring
  have hb : Continuous (fun z => bumpC z * waveR (-ξ*z)) := by
    exact (Complex.continuous_ofReal.comp bump_continuous).mul
      ((wave_continuous 1).comp (continuous_const.mul continuous_id))
  have hv : Continuous (fun z => windowError L H d a ell x z * waveR (-ξ*z)) := by
    have hx : Continuous (fun z : ℝ => x+ell*z) := continuous_const.add (continuous_const.mul continuous_id)
    have hR : Continuous (remainder L H d ell x) :=
      continuous_const.mul (((hH.comp hx).sub continuous_const).sub
        ((continuous_const.mul continuous_id).mul continuous_const))
    have hF : Continuous (frozen L H d a ell x) :=
      (Complex.continuous_ofReal.comp (ha.comp hx)).mul ((wave_continuous 1).comp hR)
    exact ((Complex.continuous_ofReal.comp bump_continuous).mul (hF.sub continuous_const)).mul
      ((wave_continuous 1).comp (continuous_const.mul continuous_id))
  unfold centered sample
  rw [← (intervalIntegral.integral_const_mul (a:=(-1:ℝ)) (b:=1)
    (f:=fun z => bumpC z*waveR (-ξ*z)) (a x:ℂ))]
  rw [← intervalIntegral.integral_add
    (f:=fun z => (a x:ℂ)*(bumpC z*waveR (-ξ*z)))
    (g:=fun z => windowError L H d a ell x z*waveR (-ξ*z))
    ((continuous_const.mul hb).intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [hraw,windowError]
  ring

theorem center_rows {H d dd a da : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (ha : ∀ x, HasDerivAt a (da x) x) (hda : Continuous da)
    {L P : ℕ} (hP : 0 < P) {T A K : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsize : ∀ x, |a x| ≤ 1) (hAsup : ∀ x, |da x| ≤ A)
    (hcurv : ∀ u, (∃ q ∈ tsupport a, |u-q| ≤ 2*(T/(P:ℝ))) → |dd u| ≤ K)
    (b : ℤ) (x : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖centered H a L (row P b j) (T/(P:ℝ)) x‖ ≤
      |a x| + 1536*T⁻¹^2 + 90*errorScale L (T/(P:ℝ)) A K := by
  let ell := T/(P:ℝ)
  let β := beta L P b d x
  have hell : 0 ≤ ell := by dsimp [ell]; exact div_nonneg (zero_le_one.trans hT) (Nat.cast_nonneg _)
  have hc (f df : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (df z) z) : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hfin := window_error_bound (L:=L) hH hd ha hda hell hA hK hsize hAsup hcurv x hT β S
  have ht : ∑ j ∈ S, |a x| * ‖sample bumpC (freq T β j)‖ ≤ |a x|+1536*T⁻¹^2 := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (bump_sample_sum hT β S) (abs_nonneg _)).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hsize x)) (show 0 ≤ T⁻¹^2 by positivity)]
  calc
    _ ≤ ∑ j ∈ S, (|a x| * ‖sample bumpC (freq T β j)‖ +
        ‖sample (windowError L H d a ell x) (freq T β j)‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [centered_split (hc _ _ hH) (hc _ _ ha) L P hP b j T x]
      simp only [norm_mul,waveR_norm,wave_real,mul_one,one_mul]
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs])
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add ht hfin

theorem low_window {H d dd a da : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (ha : ∀ x, HasDerivAt a (da x) x) (hda : Continuous da)
    (hHp : ∀ x, H (x+1) = H x+1) (hap : Function.Periodic a 1)
    {L P : ℕ} (hP : 0 < P) {T A K : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsize : ∀ x, |a x| ≤ 1) (hAsup : ∀ x, |da x| ≤ A)
    (hcurv : ∀ u, (∃ q ∈ tsupport a, |u-q| ≤ 2*(T/(P:ℝ))) → |dd u| ≤ K)
    (b : ℤ) :
    Summable (fun j => ‖coefficient H a L (row P b j)‖) ∧
      (∑' j, ‖coefficient H a L (row P b j)‖) ≤
        (∫ x in (0:ℝ)..1, |a x|)+1536*T⁻¹^2 + 90*errorScale L (T/(P:ℝ)) A K := by
  let ell := T/(P:ℝ)
  have hc (f df : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (df z) z) : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  let G := fun j x => centered H a L (row P b j) ell x
  let E := 1536*T⁻¹^2 + 90*errorScale L ell A K
  let F := fun x => |a x| + E
  have hC (j : ℤ) : Continuous (G j) :=
    centered_continuous (hc _ _ hH) (hc _ _ ha) _ _ _
  have hFc : Continuous F := (hc _ _ ha).abs.add continuous_const
  have hF : (∫ x in (0:ℝ)..1, F x) = (∫ x in (0:ℝ)..1, |a x|) + E := by
    unfold F
    rw [intervalIntegral.integral_add ((hc _ _ ha).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp
  have hf (S : Finset ℤ) : ∑ j ∈ S, ‖coefficient H a L (row P b j)‖ ≤
      (∫ x in (0:ℝ)..1, |a x|) + E := by
    calc
      _ ≤ ∑ j ∈ S, ∫ x in (0:ℝ)..1, ‖G j x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← centered_average (hc _ _ hH) (hc _ _ ha) hHp hap L (row P b j) ell]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ x in (0:ℝ)..1, ∑ j ∈ S, ‖G j x‖ :=
        (intervalIntegral.integral_finsetSum (fun j _ => (hC j).norm.intervalIntegrable _ _)).symm
      _ ≤ _ := by
        rw [← hF]
        apply intervalIntegral.integral_mono_on zero_le_one
          ((continuous_finsetSum _ (fun j _ => (hC j).norm)).intervalIntegrable _ _)
          (hFc.intervalIntegrable _ _)
        intro x _
        simpa only [G,F,E,← add_assoc] using
          center_rows hH hd ha hda hP hT hA hK hsize hAsup hcurv b x S
  have hs := summable_of_sum_le (fun j => norm_nonneg (coefficient H a L (row P b j))) hf
  exact ⟨hs,by simpa only [E,← add_assoc] using hs.tsum_le_of_sum_le hf⟩

end KAM.III.Positive
