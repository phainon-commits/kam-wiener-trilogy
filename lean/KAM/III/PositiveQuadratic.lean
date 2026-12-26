import KAM.III.PositiveFourier

/-! A quadratic-phase bound on a subinterval away from its stationary point. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def quadraticPhase (lam γ z : ℝ) : ℝ := lam*z+γ*z^2
def quadraticSlope (lam γ z : ℝ) : ℝ := lam+2*γ*z

theorem quadratic_deriv (lam γ z : ℝ) :
    HasDerivAt (quadraticPhase lam γ) (quadraticSlope lam γ z) z := by
  have h := ((hasDerivAt_id z).const_mul lam).add (((hasDerivAt_id z).pow 2).const_mul γ)
  convert h using 1 <;> first | rfl | (simp [quadraticSlope]; ring)

theorem slope_deriv (lam γ z : ℝ) :
    HasDerivAt (quadraticSlope lam γ) (2*γ) z := by
  convert ((hasDerivAt_id z).const_mul (2*γ)).const_add lam using 1 <;>
    first | rfl | simp only [mul_one]

theorem inv_slope_variation {lam γ l u η : ℝ} (hη : 0 < η) (hlu : l ≤ u)
    (h : ∀ z ∈ Icc l u, η ≤ |quadraticSlope lam γ z|) :
    (∫ z in l..u, |2*γ|/(quadraticSlope lam γ z)^2) ≤ 2/η := by
  let σ : ℝ := if 0 ≤ 2*γ then 1 else -1
  have hσ : |σ| = 1 := by unfold σ; split <;> norm_num
  have hσ' : σ*(2*γ) = |2*γ| := by
    unfold σ
    split
    · rw [one_mul,abs_of_nonneg ‹_›]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]
  have hn (z : ℝ) (hz : z ∈ Icc l u) : quadraticSlope lam γ z ≠ 0 :=
    abs_pos.mp (hη.trans_le (h z hz))
  let F := fun z => -σ / quadraticSlope lam γ z
  have hF (z : ℝ) (hz : z ∈ Icc l u) :
      HasDerivAt F (|2*γ|/(quadraticSlope lam γ z)^2) z := by
    have he : (0*quadraticSlope lam γ z-(-σ)*(2*γ))/(quadraticSlope lam γ z)^2 =
        |2*γ|/(quadraticSlope lam γ z)^2 := by rw [← hσ']; ring
    rw [← he]
    exact (hasDerivAt_const z (-σ)).div (slope_deriv lam γ z) (hn z hz)
  have hD : ContinuousOn (fun z => |2*γ|/(quadraticSlope lam γ z)^2) (Icc l u) :=
    continuousOn_const.div
      ((show Continuous (quadraticSlope lam γ) by unfold quadraticSlope; fun_prop).continuousOn.pow 2)
      (fun z hz => pow_ne_zero _ (hn z hz))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => hF z (by rwa [uIcc_of_le hlu] at hz))
    (hD.intervalIntegrable_of_Icc hlu)]
  have hb (z : ℝ) (hz : z ∈ Icc l u) : |F z| ≤ 1/η := by
    dsimp only [F]
    rw [abs_div,abs_neg,hσ]
    exact one_div_le_one_div_of_le hη (h z hz)
  calc
    _ ≤ |F u|+|F l| := (le_abs_self _).trans (by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (F u) 0 (F l))
    _ ≤ _ := (add_le_add (hb u ⟨hlu,le_rfl⟩) (hb l ⟨le_rfl,hlu⟩)).trans_eq (by ring)

theorem frac_le_frac {x X y Y : ℝ} (_hx : 0 ≤ x) (h₁ : x ≤ X) (hy : 0 < Y) (h₂ : Y ≤ y)
    (hX : 0 ≤ X := by positivity) : x/y ≤ X/Y :=
  (div_le_div_of_nonneg_right h₁ (hy.le.trans h₂)).trans (div_le_div_of_nonneg_left hX hy h₂)

theorem quadratic_nonstationary {lam γ l u η : ℝ}
    (hη : 0 < η) (hlu : l ≤ u) (hl : -1 ≤ l) (hu : u ≤ 1)
    (h : ∀ z ∈ Icc l u, η ≤ |quadraticSlope lam γ z|) :
    ‖∫ z in l..u, bumpC z*waveR (quadraticPhase lam γ z)‖ ≤ 12/η := by
  let E : ℝ → ℂ := fun z => waveR (quadraticPhase lam γ z)
  let P : ℝ → ℂ := fun z => mode 1*(quadraticSlope lam γ z:ℂ)
  let PP : ℂ := mode 1*((2*γ:ℝ):ℂ)
  let F : ℝ → ℂ := fun z => bumpC z / P z
  let D : ℝ → ℂ := fun z => ((bumpD z:ℂ)*P z-bumpC z*PP)/(P z)^2
  have hc : Continuous (quadraticSlope lam γ) := by unfold quadraticSlope; fun_prop
  have hc' : Continuous (quadraticPhase lam γ) := by unfold quadraticPhase; fun_prop
  have hPC : Continuous P := continuous_const.mul (Complex.continuous_ofReal.comp hc)
  have hEC : Continuous E := (wave_continuous 1).comp hc'
  have hB : Continuous bumpC := Complex.continuous_ofReal.comp bump_continuous
  have hP (z : ℝ) : ‖P z‖ = unitSlope*|quadraticSlope lam γ z| := by
    simp [P,unitSlope,Complex.norm_real,Real.norm_eq_abs]
  have hPP : ‖PP‖ = unitSlope*|2*γ| := by
    simp [PP,unitSlope,Complex.norm_real,Real.norm_eq_abs]
  have hpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < |quadraticSlope lam γ z| :=
    hη.trans_le (h z hz)
  have hunit : 0 < unitSlope := zero_lt_one.trans_le unitSlope_one
  have hPN (z : ℝ) (hz : z ∈ Icc l u) : P z ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hP]
    exact mul_pos hunit (hpos z hz)
  have hFC : ContinuousOn F (Icc l u) := hB.continuousOn.div hPC.continuousOn hPN
  have hDC : ContinuousOn D (Icc l u) :=
    (((Complex.continuous_ofReal.comp bumpD_continuous).mul hPC).sub
      (hB.mul continuous_const)).continuousOn.div (hPC.continuousOn.pow 2)
        (fun z hz => pow_ne_zero _ (hPN z hz))
  have hderF (z : ℝ) (hz : z ∈ Icc l u) : HasDerivAt F (D z) z :=
    (ofReal_deriv (bump_deriv z)).div ((ofReal_deriv (slope_deriv lam γ z)).const_mul (mode 1))
      (hPN z hz)
  have hderE (z : ℝ) : HasDerivAt E (P z*E z) z := waveR_deriv (quadratic_deriv lam γ z)
  have hId (z : ℝ) (hz : z ∈ Icc l u) : F z*(P z*E z) = bumpC z*E z := by
    unfold F
    field_simp [hPN z hz]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [uIcc_of_le hlu]) hEC.continuousOn
    (fun z hz => hderF z ⟨by simpa [min_eq_left hlu] using hz.1.le,
      by simpa [max_eq_right hlu] using hz.2.le⟩)
    (fun z _ => hderE z) (hDC.intervalIntegrable_of_Icc hlu)
    ((hPC.mul hEC).intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr (fun z hz => hId z (by rwa [uIcc_of_le hlu] at hz))] at hparts
  have hz' (z : ℝ) (hz : z ∈ Icc l u) : |z| ≤ 1 := abs_le.mpr ⟨hl.trans hz.1,hz.2.trans hu⟩
  have hFbound (z : ℝ) (hz : z ∈ Icc l u) : ‖F z*E z‖ ≤ 1/η := by
    dsimp only [E,F]
    rw [norm_mul,waveR_norm,mul_one,norm_div,hP,bumpC,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (bump_nonneg z)]
    exact frac_le_frac (bump_nonneg z) (bump_bounds z (hz' z hz)).1 hη
      ((h z hz).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right unitSlope_one (abs_nonneg _)))
  have hDbound (z : ℝ) (hz : z ∈ Icc l u) :
      ‖D z * E z‖ ≤ 4/η + |2*γ|/(quadraticSlope lam γ z)^2 := by
    have hZ := hz' z hz
    have hpos' := hpos z hz
    rw [norm_mul,waveR_norm,mul_one]
    unfold D
    rw [norm_div,norm_pow]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hP,hPP,bumpC,
      abs_of_nonneg (bump_nonneg z)]
    have hden : 0 < unitSlope*|quadraticSlope lam γ z| := mul_pos hunit hpos'
    rw [add_div]
    calc
      _ = |bumpD z|/(unitSlope*|quadraticSlope lam γ z|) +
        bump z*|2*γ|/(unitSlope*(quadraticSlope lam γ z)^2) := by
        rw [← sq_abs (quadraticSlope lam γ z)]
        field_simp [hunit.ne',hpos'.ne']
      _ ≤ _ := by
        refine add_le_add (frac_le_frac (abs_nonneg _) (bump_bounds z hZ).2.1 hη
          ((h z hz).trans (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right unitSlope_one (abs_nonneg _)))) ?_
        have hq : 0 < (quadraticSlope lam γ z)^2 := sq_pos_of_ne_zero (abs_pos.mp hpos')
        rw [show |2*γ|/(quadraticSlope lam γ z)^2 = 1*|2*γ|/(quadraticSlope lam γ z)^2 by ring]
        exact frac_le_frac (mul_nonneg (bump_nonneg z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (bump_bounds z hZ).1 (abs_nonneg _)) hq
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right unitSlope_one hq.le)
  have hi : ‖∫ z in l..u, D z*E z‖ ≤ 10/η := by
    have hR : ContinuousOn (fun z => |2*γ|/(quadraticSlope lam γ z)^2) (Icc l u) :=
      continuousOn_const.div (hc.continuousOn.pow 2)
        (fun z hz => pow_ne_zero _ (abs_pos.mp (hpos z hz)))
    calc
      _ ≤ ∫ z in l..u, ‖D z*E z‖ := intervalIntegral.norm_integral_le_integral_norm hlu
      _ ≤ ∫ z in l..u, 4/η + |2*γ|/(quadraticSlope lam γ z)^2 :=
        intervalIntegral.integral_mono_on hlu
          ((hDC.mul hEC.continuousOn).norm.intervalIntegrable_of_Icc hlu)
          ((continuousOn_const.add hR).intervalIntegrable_of_Icc hlu) hDbound
      _ ≤ _ := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (hR.intervalIntegrable_of_Icc hlu),intervalIntegral.integral_const,smul_eq_mul]
        have hw := mul_le_mul_of_nonneg_right (show u-l ≤ 2 by linarith) (show 0 ≤ 4/η by positivity)
        have hR' := inv_slope_variation hη hlu h
        exact (add_le_add hw hR').trans_eq (by ring)
  change ‖∫ z in l..u, bumpC z*E z‖ ≤ _
  rw [hparts]
  calc
    _ ≤ (‖F u*E u‖+‖F l*E l‖)+‖∫ z in l..u, D z*E z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      have hU := hFbound u ⟨hlu,le_rfl⟩
      have hL := hFbound l ⟨le_rfl,hlu⟩
      exact (add_le_add (add_le_add hU hL) hi).trans_eq (by ring)

def quadIntegral (lam γ : ℝ) : ℂ :=
  ∫ z in (-1:ℝ)..1, bumpC z*waveR (quadraticPhase lam γ z)

theorem quad_integral_norm (lam γ : ℝ) : ‖quadIntegral lam γ‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun z => bumpC z*waveR (quadraticPhase lam γ z)) (by norm_num : (-1:ℝ) ≤ 1)
  simpa [quadIntegral,bumpC,norm_mul,waveR_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (bump_nonneg _),bump_normalized] using h

def clamp (x : ℝ) : ℝ := min 1 (max (-1) x)

theorem clamp_bounds (x : ℝ) : -1 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem quadratic_stationary (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖quadIntegral lam γ‖ ≤ 25/Real.sqrt |γ| := by
  let a := Real.sqrt |γ|
  let r := -lam/(2*γ)
  let d := a/(2*|γ|)
  let l := clamp (r-d)
  let u := clamp (r+d)
  have hγ' : 0 < |γ| := abs_pos.mpr hγ
  have ha : 0 < a := Real.sqrt_pos.2 hγ'
  have hd : 0 < d := div_pos ha (mul_pos (by norm_num) hγ')
  have hlu : l ≤ u := min_le_min_left 1 (max_le_max_left (-1) (by linarith))
  have hs (z : ℝ) : |quadraticSlope lam γ z| = 2*|γ| * |z-r| := by
    have he : quadraticSlope lam γ z = 2*γ*(z-r) := by
      dsimp [quadraticSlope,r]
      field_simp [hγ]
      ring
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have ht : 2*|γ| * d = a := by dsimp [d]; field_simp [hγ'.ne']
  have hL : ‖∫ z in (-1:ℝ)..l, bumpC z*waveR (quadraticPhase lam γ z)‖ ≤ 12/a := by
    by_cases hl : l = -1
    · rw [hl,intervalIntegral.integral_same,norm_zero]
      positivity
    · refine quadratic_nonstationary ha (clamp_bounds _).1 le_rfl (clamp_bounds _).2 ?_
      intro z hz
      have hl' : l ≤ r-d := by
        have hr : -1 ≤ r-d := by
          by_contra h
          apply hl
          simp [l,clamp,max_eq_left (le_of_lt (lt_of_not_ge h))]
        exact (min_le_right _ _).trans_eq (max_eq_right hr)
      rw [hs,← ht]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hne : z-r ≤ 0 := by linarith [hz.2,hl']
      rw [abs_of_nonpos hne]
      linarith [hz.2,hl']
  have hU : ‖∫ z in u..(1:ℝ), bumpC z*waveR (quadraticPhase lam γ z)‖ ≤ 12/a := by
    by_cases hu : u = 1
    · rw [hu,intervalIntegral.integral_same,norm_zero]
      positivity
    · refine quadratic_nonstationary ha (clamp_bounds _).2 (clamp_bounds _).1 le_rfl ?_
      intro z hz
      have hu' : r+d ≤ u := by
        have hr : r+d ≤ 1 := by
          by_contra h
          apply hu
          have h' : 1 ≤ max (-1) (r+d) :=
            (le_of_lt (lt_of_not_ge h)).trans (le_max_right _ _)
          simp [u,clamp,min_eq_left h']
        exact le_min hr (le_max_right _ _)
      rw [hs,← ht]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hne : 0 ≤ z-r := by linarith [hz.1,hu']
      rw [abs_of_nonneg hne]
      linarith [hz.1,hu']
  have hwidth : u-l ≤ 2*d := by
    have hm : max (-1) (r+d) ≤ max (-1) (r-d) + 2*d := by
      apply max_le
      · linarith [le_max_left (-1:ℝ) (r-d)]
      · linarith [le_max_right (-1:ℝ) (r-d)]
    have hn : min 1 (max (-1) (r+d)) ≤ min 1 (max (-1) (r-d)) + 2*d := by
      rw [← min_add_add_right]
      exact le_min ((min_le_left _ _).trans (by linarith))
        ((min_le_right _ _).trans hm)
    change u ≤ l+2*d at hn
    linarith
  let F : ℝ → ℂ := fun z => bumpC z*waveR (quadraticPhase lam γ z)
  have hFc : Continuous F := (Complex.continuous_ofReal.comp bump_continuous).mul
    ((wave_continuous 1).comp (by unfold quadraticPhase; fun_prop))
  have hmid : ‖∫ z in l..u, F z‖ ≤ 1/a := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=l) (b:=u) (f:=F) (C:=1)
      (fun z hz => by
        rw [uIoc_of_le hlu] at hz
        simp only [F,bumpC,norm_mul,waveR_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (bump_nonneg z)]
        exact (bump_bounds z (abs_le.mpr ⟨(clamp_bounds _).1.trans hz.1.le,
          hz.2.trans (clamp_bounds _).2⟩)).1)
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hlu)] at h0
    refine h0.trans (hwidth.trans_eq ?_)
    have hAA : a^2 = |γ| := Real.sq_sqrt (abs_nonneg _)
    dsimp [d]
    rw [← hAA]
    field_simp [ha.ne']
  have hsplit : quadIntegral lam γ =
      (∫ z in (-1:ℝ)..l, F z) + (∫ z in l..u, F z) + ∫ z in u..(1:ℝ), F z := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
    rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hL hmid) hU).trans_eq (by show 12/a+1/a+12/a = 25/a; ring)

end KAM.III.Positive
