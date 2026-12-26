import KAM.III.PositiveQuadratic
import KAM.III.PositiveWindow

/-! The cubic freezing step and finite-row bound used near the transition. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

theorem waveR_lipschitz (x y : ℝ) : ‖waveR y-waveR x‖ ≤ unitSlope*|y-x| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=waveR) (f':=fun z => mode 1 * waveR z) (C:=unitSlope)
    (fun z _ => (show HasDerivAt waveR (mode 1*waveR z) z by
      simpa only [id_eq,Complex.ofReal_one,mul_one] using waveR_deriv (hasDerivAt_id z)).hasDerivWithinAt)
    (fun z _ => by simp [unitSlope,waveR_norm])
    (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using h

theorem scale_cubic {H d dd ddd : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : ∀ x, HasDerivAt dd (ddd x) x) {ell K : ℝ} (he : 0 ≤ ell) (hK : 0 ≤ K)
    (hbound : ∀ x, |ddd x| ≤ K) (L : ℕ) (x z : ℝ) (hz : |z| ≤ 1) :
    |remainder L H d ell x z-((L:ℝ)*ell^2*dd x/2)*z^2| ≤ (L:ℝ)*ell^3*K := by
  let A := (L:ℝ)*ell^2
  let F : ℝ → ℝ := fun z => remainder L H d ell x z-(A*dd x/2)*z^2
  let D : ℝ → ℝ := fun z => remainderD L d ell x z-(A*dd x)*z
  let DD : ℝ → ℝ := fun z => A*(dd (x+ell*z)-dd x)
  have hF (u : ℝ) : HasDerivAt F (D u) u := by
    convert (remainder_deriv (L:=L) hH ell x u).sub
      (((hasDerivAt_id u).pow 2).const_mul (A*dd x/2)) using 1 <;>
      first | rfl | (simp only [D,id_eq]; ring)
  have hD (u : ℝ) : HasDerivAt D (DD u) u := by
    have h := ((((hd (x+ell*u)).comp u (affine_deriv ell x u)).sub_const (d x)).const_mul
      ((L:ℝ)*ell)).sub ((hasDerivAt_id u).const_mul (A*dd x))
    convert h using 1 <;> first | rfl | (dsimp [D,DD,remainderD,A]; ring)
  have hDD (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : ‖DD u‖ ≤ (L:ℝ)*ell^3*K := by
    have hh := derivative_variation dd ddd hdd K hbound x (ell*u)
    rw [abs_mul,abs_of_nonneg he] at hh
    have hA : 0 ≤ A := by dsimp [A]; positivity
    dsimp only [DD]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hA]
    calc
      _ ≤ A*(K*(ell*|u|)) := mul_le_mul_of_nonneg_left hh hA
      _ ≤ A*(K*ell) := by
        have hu' := abs_le.mpr hu
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he hu') hK) hA
      _ = _ := by dsimp [A]; ring
  have hzeroD : D 0 = 0 := by simp [D,remainderD]
  have hzeroF : F 0 = 0 := by simp [F,remainder]
  have E : 0 ≤ (L:ℝ)*ell^3*K := by positivity
  have hx : (0:ℝ) ∈ Icc (-1) 1 := by norm_num
  have boundD (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : ‖D u‖ ≤ (L:ℝ)*ell^3*K := by
    have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hD t).hasDerivWithinAt) hDD hx hu
    rw [hzeroD,sub_zero,sub_zero,Real.norm_eq_abs u] at h
    exact h.trans (mul_le_of_le_one_right E (abs_le.mpr hu))
  have hh := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hF t).hasDerivWithinAt) boundD hx (abs_le.mp hz)
  rw [hzeroF,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_of_le_one_right E hz)

theorem quadratic_row_bound (β γ : ℝ) {T : ℝ} (hT : 1 ≤ T) (S : Finset ℤ) :
    ∑ j ∈ S, ‖quadIntegral (-freq T β j) γ‖ ≤
      1+(S.card:ℝ)*(50/Real.sqrt (Real.sqrt T)) := by
  let a := Real.sqrt (Real.sqrt T)
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hrt : 0 < Real.sqrt T := Real.sqrt_pos.2 ht
  have ha : 0 < a := Real.sqrt_pos.2 hrt
  have haT : a ≤ T := by
    have ht₁ : 1 ≤ Real.sqrt T := Real.le_sqrt (by norm_num) ht.le |>.2 (by simpa using hT)
    have ht₂ : (Real.sqrt T)^2 = T := Real.sq_sqrt ht.le
    have ha₂ : a^2 = Real.sqrt T := Real.sq_sqrt hrt.le
    have ha₁ : 1 ≤ a := Real.le_sqrt (by norm_num) hrt.le |>.2 (by simpa using ht₁)
    nlinarith only [ht₂,ha₂,mul_nonneg (sub_nonneg.mpr ht₁) hrt.le,
      mul_nonneg (sub_nonneg.mpr ha₁) ha.le]
  have hfar (j : ℤ) (hj : j ≠ round β) :
      ‖quadIntegral (-freq T β j) γ‖ ≤ 50/a := by
    rcases le_total (Real.sqrt T) |γ| with hg|hg
    · have hg' : 0 < |γ| := hrt.trans_le hg
      have hd : a ≤ Real.sqrt |γ| := Real.sqrt_le_sqrt hg
      exact (quadratic_stationary (-freq T β j) (abs_pos.mp hg')).trans
        ((div_le_div_of_nonneg_left (by norm_num) ha hd).trans
          (div_le_div_of_nonneg_right (by norm_num) ha.le))
    · by_cases hT' : T ≤ 64
      · have hb : a ≤ 50 := by
          refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hT')).trans ?_
          exact (Real.sqrt_lt (Real.sqrt_nonneg _) (by norm_num)).2
            ((Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)) |>.le
        exact (quad_integral_norm _ _).trans ((le_div_iff₀ ha).2 (by simpa using hb))
      · have hs : 8 ≤ Real.sqrt T := (Real.le_sqrt (by norm_num) ht.le).2 (by linarith)
        have hh : 2*|γ| ≤ T/4 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hrt.le,Real.sq_sqrt ht.le,hg]
        have hd : 1/2 ≤ |(j:ℝ)-β| := by
          have hne : offset β j ≠ 0 := by change j + -(round β) ≠ 0; omega
          have hi : (1:ℤ) ≤ |offset β j| := by have := abs_pos.mpr hne; omega
          have hi' : (1:ℝ) ≤ |(offset β j:ℝ)| := by exact_mod_cast hi
          linarith [offset_le β j]
        have hr : ‖quadIntegral (-freq T β j) γ‖ ≤ 12/(T/4) := by
          refine quadratic_nonstationary (by positivity) (by norm_num) le_rfl le_rfl ?_
          intro z hz
          have hz' : |z| ≤ 1 := abs_le.mpr hz
          have hlin : T/2 ≤ |freq T β j| := by
            rw [freq,abs_mul,abs_of_pos ht]
            simpa only [mul_one_div,mul_one] using mul_le_mul_of_nonneg_left hd ht.le
          have hquad : |2*γ*z| ≤ T/4 := by
            rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
            exact (mul_le_of_le_one_right (by positivity) hz').trans hh
          have htri := abs_add_le (quadraticSlope (-freq T β j) γ z) (-(2*γ*z))
          rw [quadraticSlope,add_neg_cancel_right,abs_neg,abs_neg] at htri
          dsimp [quadraticSlope]
          linarith
        refine hr.trans ?_
        rw [show 12/(T/4) = 48/T by ring]
        exact (div_le_div_of_nonneg_left (by norm_num) ha haT).trans
          (div_le_div_of_nonneg_right (by norm_num) ha.le)
  let f := fun j : ℤ => ‖quadIntegral (-freq T β j) γ‖
  have hsum : (∑ j ∈ S.erase (round β), f j) ≤ (S.card:ℝ)*(50/a) := by
    refine (Finset.sum_le_sum (g:=fun _ => 50/a)
      (fun j hj => hfar j (Finset.mem_erase.mp hj).1)).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by positivity)
  change ∑ j ∈ S, f j ≤ 1+(S.card:ℝ)*(50/a)
  by_cases he : round β ∈ S
  · rw [← Finset.sum_erase_add (s:=S) (f:=f) he]
    linarith [quad_integral_norm (-freq T β (round β)) γ]
  · rw [Finset.erase_eq_of_notMem he] at hsum
    linarith

theorem centered_cubic {H d dd ddd : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : ∀ x, HasDerivAt dd (ddd x) x) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x, |ddd x| ≤ K) (L P : ℕ) (hP : 0 < P)
    (b j : ℤ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    ‖centered H (fun _ => 1) L (row P b j) (T/(P:ℝ)) x‖ ≤
      ‖quadIntegral (-freq T (beta L P b d x) j) ((L:ℝ)*(T/(P:ℝ))^2*dd x/2)‖ +
        2*unitSlope*(L:ℝ)*(T/(P:ℝ))^3*K := by
  let ell := T/(P:ℝ)
  let J := row P b j
  let ξ := freq T (beta L P b d x) j
  let v := waveR ((L:ℝ)*H x)*wave (-J) x
  let γ := (L:ℝ)*ell^2*dd x/2
  let F : ℝ → ℂ := fun z => bumpC z*waveR (remainder L H d ell x z-ξ*z)
  let G : ℝ → ℂ := fun z => bumpC z*waveR (quadraticPhase (-ξ) γ z)
  have hell : 0 ≤ ell := div_nonneg hT (Nat.cast_nonneg _)
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt
  have hx : Continuous (fun z : ℝ => x+ell*z) := continuous_const.add (continuous_const.mul continuous_id)
  have hRem : Continuous (remainder L H d ell x) :=
    continuous_const.mul (((hc.comp hx).sub continuous_const).sub
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hF : Continuous F := (Complex.continuous_ofReal.comp bump_continuous).mul
    ((wave_continuous 1).comp (hRem.sub (continuous_const.mul continuous_id)))
  have hG : Continuous G := (Complex.continuous_ofReal.comp bump_continuous).mul
    ((wave_continuous 1).comp (by unfold quadraticPhase; fun_prop))
  have hφ (z : ℝ) :
      (L:ℝ)*H (x+ell*z)+(-(J:ℝ))*(x+ell*z) =
        ((L:ℝ)*H x+(-(J:ℝ))*x) + (remainder L H d ell x z-ξ*z) := by
    dsimp [J,ell,ξ,row,freq,beta,remainder]
    push_cast
    field_simp [ne_of_gt (Nat.cast_pos.mpr hP : (0:ℝ)<P)]
    ring
  have hcenter : centered H (fun _ => 1) L J ell x = v*(∫ z in (-1:ℝ)..1, F z) := by
    rw [centered,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    change bumpC z*integrand H (fun _ => 1) L J (x+ell*z) = v*F z
    rw [integrand,Complex.ofReal_one,one_mul,← waveR_cast_mul,← waveR_add,Int.cast_neg,hφ]
    unfold v F
    rw [waveR_add,waveR_add,← Int.cast_neg,waveR_cast_mul]
    ring
  have hpoint (z : ℝ) (hz : |z| ≤ 1) :
      ‖F z-G z‖ ≤ unitSlope*(L:ℝ)*ell^3*K := by
    have hphase : |(remainder L H d ell x z-ξ*z)-quadraticPhase (-ξ) γ z| ≤
        (L:ℝ)*ell^3*K := by
      rw [show (remainder L H d ell x z-ξ*z)-quadraticPhase (-ξ) γ z =
        remainder L H d ell x z-γ*z^2 by unfold quadraticPhase; ring]
      exact scale_cubic hH hd hdd hell hK hbound L x z hz
    unfold F G
    rw [← mul_sub, norm_mul, bumpC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bump_nonneg z)]
    exact (mul_le_mul (bump_bounds z hz).1
      ((waveR_lipschitz _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [abs_sub_comm] using hphase) (norm_nonneg _)))
      (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hD := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1)
    (f:=fun z => F z-G z) (C:=unitSlope*(L:ℝ)*ell^3*K)
    (fun z hz => by
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
      exact hpoint z (abs_le.mpr ⟨hz.1.le,hz.2⟩))
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)] at hD
  change ‖centered H (fun _ => 1) L J ell x‖ ≤ ‖∫ z in (-1:ℝ)..1, G z‖+_
  rw [hcenter,norm_mul]
  simp only [v,norm_mul,waveR_norm,wave_real,mul_one,one_mul]
  have hsum := norm_sub_norm_le (∫ z in (-1:ℝ)..1, F z) (∫ z in (-1:ℝ)..1, G z)
  norm_num at hD
  linarith

theorem transition_finite_rows {H d dd ddd : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : ∀ x, HasDerivAt dd (ddd x) x) (hHp : ∀ x, H (x+1) = H x+1)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, |ddd x| ≤ K)
    (L P : ℕ) (hP : 0 < P) (b : ℤ) {T : ℝ} (hT : 1 ≤ T) (S : Finset ℤ) :
    ∑ j ∈ S, ‖coefficient H (fun _ => 1) L (row P b j)‖ ≤
      1+(S.card:ℝ)*(50/Real.sqrt (Real.sqrt T)+2*unitSlope*(L:ℝ)*(T/(P:ℝ))^3*K) := by
  let ell := T/(P:ℝ)
  let E := 2*unitSlope*(L:ℝ)*ell^3*K
  let C := 1+(S.card:ℝ)*(50/Real.sqrt (Real.sqrt T)+E)
  let G := fun j x => centered H (fun _ => 1) L (row P b j) ell x
  have hC : Continuous H := continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt
  have hGc (j : ℤ) : Continuous (G j) := centered_continuous hC continuous_const _ _ _
  have hp (x : ℝ) : ∑ j ∈ S, ‖G j x‖ ≤ C := by
    let γ := (L:ℝ)*ell^2*dd x/2
    have hf := quadratic_row_bound (beta L P b d x) γ hT S
    refine (Finset.sum_le_sum (fun j _ =>
      centered_cubic hH hd hdd hK hbound L P hP b j (zero_le_one.trans hT) x)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    change ∑ j ∈ S, ‖quadIntegral (-freq T (beta L P b d x) j) γ‖ + (S.card:ℝ)*E ≤ _
    dsimp [C]
    linarith only [hf]
  calc
    _ ≤ ∑ j ∈ S, ∫ x in (0:ℝ)..1, ‖G j x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← centered_average hC continuous_const hHp (fun _ => rfl) L (row P b j) ell]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ x in (0:ℝ)..1, ∑ j ∈ S, ‖G j x‖ :=
      (intervalIntegral.integral_finsetSum
        (fun j _ => (hGc j).norm.intervalIntegrable _ _)).symm
    _ ≤ ∫ _ in (0:ℝ)..1, C :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_finsetSum _ (fun j _ => (hGc j).norm)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => hp x)
    _ = _ := by simp [C,E,ell]

end KAM.III.Positive
