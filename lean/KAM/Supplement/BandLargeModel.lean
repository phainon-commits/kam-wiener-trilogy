import KAM.Supplement.BandLargeCell
import KAM.Supplement.BandModulated
import KAM.II.LagSeries

/-! Apply the finite-degree oscillation limit to the true slow lift on
each fast cell, with a single error valid for every Fourier row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Packet KAM.III KAM.III.Profile Set MeasureTheory

theorem band_large_model (d : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ (p : Phase), degree d p → K≤p.cost →
      ∀ {P L : ℕ}, 0<P → 0<L → ∀ (u : Seq), RealSeq u →
        Mem 0 u → Mem 0 (D u) → Mem 0 (D (D u)) → Mem 0 (D (D (D u))) →
        size 0 (D u) ≤ 1/2 →
        ∀ i : ℤ,
          let v := u+conv (Newton.slope u) (phaseDisplacement P L p)
          ‖carrier (L:ℤ) v i‖ ≤ ε+
            2*Real.pi*(L:ℝ)*size 0 (D (D (D u)))/(P:ℝ)^3+
            p.cost*size 0 (D (D u))/(P:ℝ) := by
  obtain ⟨K,hK,hOsc⟩ := band_large_quadratic d hε
  refine ⟨K,hK,?_⟩
  intro p hp hpCost P L hP hL u hreal hu hdu hddu hdddu hUd i
  dsimp only
  let h (x : ℝ) := x+(eval u (x:ℂ)).re
  let A (x : ℝ) := 1+(eval (D u) (x:ℂ)).re
  let A₁ (x : ℝ) := (eval (D (D u)) (x:ℂ)).re
  let A₂ (x : ℝ) := (eval (D (D (D u))) (x:ℂ)).re
  let v := u+conv (Newton.slope u) (phaseDisplacement P L p)
  let φ (x : ℝ) := (L:ℝ)*h x-(i:ℝ)*x+A x*p.val ((P:ℝ)*x)/(2*Real.pi)
  let F (x : ℝ) := waveR (φ x)
  have hA (x : ℝ) : HasDerivAt h (A x) x := by
    change HasDerivAt (id+⇑Complex.reCLM ∘ fun t : ℝ => eval u (t:ℂ)) (A x) x
    exact (hasDerivAt_id x).add
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hu hdu x))
  have hA₁ (x : ℝ) : HasDerivAt A (A₁ x) x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hdu hddu x)).const_add 1
  have hA₂ (x : ℝ) : HasDerivAt A₁ (A₂ x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hddu hdddu x)
  have hb₁ (x : ℝ) : |A₁ x| ≤ size 0 (D (D u)) :=
    (Complex.abs_re_le_norm _).trans (hddu.eval_bound (by simp))
  have hb₂ (x : ℝ) : |A₂ x| ≤ size 0 (D (D (D u))) :=
    (Complex.abs_re_le_norm _).trans (hdddu.eval_bound (by simp))
  have hApos (x : ℝ) : 1/2≤A x := by
    have hh := (Complex.abs_re_le_norm _).trans (hdu.eval_bound (z := (x:ℂ)) (by simp))
    have hs := (abs_le.mp (hh.trans hUd)).1
    dsimp [A]
    linarith
  have hF : Continuous F := by
    have hh : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
    have ha : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA₁ x).continuousAt)
    exact (wave_continuous 1).comp (((continuous_const.mul hh).sub (continuous_const.mul continuous_id)).add
      ((ha.mul (p.continuous.comp (continuous_const.mul continuous_id))).div_const _))
  have hp₀ : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hpPi : 0<2*Real.pi := by positivity
  have hModel (x : ℝ) : F x = eval (carrier (L:ℤ) v) x*wave (-i) x := by
    rw [band_phase_modulated_carrier hP hL p hp hu hdu hreal,eval_slope hdu (by simp)]
    rw [eval_carrier hu _ (by simp),Newton.lift,← hreal.eval_real x]
    dsimp [F,φ,h,A,waveR,wave,mode]
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
    try ring
  have hv := (hu.add ((mem_slope hdu).product (band_phase_displacement_mem P d L p hp) le_rfl).1).1
  have hRow : (∫ x in (0:ℝ)..1, F x)=carrier (L:ℤ) v i := by
    simp_rw [hModel,wave_neg_conj_lag]
    exact (mem_carrier hv le_rfl (L:ℤ)).fourier le_rfl i
  rw [← hRow]
  apply band_integral_cell_bound hP hF
  intro n _hn
  let a : ℝ := (n:ℝ)/P
  let b : ℝ := a+1/(P:ℝ)
  let x (y : ℝ) := ((n:ℝ)+y)/P
  let ψ (y : ℝ) := ((L:ℝ)*h a-(i:ℝ)*a)+
    (((L:ℝ)*A a-i)/P)*y+((L:ℝ)*A₁ a/(2*(P:ℝ)^2))*y^2+(A a/(2*Real.pi))*p.val y
  have hCell (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : x y∈Icc a b := by
    dsimp [x,a,b]
    rw [add_div]
    exact ⟨le_add_of_nonneg_right (div_nonneg hy.1 hp₀.le),
      add_le_add le_rfl (div_le_div_of_nonneg_right hy.2 hp₀.le)⟩
  have hab : a≤b := (hCell 0 (by norm_num)).1.trans (hCell 0 (by norm_num)).2
  have hDiff (y : ℝ) : x y-a=y/P := by dsimp [x,a]; ring
  have hPeriodic (y : ℝ) : p.val ((P:ℝ)*x y)=p.val y := by
    rw [show (P:ℝ)*x y=y+n by dsimp [x]; field_simp [hp₀.ne']; try ring]
    have h (m : ℕ) : p.val (y+m)=p.val y := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ,← add_assoc,p.periodic,ih]
    exact h n
  have hPt (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖F (x y)-waveR (ψ y)‖ ≤
        2*Real.pi*(L:ℝ)*size 0 (D (D (D u)))/(P:ℝ)^3+
          p.cost*size 0 (D (D u))/(P:ℝ) := by
    have hTaylor := band_second_taylor hab (size_nonneg _ _) hA hA₁ hA₂ (fun x _ => hb₂ x)
      (x y) (hCell y hy)
    have hSlope := signed_secant (hCell y hy).1 (fun x _ => hA₁ x) (fun x _ => abs_le.mp (hb₁ x))
    have hSlope' : |A (x y)-A a|≤size 0 (D (D u))/(P:ℝ) := by
      rw [hDiff] at hSlope
      have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy.2 hp₀.le) (size_nonneg 0 (D (D u)))
      have hTop : size 0 (D (D u))*(y/(P:ℝ))≤size 0 (D (D u))/(P:ℝ) :=
        h.trans_eq (by ring)
      have hBot : -(size 0 (D (D u))/(P:ℝ))≤-size 0 (D (D u))*(y/(P:ℝ)) :=
        (neg_le_neg hTop).trans_eq (by ring)
      exact abs_le.mpr ⟨hBot.trans hSlope.1,hSlope.2.trans hTop⟩
    have hId : φ (x y)-ψ y =
        (L:ℝ)*(h (x y)-(h a+A a*(x y-a)+A₁ a*(x y-a)^2/2))+
        (A (x y)-A a)*p.val y/(2*Real.pi) := by
      dsimp [φ,ψ]
      rw [hPeriodic,hDiff,show x y=a+y/P from (sub_eq_iff_eq_add.mp (hDiff y)).trans (add_comm _ _)]
      ring
    refine (band_waveR_lipschitz _ _).trans ?_
    rw [hId]
    have hT : (b-a)^3=((P:ℝ)^3)⁻¹ := by dsimp [b]; rw [add_sub_cancel_left,one_div,inv_pow]
    rw [hT] at hTaylor
    have h₁ := mul_le_mul_of_nonneg_left hTaylor (Nat.cast_nonneg L)
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul hSlope' (p.val_bound y) (abs_nonneg _)
        (div_nonneg (size_nonneg _ _) hp₀.le)) hpPi.le
    have hs₁ : |(L:ℝ)*(h (x y)-(h a+A a*(x y-a)+A₁ a*(x y-a)^2/2))| ≤
          (L:ℝ)*(size 0 (D (D (D u)))*((P:ℝ)^3)⁻¹) := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg L)]
      exact h₁
    have hs₂ : |(A (x y)-A a)*p.val y/(2*Real.pi)| ≤
          (size 0 (D (D u))/(P:ℝ)*p.cost)/(2*Real.pi) := by
      rw [abs_div,abs_mul,abs_of_nonneg hpPi.le]
      exact h₂
    have hs := (abs_add_le _ _).trans (add_le_add hs₁ hs₂)
    exact (mul_le_mul_of_nonneg_left hs hpPi.le).trans_eq (by
      field_simp [Real.pi_ne_zero,hp₀.ne']
      try ring)
  have hψ : Continuous (fun y => waveR (ψ y)) := by
    apply (wave_continuous 1).comp
    dsimp [ψ]
    exact (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul p.continuous))
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=fun y => F (x y)-waveR (ψ y))
    (fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      exact hPt y ⟨hy.1.le,hy.2⟩)
  have hCF : Continuous (fun y : ℝ => F (x y)) := hF.comp (by dsimp [x]; fun_prop)
  rw [intervalIntegral.integral_sub (hCF.intervalIntegrable _ _)
    (hψ.intervalIntegrable _ _),sub_zero,abs_one,mul_one] at hNorm
  -- The frozen coefficient is divided by 2π in the cycle phase.
  have hO := hOsc p hp hpCost ((L:ℝ)*h a-(i:ℝ)*a) (((L:ℝ)*A a-i)/P)
    ((L:ℝ)*A₁ a/(2*(P:ℝ)^2)) (A a/(2*Real.pi))
  have ha : 1/(4*Real.pi)≤A a/(2*Real.pi) := (show 1/(4*Real.pi)=(1/2:ℝ)/(2*Real.pi) by ring).trans_le
    (div_le_div_of_nonneg_right (hApos a) hpPi.le)
  have hN := norm_sub_norm_le (∫ y in (0:ℝ)..1, F (x y)) (∫ y in (0:ℝ)..1, waveR (ψ y))
  exact (sub_le_iff_le_add.mp (hN.trans hNorm)).trans (by linarith only [hO ha])

end KAM.Supplement
