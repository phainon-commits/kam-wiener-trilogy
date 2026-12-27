import KAM.Supplement.VarBase

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile MeasureTheory

def varPerturb (p : Phase) (m : ℤ) (hm : m ≠ 0) (t : ℝ) : Phase :=
  varAddPhase p (varCosPhase m hm t)

theorem varPerturb_pointwise (p : Phase) (b m : ℤ) (hm : m ≠ 0) (t x : ℝ) :
    ‖varCarrier b (varPerturb p m hm t) x -
      (varCarrier b p x + ((varCosPhase m hm t).val x : ℂ)*Complex.I*varCarrier b p x)‖
      ≤ t^2/2 := by
  let v := (varCosPhase m hm t).val x
  have h := exp_linear_half v
  have hv := varCosPhase_val_bound m hm t x
  have hsq : v^2 ≤ t^2 := sq_le_sq.mpr hv
  have he : varCarrier b (varPerturb p m hm t) x =
      varCarrier b p x * Complex.exp ((v:ℂ)*Complex.I) := by
    change wave b x * phaseExp (varAddPhase p (varCosPhase m hm t)) x = _
    rw [varPhaseExp_add]
    simp only [varCarrier,phaseExp,v,mul_assoc]
  rw [he, show varCarrier b p x * Complex.exp ((v:ℂ)*Complex.I) -
    (varCarrier b p x + (v:ℂ)*Complex.I*varCarrier b p x) =
    varCarrier b p x * (Complex.exp ((v:ℂ)*Complex.I)-1-(v:ℂ)*Complex.I) by ring]
  rw [norm_mul, varCarrier_norm, one_mul]
  exact h.trans (div_le_div_of_nonneg_right hsq (by norm_num))

def varPerturbCoeff (b : ℤ) (p : Phase) (m : ℤ) (t : ℝ) (j : ℤ) : ℂ :=
  ((t/2 : ℝ) : ℂ) * Complex.I *
    (unitCoeff (varCarrier b p) (j-m) + unitCoeff (varCarrier b p) (j+m))

theorem varPerturbCoeff_neg (b : ℤ) (p : Phase) (m : ℤ) (t : ℝ) (j : ℤ) :
    varPerturbCoeff b p m (-t) j = -varPerturbCoeff b p m t j := by
  unfold varPerturbCoeff
  rw [neg_div, Complex.ofReal_neg]
  ring

theorem varPerturbCoeff_eq (b : ℤ) (p : Phase) (m : ℤ) (hm : m ≠ 0) (t : ℝ) (j : ℤ) :
    unitCoeff (fun x =>
      ((varCosPhase m hm t).val x : ℂ)*Complex.I*varCarrier b p x) j =
      varPerturbCoeff b p m t j := by
  have he (x : ℝ) : ((varCosPhase m hm t).val x : ℂ) =
      ((t/2 : ℝ) : ℂ) * (wave m x + wave (-m) x) := by
    calc
      ((varCosPhase m hm t).val x : ℂ) = eval (varCosPhase m hm t).seq x :=
        (varCosPhase m hm t).real.eval_real x
      _ = _ := varCosPhase_eval m hm t x
  have hfun : (fun x =>
      ((varCosPhase m hm t).val x : ℂ)*Complex.I*varCarrier b p x) =
      (fun x => (((t/2 : ℝ) : ℂ)*Complex.I) *
        (varCarrier b p x * wave m x + varCarrier b p x * wave (-m) x)) := by
    funext x
    rw [he]
    ring
  rw [hfun, varCoeff_scale,
    varCoeff_add (f := fun x => varCarrier b p x * wave m x)
      (g := fun x => varCarrier b p x * wave (-m) x)
      ((varCarrier_continuous b p).mul (wave_continuous m))
      ((varCarrier_continuous b p).mul (wave_continuous (-m))),
    varCoeff_wave, varCoeff_wave]
  simp [varPerturbCoeff, sub_neg_eq_add]

theorem varPerturb_coeff_error (p : Phase) (b m : ℤ) (hm : m ≠ 0) (t : ℝ) (j : ℤ) :
    ‖unitCoeff (varCarrier b (varPerturb p m hm t)) j -
      (unitCoeff (varCarrier b p) j + varPerturbCoeff b p m t j)‖ ≤ t^2/2 := by
  let f := varCarrier b p
  let F := fun x => f x +
    ((varCosPhase m hm t).val x : ℂ)*Complex.I*f x
  have hδ : Continuous (fun x =>
    ((varCosPhase m hm t).val x : ℂ)*Complex.I*f x) :=
    ((Complex.continuous_ofReal.comp (varCosPhase m hm t).continuous).mul
      continuous_const).mul (varCarrier_continuous b p)
  have hF : Continuous F := (varCarrier_continuous b p).add hδ
  have H := coeff_perturb (varCarrier_continuous b (varPerturb p m hm t)) hF
    (t^2/2) (varPerturb_pointwise p b m hm t) j
  have he : unitCoeff F j =
      unitCoeff f j + varPerturbCoeff b p m t j := by
    unfold F
    rw [varCoeff_add (varCarrier_continuous b p) hδ]
    exact congrArg (fun z => unitCoeff f j + z) (varPerturbCoeff_eq b p m hm t j)
  rwa [he] at H

theorem varAverage_moduli {a b z d : ℂ} {E : ℝ}
    (ha : ‖a-(z+d)‖ ≤ E) (hb : ‖b-(z-d)‖ ≤ E) :
    ‖z‖ ≤ (‖a‖+‖b‖)/2+E ∧ ‖d‖ ≤ (‖a‖+‖b‖)/2+E := by
  have hzPlus : ‖z+d‖ ≤ ‖a‖ + E := by
    calc
      ‖z+d‖ = ‖a- (a-(z+d))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a-(z+d)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hzMinus : ‖z-d‖ ≤ ‖b‖ + E := by
    calc
      ‖z-d‖ = ‖b- (b-(z-d))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖b‖ + ‖b-(z-d)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h₁ := norm_add_le (z+d) (z-d)
  have h₂ := norm_sub_le (z+d) (z-d)
  rw [show (z+d)+(z-d)=(2:ℂ)*z by ring, norm_mul] at h₁
  rw [show (z+d)-(z-d)=(2:ℂ)*d by ring, norm_mul] at h₂
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [ht] at h₁ h₂
  constructor <;> linarith

theorem varPerturb_average (p : Phase) (b m : ℤ) (hm : m ≠ 0) (t : ℝ) (i : ℤ) :
    B b p + w i *
        (‖varPerturbCoeff b p m t i‖ - ‖unitCoeff (varCarrier b p) i‖) ≤
    (B b (varPerturb p m hm t) + B b (varPerturb p m hm (-t)))/2 + KAM.III.Profile.mass*(t^2/2) := by
  let f := varCarrier b p
  let fPlus := varCarrier b (varPerturb p m hm t)
  let fMinus := varCarrier b (varPerturb p m hm (-t))
  let E := t^2/2
  let A := fun j => w j * ‖unitCoeff f j‖
  let BPlus := fun j => w j * ‖unitCoeff fPlus j‖
  let BMinus := fun j => w j * ‖unitCoeff fMinus j‖
  let d := fun j => varPerturbCoeff b p m t j
  let G := w i * (‖d i‖-‖unitCoeff f i‖)
  let point := fun j => if j=i then G else 0
  have hpoint : Summable point := by
    apply summable_of_ne_finset_zero (s := {i})
    intro j hj
    simpa only [Finset.mem_singleton] using (if_neg (show j ≠ i by simpa using hj) :
      (if j=i then G else 0)=0)
  have hpointSum : (∑' j, point j) = G := by
    rw [tsum_eq_single i (fun j hj => if_neg hj)]
    exact if_pos rfl
  have hA := varScore_summable (fun x => (varCarrier_norm b p x).le)
  have hPlus := varScore_summable (fun x => (varCarrier_norm b (varPerturb p m hm t) x).le)
  have hMinus := varScore_summable (fun x => (varCarrier_norm b (varPerturb p m hm (-t)) x).le)
  have hE := weight_summable.mul_right E
  have h j : A j + point j ≤ (2:ℝ)⁻¹*(BPlus j+BMinus j)+w j*E := by
    have hp := varPerturb_coeff_error p b m hm t j
    have hn := varPerturb_coeff_error p b m hm (-t) j
    rw [varPerturbCoeff_neg, ← sub_eq_add_neg] at hn
    rw [neg_sq] at hn
    obtain ⟨hz,hd⟩ := varAverage_moduli hp hn
    by_cases hj : j=i
    · subst j
      have h := mul_le_mul_of_nonneg_left hd (weight_nonneg i)
      simp only [A,point,if_pos rfl,G,BPlus,BMinus,E,f,fPlus,fMinus,d]
      linarith
    · have h := mul_le_mul_of_nonneg_left hz (weight_nonneg j)
      simp only [A,point,if_neg hj,BPlus,BMinus,E,f,fPlus,fMinus,add_zero]
      linarith
  have hsum := (hA.add hpoint).tsum_le_tsum h (((hPlus.add hMinus).mul_left (2:ℝ)⁻¹).add hE)
  rw [Summable.tsum_add hA hpoint,
    Summable.tsum_add ((hPlus.add hMinus).mul_left (2:ℝ)⁻¹) hE,
    tsum_mul_left, Summable.tsum_add hPlus hMinus, tsum_mul_right,
    hpointSum] at hsum
  change weightedScore f + G ≤
    (2:ℝ)⁻¹*(weightedScore fPlus+weightedScore fMinus)+KAM.III.Profile.mass*E at hsum
  simp only [f,fPlus,fMinus,varCarrier_score,G,d,E] at hsum
  linarith

end KAM.Supplement
