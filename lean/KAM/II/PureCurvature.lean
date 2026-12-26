import KAM.II.PureArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace KAM.II.Pure
open I I.Strip MeasureTheory Set

def firstPhase (v : Seq) (ν x : ℝ) : ℝ := ν*(eval (D v) x).re
def secondPhase (v : Seq) (ν x : ℝ) : ℝ := ν*(eval (D (D v)) x).re

theorem derivative_bills {v : Seq} (hv : Mem (1/8) v) :
    Mem 0 (D v) ∧ Mem 0 (D (D v)) ∧
      size 0 (D v) ≤ 16*size (1/8) v ∧ size 0 (D (D v)) ≤ 256*size (1/8) v := by
  obtain ⟨hD,hDb⟩ := derivative_cost hv (show 0 < (1/16:ℝ) by norm_num)
  have he : (1/8:ℝ)-1/16=1/16 := by norm_num
  rw [he] at hD hDb
  obtain ⟨hDD,hDDb⟩ := derivative_cost hD (show 0 < (1/16:ℝ) by norm_num)
  rw [sub_self] at hDD hDDb
  obtain ⟨hm,hmb⟩ := hD.restrict (by norm_num : (0:ℝ) ≤ 1/16)
  have h1 : size 0 (D v) ≤ 16*size (1/8) v :=
    hmb.trans (hDb.trans_eq (by ring))
  have h2 : size 0 (D (D v)) ≤ 256*size (1/8) v := by
    refine hDDb.trans ((mul_le_mul_of_nonneg_left hDb ?_).trans_eq (by ring))
    positivity
  exact ⟨hm,hDD,h1,h2⟩

theorem derivatives_at_axis {v : Seq} (hv : Mem (1/8) v) (ν : ℝ) :
    (∀ x, HasDerivAt (displacementPhase v ν) (firstPhase v ν x) x) ∧
      (∀ x, HasDerivAt (firstPhase v ν) (secondPhase v ν x) x) ∧
      Continuous (firstPhase v ν) ∧ Continuous (secondPhase v ν) ∧
      (∀ x, |firstPhase v ν x| ≤ 16*|ν| * size (1/8) v) ∧
      (∀ x, |secondPhase v ν x| ≤ 256*|ν| * size (1/8) v) := by
  obtain ⟨hD,hDD,hD',hDD'⟩ := derivative_bills hv
  have h0 := (hv.restrict (by norm_num : (0:ℝ) ≤ 1/8)).1
  refine ⟨?_,?_,continuous_const.mul (Complex.continuous_re.comp (hD.continuous_eval le_rfl)),
    continuous_const.mul (Complex.continuous_re.comp (hDD.continuous_eval le_rfl)),?_,?_⟩
  · intro x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis h0 hD x)).const_mul ν
  · intro x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis hD hDD x)).const_mul ν
  · intro x
    unfold firstPhase
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((hD.eval_bound (z := x) (by simp)).trans hD')) (abs_nonneg ν)).trans_eq (by ring)
  · intro x
    unfold secondPhase
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((hDD.eval_bound (z := x) (by simp)).trans hDD')) (abs_nonneg ν)).trans_eq (by ring)

theorem secondPhase_sub {v w : Seq} (hv : Mem (1/8) v) (hw : Mem (1/8) w) (ν x : ℝ) :
    secondPhase (v-w) ν x = secondPhase v ν x - secondPhase w ν x := by
  have hD (f g : Seq) : D (f-g) = D f-D g := by
    funext j
    simp only [Pi.sub_apply, D,Coeff.diagonal_apply,mul_sub]
  unfold secondPhase
  rw [hD,hD,(derivative_bills hv).2.1.eval_sub (derivative_bills hw).2.1 (by simp),
    Complex.sub_re,mul_sub]

theorem unitWave_cos (a x : ℝ) :
    displacementPhase (unitWave a 1) 1 x = a*Real.cos (2*Real.pi*x) := by
  unfold displacementPhase
  rw [eval_unitWave,harmonic_eval,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  simp only [Nat.cast_one, map_one]
  have h₁ : (wave 1 (x:ℂ)).re = Real.cos (2*Real.pi*x) := by
    have he : wave 1 (x:ℂ) = Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I) := by
      unfold wave mode
      congr 1
      push_cast
      ring
    rw [he,Complex.exp_ofReal_mul_I_re]
  have h₂ : (wave (-1) (x:ℂ)).re = Real.cos (2*Real.pi*x) := by
    rw [wave_flip _ (Complex.conj_ofReal x),Complex.conj_re,h₁]
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h₁,h₂]
  ring

theorem unitWave_curvature (a ν x : ℝ) :
    secondPhase (unitWave a 1) ν x = -ν*a*(2*Real.pi)^2*Real.cos (2*Real.pi*x) := by
  let w := unitWave a 1
  obtain ⟨hd,hdd,_,_,_,_⟩ := derivatives_at_axis (mem_unitWave a 1 (1/8)) 1
  have hd₀ (x : ℝ) : HasDerivAt (fun y => a*Real.cos (2*Real.pi*y))
      (-a*(2*Real.pi)*Real.sin (2*Real.pi*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (2*Real.pi)).cos).const_mul a using 1
    all_goals try rfl
    all_goals ring
  have h₁ : firstPhase w 1 = fun t => -a*(2*Real.pi)*Real.sin (2*Real.pi*t) := by
    funext t
    have ht := hd t
    change HasDerivAt (displacementPhase w 1) (firstPhase w 1 t) t at ht
    rw [show displacementPhase w 1 = (fun y => a*Real.cos (2*Real.pi*y)) from
      funext (unitWave_cos a)] at ht
    exact ht.unique (hd₀ t)
  have hdd₀ : HasDerivAt (fun y => -a*(2*Real.pi)*Real.sin (2*Real.pi*y))
      (-a*(2*Real.pi)^2*Real.cos (2*Real.pi*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (2*Real.pi)).sin).const_mul (-a*(2*Real.pi)) using 1
    all_goals try rfl
    all_goals ring
  have h' := hdd x
  change HasDerivAt (firstPhase w 1) (secondPhase w 1 x) x at h'
  rw [h₁] at h'
  have h₂ := h'.unique hdd₀
  unfold secondPhase at h₂ ⊢
  rw [one_mul] at h₂
  change ν*(eval (D (D w)) x).re = _
  rw [h₂]
  ring

theorem cosine_arc {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/6)) :
    (1/2:ℝ) ≤ Real.cos (2*Real.pi*x) := by
  have hp := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  apply Real.strictAntiOn_cos.antitoneOn
  · exact ⟨mul_nonneg (by positivity) hx.1, by nlinarith [hx.2, mul_nonneg hp.le (sub_nonneg.mpr hx.2)]⟩
  · exact ⟨by positivity,by linarith⟩
  · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx.2)]

theorem inverse_arc {v : Seq} (hv : Mem (1/8) v)
    (a ν : ℝ) (ha : 0 ≤ a) (hν : 0 ≤ ν) (he : size (1/8) (v-unitWave a 1) ≤ a/256)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/6)) :
    ν*a ≤ secondPhase v (-ν) x := by
  have hw := mem_unitWave a 1 (1/8)
  have herr := (derivatives_at_axis (hv.sub hw).1 (-ν)).2.2.2.2.2 x
  rw [secondPhase_sub hv hw,abs_neg,abs_of_nonneg hν] at herr
  have herr' : |secondPhase v (-ν) x-secondPhase (unitWave a 1) (-ν) x| ≤ ν*a := by
    refine herr.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  have hcos := cosine_arc hx
  have hA : 2*(ν*a) ≤ secondPhase (unitWave a 1) (-ν) x := by
    rw [unitWave_curvature]
    have hpi : 2 ≤ (2*Real.pi)^2/2 := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
        (show (4:ℝ) ≤ 2*Real.pi from by linarith [Real.two_le_pi]) 2
      norm_num at H
      linarith
    calc
      _ ≤ ((2*Real.pi)^2/2)*(ν*a) := mul_le_mul_of_nonneg_right hpi (mul_nonneg hν ha)
      _ = (ν*a)*(2*Real.pi)^2*(1/2) := by ring
      _ ≤ _ := by rw [neg_neg]; gcongr
  linarith [(abs_le.mp herr').1]

end KAM.II.Pure




