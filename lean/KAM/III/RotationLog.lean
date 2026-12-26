import KAM.III.Params
import KAM.II.TransferStep

/-! Real logarithmic slope of the genuine finite-prefix lift. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

def physicalSlope (u : Strip.Seq) (x : ℝ) : ℝ := 1 + (eval (D u) x).re

def slopeDerivative (u : Strip.Seq) (x : ℝ) : ℝ := (eval (D (D u)) x).re

def logSlope (u : Strip.Seq) (x : ℝ) : ℝ := Real.log (physicalSlope u x)

def logCurvature (u : Strip.Seq) (x : ℝ) : ℝ := slopeDerivative u x / physicalSlope u x

theorem physicalSlope_eq {ω ρ : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 ≤ ρ) (x : ℝ) :
    deriv (Shell.realLift u) x = physicalSlope u x :=
  (Shell.axis_lift_deriv (shrink_solution h hρ) x).deriv

theorem physicalSlope_ge {ω ρ : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 ≤ ρ) (x : ℝ) :
    1/2 ≤ physicalSlope u x := by
  have hb := (Complex.abs_re_le_norm (eval (D u) x)).trans
    ((h.deriv.eval_bound (z := x) (by simpa using hρ)).trans h.small)
  unfold physicalSlope
  linarith [(abs_le.mp hb).1]

theorem logSlope_hasDeriv {ω ρ : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (logSlope u) (logCurvature u x) x := by
  have hd := (h.deriv.hasDeriv (z := (x:ℂ)) (by simpa using hρ)).comp_ofReal
  have hd' := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).const_add 1)
  have hp : physicalSlope u x ≠ 0 := by linarith [physicalSlope_ge h hρ.le x]
  exact (Real.hasDerivAt_log hp).comp x hd' |>.congr_deriv (by
    unfold logCurvature
    rw [div_eq_inv_mul]; rfl)

private theorem log_gap {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2*|a-b| := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici (1/2:ℝ)) :
      HasDerivWithinAt Real.log x⁻¹ (Set.Ici (1/2:ℝ)) x :=
    (Real.hasDerivAt_log (by have := hx; change 1/2 ≤ x at this; linarith)).hasDerivWithinAt
  have hn (x : ℝ) (hx : x ∈ Set.Ici (1/2:ℝ)) : ‖x⁻¹‖ ≤ 2 := by
    change 1/2 ≤ x at hx
    have hx' : 0 < x := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx'.le),inv_eq_one_div,div_le_iff₀ hx']
    linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (1/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hn (x := b) hb (y := a) ha

private theorem curvature_gap {a b c d : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |c/a-d/b| ≤ 2*|c-d|+4*|d| * |a-b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have he : c/a-d/b = (c-d)/a + d*(b-a)/(a*b) := by field_simp; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos ha0,abs_div,abs_mul,abs_sub_comm b a,abs_of_pos (mul_pos ha0 hb0)]
  have h₁ : |c-d|/a ≤ 2*|c-d| := by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_nonneg (abs_nonneg (c-d)) (sub_nonneg.mpr ha)]
  have h₂ : |d| * |a-b|/(a*b) ≤ 4*|d| * |a-b| := by
    have hprod := mul_le_mul ha hb (by norm_num) ha0.le
    apply (div_le_iff₀ (mul_pos ha0 hb0)).mpr
    have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*|d| * |a-b| by positivity)
    linarith
  exact add_le_add h₁ h₂


theorem logSlope_increment {ω : ℝ} {F G u v : Strip.Seq} {L : ℕ} (hL : 0 < L)
    (hu : Solution ω ((1/32:ℝ)/L) F u) (hv : Solution ω ((1/32:ℝ)/L) G v)
    {E : ℝ} (hgap : Mem ((1/64:ℝ)/L) (u-v))
    (he : size ((1/64:ℝ)/L) (u-v) ≤ E) (x : ℝ) :
    |logSlope u x-logSlope v x| ≤ 512*L*E ∧
    |logCurvature u x-logCurvature v x| ≤ (2*256^2+4*32*256)*(L:ℝ)^2*E := by
  let ρ := (1/32:ℝ)/L
  let σ := (1/256:ℝ)/L
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ' : 0 ≤ (1/64:ℝ)/L-σ := by
    dsimp [σ]
    rw [← sub_div]
    positivity
  have ha := physicalSlope_ge hu hρ.le x
  have hb := physicalSlope_ge hv hρ.le x
  have hdu := (hu.deriv.restrict (show (0:ℝ) ≤ ρ from hρ.le)).1
  have hdv := (hv.deriv.restrict (show (0:ℝ) ≤ ρ from hρ.le)).1
  have hdd (w : Strip.Seq) (hw : Mem ρ (D w)) : Mem 0 (D (D w)) :=
    (by simpa using (hw.derivative hρ).1)
  obtain ⟨hD,hD'⟩ := hgap.derivative hσ
  obtain ⟨hDD,hDD'⟩ := (Transfer.increment_moments hL hgap).1
  have heσ : σ⁻¹ = 256*(L:ℝ) := by dsimp [σ]; rw [inv_div]; ring
  have hgapD : |physicalSlope u x-physicalSlope v x| ≤ 256*L*E := by
    have hb' := (Complex.abs_re_le_norm (eval (D (u-v)) x)).trans
      ((hD.eval_bound (z := x) (by simpa using hσ')).trans hD')
    have hh : D (u-v) = D u-D v := map_sub (Coeff.diagonal mode) _ _
    rw [hh,hdu.eval_sub hdv (by simp),Complex.sub_re,heσ] at hb'
    have hc := hb'.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 256*(L:ℝ)))
    simpa [physicalSlope] using hc
  have hgapDD : |slopeDerivative u x-slopeDerivative v x| ≤ (256*(L:ℝ))^2*E := by
    have hb' := (Complex.abs_re_le_norm (eval (Transfer.second (u-v)) x)).trans
      ((hDD.eval_bound (z := x) (by simpa [Transfer.thin, σ] using hσ.le)).trans hDD')
    rw [map_sub] at hb'
    change |(eval (D (D u)-D (D v)) (x:ℂ)).re| ≤ _ at hb'
    rw [(hdd u hu.deriv).eval_sub (hdd v hv.deriv) (by simp),Complex.sub_re] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hvD : |slopeDerivative v x| ≤ 32*(L:ℝ) := by
    obtain ⟨hm,hm'⟩ := hv.deriv.derivative hρ
    rw [sub_self] at hm hm'
    have he' : ρ⁻¹ = 32*(L:ℝ) := by dsimp [ρ]; rw [inv_div]; ring
    rw [he'] at hm'
    exact (Complex.abs_re_le_norm _).trans
      ((hm.eval_bound (z := x) (by simp)).trans (hm'.trans
        (mul_le_of_le_one_right (by positivity) (hv.small.trans (by norm_num)))))
  refine ⟨(log_gap ha hb).trans ((mul_le_mul_of_nonneg_left hgapD (by norm_num)).trans_eq (by ring)),?_⟩
  have hbnd := add_le_add (mul_le_mul_of_nonneg_left hgapDD (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul (mul_le_mul_of_nonneg_left hvD (by norm_num : (0:ℝ) ≤ 4)) hgapD (abs_nonneg _)
      (by positivity))
  exact (curvature_gap ha hb).trans (hbnd.trans_eq (by ring))

end KAM.III


