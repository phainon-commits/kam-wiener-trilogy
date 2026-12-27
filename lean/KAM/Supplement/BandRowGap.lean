import KAM.Supplement.BandRow

/-! The margin from the next lattice band controls the shifted complex
denominator uniformly, including the first discarded multiple. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_complex_gap {t K : ℝ} (hK : 0 ≤ K) {q i : ℤ} {a : ℂ}
    (ha : ‖a-1‖ ≤ K*t) (hq : |(q:ℝ)| ≤ (1-(K+1)*t)*|(i:ℝ)|) :
    t*|(i:ℝ)| ≤ ‖(q:ℂ)*a-i‖ := by
  have ha' : ‖a‖ ≤ 1+K*t := by
    have h := norm_add_le (a-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,ha]
  have hb := norm_sub_norm_le (i:ℂ) ((q:ℂ)*a)
  rw [norm_sub_rev,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hb
  push_cast at hb
  have h1 : 0 ≤ (1-(K+1)*t)*|(i:ℝ)| := (abs_nonneg _).trans hq
  have hT := mul_le_mul hq ha' (norm_nonneg _) h1
  have hh : 0 ≤ (K+1)*K*t^2*|(i:ℝ)| := by positivity
  nlinarith only [hb,hT,hh]

theorem band_discarded_row {ω ρ : ℝ} {F u : Strip.Seq} (hu : Solution ω ρ F u)
    (hreal : RealSeq u) (hdd : Mem ρ (D (D u))) (q i : ℤ) (hi : i ≠ 0)
    {y B C t K : ℝ} (hy : |y| < ρ) (ht : 0 < t) (hK : 0 ≤ K)
    (hB : size ρ (D (D u)) ≤ B) (hs : size ρ (D u) ≤ K*t)
    (hq : |(q:ℝ)| ≤ (1-(K+1)*t)*|(i:ℝ)|)
    (hC : Real.exp (4*Real.pi * |(q:ℝ)| * |y|) ≤ C) :
    ‖conv (Newton.slope u) (carrier q u) i‖ ≤
      (B*C/(2*Real.pi*t^2*|(i:ℝ)|))*Real.exp (2*Real.pi*i*y) := by
  have hi' : 0 < |(i:ℝ)| := by exact_mod_cast abs_pos.mpr hi
  have hD : 0 < t*|(i:ℝ)| := mul_pos ht hi'
  have hg (x : ℝ) : t*|(i:ℝ)| ≤ ‖(q:ℂ)*eval (Newton.slope u) ((x:ℂ)+(y:ℂ)*Complex.I)-i‖ := by
    have hx : |(((x:ℂ)+(y:ℂ)*Complex.I):ℂ).im| ≤ ρ := by simpa using hy.le
    apply band_complex_gap hK _ hq
    rw [eval_slope hu.deriv hx,add_sub_cancel_left]
    exact (hu.deriv.eval_bound hx).trans hs
  refine (band_transported_row hu hreal hdd q i hy hD hB hg hC).trans_eq ?_
  congr 1
  rw [mul_pow]
  have hπ : 0 < Real.pi := Real.pi_pos
  field_simp [hi'.ne',ht.ne',hπ.ne']

end KAM.Supplement
