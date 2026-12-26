import KAM.I.ShellScale

/-! The starting defect for a newly added Fourier shell. -/
noncomputable section
namespace KAM.I.Shell
open Newton Strip

variable {L C τ r x a R ω : ℝ} {f g u : Strip.Seq}

theorem real_height (h : Solution ω R f u) (hu : RealSeq u)
    {z : ℂ} (hz : |z.im| < R) : |(Newton.lift u z).im| ≤ 2 * |z.im| := by
  let A := |z.im|
  have hm (w : ℂ) (hw : w ∈ tube A) : |w.im| < R :=
    lt_of_le_of_lt hw hz
  have hs := mem_slope h.deriv
  have hb : size R (slope u) ≤ 2 := by
    have ht := ((unit_mem R).add h.deriv).2
    rw [unit_size] at ht
    exact ht.trans (by linarith [h.small])
  have ht := increment (tube_convex A)
    (fun w hw => deriv_lift h.mem h.deriv (hm w hw))
    (fun w hw => (hs.eval_bound (hm w hw).le).trans hb)
    (x := (z.re:ℂ)) (by simp [tube,A]) (y := z) (show |z.im| ≤ A from le_rfl)
  have h₁ := (Complex.abs_im_le_norm _).trans ht
  have he : z - (z.re:ℂ) = (z.im:ℂ) * Complex.I := by
    rw [sub_eq_iff_eq_add',Complex.re_add_im]
  have h₂ : (Newton.lift u (z.re:ℂ)).im = 0 := by
    rw [Newton.lift,← hu.eval_real z.re]
    simp
  rw [Complex.sub_im,h₂,sub_zero,he,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at h₁
  exact h₁

def Band (r L a : ℝ) (g : Strip.Seq) : Prop :=
  Force g ∧ Wiener.size (Wiener.weight r) g ≤ a ∧
    ∀ i, g i ≠ 0 → L/2 ≤ |(i:ℝ)| ∧ |(i:ℝ)| ≤ L

theorem Band.strip (h : Band r L a g) (hr : 0 ≤ r) (hL : 0 < L)
    (hm : Wiener.Mem (Wiener.weight r) g) :
    size (2/L) g ≤ Real.exp (4*Real.pi) * (2:ℝ)^r * L^(-r) * a := by
  let B := Real.exp (4*Real.pi) * (2:ℝ)^r * L^(-r)
  have hb : 0 ≤ B := by unfold B; positivity
  have he (i : ℤ) : mass (2/L) g i ≤ B * (Wiener.weight r i * ‖g i‖) := by
    by_cases hi : g i = 0
    · simp [mass,hi]
    obtain ⟨h₁,h₂⟩ := h.2.2 i hi
    have hw : weight (2/L) i ≤ Real.exp (4*Real.pi) := by
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*Real.pi*(2/L))).trans_eq ?_
      field_simp
      ring
    have hj : (L/2)^r ≤ Wiener.weight r i :=
      Real.rpow_le_rpow (by positivity) (h₁.trans (le_max_right _ _)) hr
    rw [mass,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hw.trans ?_) (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hb)
    unfold B
    rw [Real.div_rpow hL.le (by norm_num),Real.rpow_neg hL.le]
    have h₃ := Real.rpow_pos_of_pos hL r
    have h₄ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) r
    field_simp
    exact le_rfl
  have hx : Summable (fun k => Wiener.weight r k * ‖g k‖) := hm
  exact (((h.1.1 _).summable.tsum_le_tsum he (hx.mul_left B)).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left h.2.1 hb)

theorem seed {c : ℂ} (hL : 0 < L) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hc : ‖c‖ ≤ 2*x) (hf : Force f) (hb : Band r L a g)
    (hm : Wiener.Mem (Wiener.weight r) g) (h : Solution ω (2*radius L) f u)
    (hsmall : RealSeq u ∨ size (2*radius L) u ≤ 1/L) :
    Approx ω (2*radius L) (err r L x a) (f + c • g) u := by
  refine ⟨h.normalized,h.mem,h.deriv,h.small,?_⟩
  intro z hz
  have ht : |(Newton.lift u z).im| ≤ 2/L := by
    rw [show 2/L = 2*(1/L) by ring]
    rcases hsmall with ht | ht
    · refine (real_height h ht hz).trans ?_
      unfold radius at hz
      have hh : (1/16:ℝ)/L = (1/L)/16 := by ring
      rw [hh] at hz
      linarith [one_div_pos.mpr hL]
    · rw [Newton.lift,Complex.add_im]
      have he := (Complex.abs_im_le_norm _).trans ((h.mem.eval_bound hz.le).trans ht)
      unfold radius at hz
      have hh : (1/16:ℝ)/L = (1/L)/16 := by ring
      rw [hh] at hz
      exact (abs_add_le _ _).trans (by linarith [one_div_pos.mpr hL])
  have hh := h.exact_eq z hz.le
  unfold Flux.defect at hh ⊢
  rw [(hf.1 _).eval_add ((hb.1.1 _).scale c).1 ht, eval_scale, ← sub_sub,hh,zero_sub,
    norm_neg,norm_mul]
  have hj := ((hb.1.1 _).eval_bound ht).trans (hb.strip hr hL hm)
  exact (mul_le_mul hc hj (norm_nonneg _) (by positivity)).trans_eq (by unfold err bandCost;ring)

end KAM.I.Shell
