import KAM.II.LagSeries

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

theorem factorial_loss {σ : ℝ} (hσ : 0 < σ) (j : ℤ) (p : ℕ) :
    weight (-σ) j * (‖mode j‖^p/((p+1).factorial : ℝ)) ≤ (σ⁻¹)^p := by
  let X := σ*‖mode j‖
  have hX : 0 ≤ X := mul_nonneg hσ.le (norm_nonneg _)
  have hh := Real.pow_div_factorial_le_exp X hX p
  have hp : (0 : ℝ) < p.factorial := by positivity
  have hfac : (p.factorial : ℝ) ≤ (p+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  have hρ : weight (-σ) j = (Real.exp X)⁻¹ := by
    rw [weight,← Real.exp_neg]
    congr 1
    unfold X
    rw [norm_mode]
    ring
  rw [hρ]
  have hm : (0 : ℝ) ≤ ‖mode j‖^p := pow_nonneg (norm_nonneg _) _
  calc
    _ ≤ (Real.exp X)⁻¹*(‖mode j‖^p/(p.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hm hp hfac) (by positivity)
    _ = (σ⁻¹)^p * ((Real.exp X)⁻¹ * (X^p/(p.factorial : ℝ))) := by
      dsimp only [X]
      rw [mul_pow,inv_pow]
      field_simp
    _ ≤ (σ⁻¹)^p * 1 := mul_le_mul_of_nonneg_left
      ((inv_mul_le_iff₀ (Real.exp_pos X)).mpr (by simpa using hh)) (by positivity)
    _ = _ := mul_one _

theorem lagrangeTerm_mem {R σ : ℝ} {u w : Strip.Seq}
    (hR : 0 ≤ R) (hσ : 0 < σ) (hu : Mem R (D u)) (hw : Mem R w) (p : ℕ) :
    Mem (R-σ) (lagrangeTerm u w p) ∧
      size (R-σ) (lagrangeTerm u w p) ≤
        (size R w*size R (slope u))*(size R w/σ)^p := by
  let g := conv (slope u) (power w (p+1))
  have hg := (mem_slope hu).product (hw.power_bound hR (p+1)).1 hR
  have hh (j : ℤ) : mass (R-σ) (lagrangeTerm u w p) j ≤ (σ⁻¹)^p * mass R g j := by
    unfold mass lagrangeTerm
    rw [norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    rw [show R-σ=R+(-σ) by ring, weight_split]
    change weight R j*weight (-σ) j*
      (((p+1).factorial:ℝ)⁻¹*‖mode j‖^p*‖g j‖) ≤ _
    have h := mul_le_mul_of_nonneg_right (factorial_loss hσ j p)
      (mul_nonneg (weight_pos R j).le (norm_nonneg (g j)))
    have he : weight R j * weight (-σ) j *
      ((↑(p + 1).factorial)⁻¹ * ‖mode j‖^p * ‖g j‖) =
        (weight (-σ) j * (‖mode j‖^p / ↑(p+1).factorial))*(weight R j*‖g j‖) := by
      rw [div_eq_mul_inv]
      ring
    rw [he]
    exact h
  have hs := hg.1.summable.mul_left ((σ⁻¹)^p)
  have hmem := Summable.of_nonneg_of_le (mass_nonneg _ _) hh hs
  refine ⟨hmem,(hmem.tsum_le_tsum hh hs).trans ?_⟩
  rw [hg.1.summable.tsum_mul_left]
  have hb := hg.2.trans (mul_le_mul_of_nonneg_left (hw.power_bound hR (p+1)).2 (size_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (inv_nonneg.mpr hσ.le) _)).trans_eq
    (by rw [div_pow,div_eq_mul_inv,← inv_pow,pow_succ]; ring)

theorem lagrangeSeries_summable {R σ : ℝ} {u w : Strip.Seq}
    (hR : 0 ≤ R) (hσ : 0 < σ) (hu : Mem R (D u)) (hw : Mem R w) (h : size R w<σ) :
    (∀ p, Mem (R-σ) (lagrangeTerm u w p)) ∧
      Summable (fun p => size (R-σ) (lagrangeTerm u w p)) := by
  have hh := lagrangeTerm_mem hR hσ hu hw
  have hq : |size R w/σ|<1 := by
    rw [abs_of_nonneg (div_nonneg (size_nonneg _ _) hσ.le),div_lt_one hσ]
    exact h
  exact ⟨fun p => (hh p).1, Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) (fun p => (hh p).2)
    ((summable_geometric_of_abs_lt_one hq).mul_left _)⟩

theorem lagrangeTerm_scale (u w : Strip.Seq) (ζ : ℂ) (p : ℕ) :
    lagrangeTerm u (ζ • w) p = ζ^(p+1) • lagrangeTerm u w p := by
  funext j
  unfold lagrangeTerm
  rw [power_scale_lag,conv_comm,scale_conv,conv_comm,Pi.smul_apply,smul_eq_mul,
    Pi.smul_apply,smul_eq_mul]
  ring

/-- The Lagrange series holds on a reduced strip, with summable Wiener
norms uniformly for complex parameters of modulus at most two. -/
theorem lagrange_inverse_disk {R σ : ℝ} {u w : Strip.Seq}
    (hσ : 0 < σ) (hR : σ < R)
    (hu : Mem R u) (hdu : Mem R (D u)) (hw : Mem R w) (hd : Mem R (D w))
    (hW : size R w ≤ σ/8) (hD : size R (D w) ≤ 1/4)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
    ∃ v, Mem (R-σ/2) v ∧ size (R-σ/2) v ≤ size R (ζ • w) ∧ compose (ζ • w) v=v ∧
      Summable (fun p : ℕ => size (R-σ) (ζ^(p+1) • lagrangeTerm u w p)) ∧
      candidate u v -u = series (fun p => ζ^(p+1) • lagrangeTerm u w p) := by
  let wζ := ζ • w
  have hwζ : Mem R wζ := (hw.scale ζ).1
  have hdζ : Mem R (D wζ) := by
    change Mem R ((Coeff.diagonal mode) (ζ • w))
    rw [map_smul]
    exact (hd.scale ζ).1
  have hsW : size R wζ ≤ σ/4 := by
    have hh := mul_le_mul hζ hW (size_nonneg _ _) (by norm_num : (0:ℝ)≤2)
    rw [show 2*(σ/8)=σ/4 by ring] at hh
    exact (hw.scale ζ).2.trans_le hh
  have hsD : size R (D wζ) ≤ 1/2 := by
    change size R ((Coeff.diagonal mode) (ζ • w))≤_
    rw [map_smul,(hd.scale ζ).2]
    exact (mul_le_mul hζ hD (size_nonneg _ _) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  let ρ := R-σ/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have he : ρ+σ/2=R := by dsimp [ρ]; ring
  have hw' : Mem (ρ+σ/2) wζ := by rwa [he]
  have hd' : Mem (ρ+σ/2) (D wζ) := by rwa [he]
  obtain ⟨v,hv,hv',hfix,_⟩ := inverse_strip (R := σ/2) hρ.le hw' hd'
    (by rw [he]; linarith) (by rwa [he])
  have hsρ : size R wζ < ρ := by dsimp [ρ]; linarith
  have hvρ : size ρ v < R-ρ := by rw [he] at hv'; dsimp [ρ] at *; linarith
  have hC := (lagrangeSeries_summable (hσ.trans hR).le
    hσ hdu hwζ (by linarith)).2
  refine ⟨v,hv,?_,hfix,?_,?_⟩
  · rwa [he] at hv'
  · exact hC.congr (fun p => congrArg (size (R-σ)) (lagrangeTerm_scale u w ζ p))
  · funext j
    change candidate u v j-u j = ∑' p, (ζ^(p+1) • lagrangeTerm u w p) j
    simp_rw [← lagrangeTerm_scale]
    exact candidate_lagrange_row hρ (by dsimp [ρ]; linarith) hu hdu hwζ hdζ hsρ
      (hsD.trans_lt (by norm_num)) hv hvρ hfix j

end KAM.II
