import KAM.III.ProfileCertificateMatrix

/-! The quadratic certificate controls complex edge differences. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def difference (v : ℤ × ℤ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 30, (incidence v i:ℝ)*x i

theorem form_edge_identity (x : ℕ → ℝ) :
    quadratic 30 (fun i j => (form i j:ℝ)) x =
      ∑ v ∈ pairs, (edge v.1 v.2:ℝ)*(difference v x)^2 := by
  unfold quadratic difference
  have he (i j : ℕ) :
      (form i j:ℝ)*x i*x j =
        ∑ v ∈ pairs, (edge v.1 v.2:ℝ)*((incidence v i:ℝ)*x i)*((incidence v j:ℝ)*x j) := by
    simp only [form,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.range 30) (t:=pairs)]
  apply Finset.sum_congr rfl
  intro v _
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem complex_form_nonneg (hp : ∀ x, 0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x) (x : ℕ → ℂ) :
    0 ≤ ∑ v ∈ pairs, (edge v.1 v.2:ℝ)*
      ‖∑ i ∈ Finset.range 30, (incidence v i:ℂ)*x i‖^2 := by
  have hr := hp (fun i => (x i).re)
  have hi := hp (fun i => (x i).im)
  rw [form_edge_identity] at hr hi
  refine (add_nonneg hr hi).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  let c := ∑ i ∈ Finset.range 30, (incidence v i:ℂ)*x i
  have hcr : c.re = difference v (fun i => (x i).re) := by
    unfold c difference
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_ratCast]
    simp [Complex.mul_re]
  have hci : c.im = difference v (fun i => (x i).im) := by
    unfold c difference
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_ratCast]
    simp [Complex.mul_im]
  change _ = _ * ‖c‖^2
  rw [← hcr,← hci,Complex.sq_norm,Complex.normSq_apply]
  ring

end KAM.III.Profile.Certificate

