import KAM.III.RotationJacobi

/-! Evaluation of the genuine holomorphic chart along a straight line in
the parameter and physical position. This supplies mixed directions for
the transport comparison. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Filter
open scoped Topology

theorem chart_eval_line {S : Set ℂ} {u : ℂ → Strip.Seq} {ρ M : ℝ}
    (ho : IsOpen S) (h0 : (0:ℂ) ∈ S) (hρ : 0 < ρ) (hu : Hol S u)
    (hb : Bound S ρ M u) (x c : ℝ) :
    HasDerivAt (fun t : ℝ => (eval (u t) (x+c*t:ℝ)).re)
      ((eval (tangent u 0) x).re + c*(eval (D (u 0)) x).re) 0 := by
  let X := fun t : ℂ => (x:ℂ)+(c:ℂ)*t
  let S' := S ∩ {t : ℂ | |(X t).im| < ρ/2}
  have hS' : IsOpen S' := ho.inter (isOpen_lt
    (Complex.continuous_im.comp (continuous_const.add (continuous_const.mul continuous_id))).abs
    continuous_const)
  have h0' : (0:ℂ) ∈ S' := ⟨h0,by dsimp [X]; simpa using (half_pos hρ)⟩
  let F := fun k t => u t k * wave k (X t)
  have hX (t : ℂ) : HasDerivAt X (c:ℂ) t := by
    simpa [X] using (((hasDerivAt_id t).const_mul (c:ℂ)).const_add (x:ℂ))
  have hWave (k : ℤ) (t : ℂ) : HasDerivAt (fun t => wave k (X t))
      (wave k (X t) * (mode k * c)) t := by
    exact ((hX t).const_mul (mode k)).cexp
  have hF (k : ℤ) : DifferentiableOn ℂ (F k) S' :=
    ((hu k).mono (Set.inter_subset_left)).mul
      (fun t _ => (hWave k t).differentiableAt.differentiableWithinAt)
  have hM : 0 ≤ M := (size_nonneg _ _).trans (hb 0 h0).2
  have hW (k : ℤ) (t : ℂ) (ht : t ∈ S') :
      ‖F k t‖ ≤ (weight (ρ/2) k)⁻¹*M := by
    unfold F
    rw [norm_mul]
    refine (mul_le_mul (hb.coeff t ht.1 k) (wave_norm ht.2.le k)
      (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (weight_pos _ _).le) hM)).trans_eq ?_
    have he : weight ρ k = weight (ρ/2) k * weight (ρ/2) k := by
      rw [← weight_split,show ρ/2+ρ/2=ρ by ring]
    rw [he]
    field_simp [ne_of_gt (weight_pos _ _)]
  have hSumm := (inverse_weight_sum (half_pos hρ)).mul_right M
  have hsum := Complex.hasSum_deriv_of_summable_norm hSumm hF hS' hW h0'
  have hd := (Complex.differentiableOn_tsum_of_summable_norm hSumm hF hS' hW)
    |>.differentiableAt (hS'.mem_nhds h0') |>.hasDerivAt
  have hident (k : ℤ) : deriv (F k) 0 =
      tangent u 0 k * wave k x + ((c:ℂ)*D (u 0) k)*wave k x := by
    have ht := ((hu k).differentiableAt (ho.mem_nhds h0)).hasDerivAt
    have hEq : deriv (F k) 0 = tangent u 0 k * wave k (X 0) +
        u 0 k * (wave k (X 0) * (mode k * c)) := (ht.mul (hWave k 0)).deriv
    rw [hEq]
    simp only [X,mul_zero,add_zero,tangent,D,Coeff.diagonal_apply]
    ring
  have hU := (hu.tangent_mem ho hρ hb h0).terms (z := (x:ℂ)) (by simp)
  have hDu := ((hb 0 h0).1.derivative hρ).1
  rw [sub_self] at hDu
  have hD := (hDu.terms (z := (x:ℂ)) (by simp)).of_norm
  have he : deriv (fun t => ∑' k, F k t) 0 = eval (tangent u 0) x + (c:ℂ)*eval (D (u 0)) x := by
    have ht := hsum.congr_fun (fun k => (hident k).symm)
    have ht' := hU.of_norm.hasSum.add (hD.hasSum.mul_left (c:ℂ))
    apply ht.unique
    exact ht'.congr_fun (fun k => by ring)
  rw [he] at hd
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd.comp_ofReal
  simpa only [F,X,eval,Complex.reCLM_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Function.comp_apply] using! hh

end KAM.III

