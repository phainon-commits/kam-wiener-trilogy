import KAM.III.LedgerSignedScale

noncomputable section
namespace KAM.III

theorem thickness_scale {P ell v p : ℝ} (hP : 1 ≤ P) (hv : v ≤ p) :
    1+ell*P^p ≤ (ell+P^(-v))*P^p := by
  have h := Real.one_le_rpow hP (show 0 ≤ -v+p by linarith)
  rw [Real.rpow_add (zero_lt_one.trans_le hP)] at h
  linarith only [h]

theorem ledger_second_speed_budget {P U V W C : ℝ} {x : Ledger.Point}
    (hx : Ledger.Domain x) (hP : 1 ≤ P) (hU : 0 < U) (hC : 1 ≤ C)
    (hV : P^(x.taylorExp+0.110)/C ≤ V)
    (hW : W/U ≤ C*P^(-4*x.shiftExp-0.00035))
    (hmesh : P^(0.5:ℝ) ≤ 2*U) :
    let ε := P^(-x.massExp)
    P^x.taylorExp/V ≤ C ∧
      (W/U)/ε ≤ C*ε ∧
      P^x.chiExp/(ε*U) ≤ 2*ε ∧
      P^x.taylorExp/(ε*U) ≤ 2*ε := by
  let ε := P^(-x.massExp)
  have hp := zero_lt_one.trans_le hP
  have he := pow_pos_of_large hP (-x.massExp)
  have hC' := zero_lt_one.trans_le hC
  have hb := Ledger.signed_bounds hx
  have hVp : 0 < V := (div_pos (pow_pos_of_large hP _) hC').trans_le hV
  have hχ : P^x.chiExp/(ε*U) ≤ 2*ε := by
    have H : P^(x.chiExp+2*x.massExp) ≤ 2*U :=
      (pow_order hP (by linarith [hb.cutoff_budget])).trans hmesh
    have h1 : 0 < P^x.massExp := pow_pos_of_large hP _
    rw [Real.rpow_add hp,show P^(2*x.massExp)=(P^x.massExp)^2 by
      rw [← Real.rpow_two,← Real.rpow_mul hp.le,mul_comm]] at H
    unfold ε
    rw [Real.rpow_neg hp.le]
    apply (div_le_iff₀ (mul_pos (inv_pos.mpr h1) hU)).2
    calc
      _ ≤ 2*U/(P^x.massExp)^2 := (le_div_iff₀ (sq_pos_of_pos h1)).2 H
      _ = _ := by field_simp [h1.ne']
  refine ⟨?_,?_,hχ,?_⟩
  · apply (div_le_iff₀ hVp).2
    have H := (div_le_iff₀ hC').mp hV
    exact (pow_order hP (show x.taylorExp ≤ x.taylorExp+0.110 by linarith)).trans
      (H.trans_eq (mul_comm _ _))
  · apply (div_le_iff₀ he).2
    refine hW.trans ?_
    have h := pow_order hP (show -4*x.shiftExp-0.00035 ≤ -x.massExp+(-x.massExp) by
      linarith [hb.proxy_budget])
    rw [Real.rpow_add hp] at h
    exact (mul_le_mul_of_nonneg_left h hC'.le).trans_eq (by ring)
  · exact (div_le_div_of_nonneg_right (pow_order hP hb.taylor_chi.le)
      (mul_nonneg he.le hU.le)).trans hχ
theorem ledger_step_budget {P U W E C : ℝ} {x : Ledger.Point}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hx : Ledger.Domain x)
    (hW : W/U ≤ C*P^(-4*x.shiftExp-0.00035))
    (hE : E ≤ C*P^(-2*x.shiftExp-0.00035)) :
    E+W/U ≤ 2*C*P^(-x.massExp-0.00025) := by
  have hb := Ledger.signed_bounds hx
  have H : -4*x.shiftExp-0.00035 ≤ -2*x.shiftExp-0.00035 := by
    linarith [hb.positive_shift]
  have he : -2*x.shiftExp-0.00035 = -x.massExp-0.00025 := by linarith [x.mass_balance]
  have h₂ := hW.trans (mul_le_mul_of_nonneg_left (pow_order hP H) hC)
  rw [he] at h₂ hE
  linarith only [h₂,hE]

end KAM.III
