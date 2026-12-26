import KAM.I.WaveResponse

/-! Recovery of a normalized response from the flux without any regularity
loss hypothesis on the known solution of the linearized equation. -/
noncomputable section
namespace KAM.I.Strip

variable {ω : ℝ} {u w b v A y g : Seq}

theorem reverse_plus (hi : Irrational ω) (w : Seq) :
    solvePlus ω (translate ω w - w) = w - w 0 • unit := by
  funext k
  by_cases hk : k = 0
  · simp [hk,solvePlus,Coeff.invertOffZero]
  · have hn : symbol ω k ≠ 0 := norm_pos_iff.mp (chord_pos hi hk)
    simp only [solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,if_neg hk,Pi.sub_apply,
      translate,Pi.smul_apply,unit,spike,smul_zero,sub_zero]
    change (symbol ω k)⁻¹ * (wave k ω * w k - w k) = _
    rw [show wave k ω * w k - w k = symbol ω k * w k by rw [symbol,sub_mul,one_mul],
      inv_mul_cancel_left₀ hn]

theorem reverse_minus (hi : Irrational ω) (w : Seq) :
    solveMinus ω (w - translate (-ω) w) = w - w 0 • unit := by
  rw [solveMinus,← neg_sub,solvePlus,map_neg,neg_neg]
  exact reverse_plus hi.neg w

theorem recover_flux (hi : Irrational ω) (hm : Mem 0 A) (hb : Mem 0 b)
    (hA : conv A b = unit) (hn : b 0 ≠ 0) (hy : Mem 0 y) (hz : y 0 = 0) :
    let p := conv A y
    adjusted b (solveMinus ω (p - translate (-ω) p)) = y := by
  intro p
  have hp : Mem 0 p := (hm.product hy le_rfl).1
  have he : conv p b = y := by
    rw [conv_comm]
    unfold p
    rw [← conv_assoc (weight_pos 0) (weight_add le_rfl) hb.summable hm.summable hy.summable,
      conv_comm b A,hA,unit,unit_conv]
  have h₀ : conv b (solveMinus ω (p - translate (-ω) p)) = y - p 0 • b := by
    rw [reverse_minus hi,conv_comm,
      hp.sub_conv ((unit_mem 0).scale (p 0)).1 hb le_rfl,he,scale_conv,unit,unit_conv]
  rw [adjusted,h₀,Pi.sub_apply,hz,zero_sub,neg_neg,Pi.smul_apply,smul_eq_mul,
    mul_div_cancel_right₀ _ hn,sub_add_cancel]

theorem recover_normalized (hi : Irrational ω)
    (hm : Mem 0 (Newton.slope u)) (hb : Mem 0 b)
    (hA : conv (Newton.jacobi ω u) b = unit) (hn : b 0 ≠ 0)
    (h₀ : v 0 = 0) (hw : Mem 0 w) (hv : conv (Newton.slope u) w = v)
    (hq : let p := conv (Newton.jacobi ω u) (translate ω w - w)
          p - translate (-ω) p = conv (Newton.slope u) g) :
    JacobiResponse ω u b g = v := by
  have hj : Mem 0 (Newton.jacobi ω u) := (hm.product (hm.translate_bound ω).1 le_rfl).1
  have hy := ((hw.translate_bound ω).1.sub hw).1
  have hz : (translate ω w - w) 0 = 0 := by simp [translate,wave,mode]
  have he := recover_flux hi hj hb hA hn hy hz
  dsimp only at he hq
  rw [hq] at he
  have ha : conv (Newton.slope u) (w - w 0 • unit) = v - w 0 • Newton.slope u := by
    rw [conv_comm,hw.sub_conv ((unit_mem 0).scale _).1 hm le_rfl,conv_comm w,hv,
      scale_conv,unit,unit_conv]
  dsimp only [JacobiResponse,centeredProduct]
  rw [he,reverse_plus hi,ha,Pi.sub_apply,h₀,zero_sub,Pi.smul_apply,slope_zero,
    smul_eq_mul,mul_one,neg_smul,sub_neg_eq_add,sub_add_cancel]

end KAM.I.Strip
