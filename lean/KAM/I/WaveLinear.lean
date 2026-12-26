import KAM.I.WaveCost

/-! Linearity on every positive input width. Intermediate summability
is established before using additivity of a convolution. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A ν L d ρ : ℝ} {a b z v f g u : Seq}

theorem conv_scale (a f : Seq) (c : ℂ) : conv a (c • f) = c • conv a f := by
  rw [conv_comm,scale_conv,conv_comm]

theorem Mem.conv_add (ha : Mem ρ a) (hf : Mem ρ f) (hg : Mem ρ g) (hρ : 0 ≤ ρ) :
    conv a (f+g) = conv a f + conv a g := by
  rw [conv_comm,add_conv (weight_pos ρ) (weight_add hρ) hf.summable hg.summable ha.summable,
    conv_comm f,conv_comm g]

theorem adjusted_scale (b z : Seq) (c : ℂ) : adjusted b (c • z) = c • adjusted b z := by
  rw [adjusted,adjusted,conv_scale,Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,
    ← mul_div_assoc,mul_neg]

theorem adjusted_add (hb : Mem ρ b) (hz : Mem ρ z) (hv : Mem ρ v) (hρ : 0 ≤ ρ) :
    adjusted b (z+v) = adjusted b z + adjusted b v := by
  rw [adjusted,adjusted,adjusted,hb.conv_add hz hv hρ,Pi.add_apply,neg_add,add_div,add_smul,
    add_add_add_comm]

theorem Mem.adjusted_mem (hb : Mem ρ b) (hz : Mem ρ z) (hρ : 0 ≤ ρ) :
    Mem ρ (adjusted b z) := ((hb.product hz hρ).1.add (hb.scale _).1).1

theorem centered_scale (a z : Seq) (c : ℂ) :
    centeredProduct a (c • z) = c • centeredProduct a z := by
  rw [centeredProduct,centeredProduct,conv_scale,Pi.smul_apply,smul_eq_mul,smul_sub,smul_smul]

theorem centered_add (ha : Mem ρ a) (hz : Mem ρ z) (hv : Mem ρ v) (hρ : 0 ≤ ρ) :
    centeredProduct a (z+v) = centeredProduct a z + centeredProduct a v := by
  rw [centeredProduct,centeredProduct,centeredProduct,ha.conv_add hz hv hρ,
    Pi.add_apply,add_smul,add_sub_add_comm]

theorem response_scale (ω : ℝ) (u b f : Seq) (c : ℂ) :
    JacobiResponse ω u b (c • f) = c • JacobiResponse ω u b f := by
  simp only [JacobiResponse,conv_scale,solveMinus,solvePlus,map_smul,
    ← smul_neg,adjusted_scale,centered_scale]

theorem response_zero (ω : ℝ) (u b : Seq) : JacobiResponse ω u b 0 = 0 := by
  simpa using response_scale ω u b 0 0

theorem Band.response_add (h : Band ω A ν L d) (hρ : 0 ≤ ρ-d/L-d/L)
    (hd : Mem ρ (D u)) (hb : Mem ρ b) (hf : Mem ρ f) (hg : Mem ρ g) :
    JacobiResponse ω u b (f+g) = JacobiResponse ω u b f + JacobiResponse ω u b g := by
  have h₁ : 0 ≤ ρ-d/L := by linarith [h.shift]
  have h₂ : 0 ≤ ρ := by linarith [h.shift]
  have ha := Newton.mem_slope hd
  have hb' := (hb.restrict (sub_le_self _ h.shift.le)).1
  let z := fun q => solveMinus ω (conv (Newton.slope u) q)
  let w := fun q => solvePlus ω (adjusted b (z q))
  have hz {q} (hq : Mem ρ q) : Mem (ρ-d/L) (z q) :=
    (h.arbitrary (ha.product hq h₂).1 true).1
  have hw {q} (hq : Mem ρ q) : Mem (ρ-d/L-d/L) (w q) :=
    (h.arbitrary (hb'.adjusted_mem (hz hq) h₁) false).1
  have he : z (f+g) = z f + z g := by
    simp only [z,ha.conv_add hf hg h₂,solveMinus,solvePlus,map_add,neg_add]
  have hw' : w (f+g) = w f + w g := by
    simp only [w,he,adjusted_add hb' (hz hf) (hz hg) h₁,solvePlus,map_add]
  change centeredProduct _ (w (f+g)) = centeredProduct _ (w f) + centeredProduct _ (w g)
  rw [hw']
  exact centered_add (ha.restrict (by linarith [h.shift])).1 (hw hf) (hw hg) hρ

end KAM.I.Strip
