import KAM.I.NewtonHolStep

/-! A uniform margin for the corrected Fourier series. -/
noncomputable section
namespace KAM.I.Newton.Parameters
open Strip
variable {ω r s e : ℝ} {F u U : Strip.Seq}

theorem output (hr : 0 ≤ r) (hs : 0 < s)
    (ha : Approx ω (inputWidth r s) e F u) (hi : Trace ω r s F u U) :
    Mem (r+s/2) U ∧ size (r+s/2) U ≤ 6*s + 1/16 := by
  obtain ⟨_,_,_,_,_,_,v,hv,hv',_,rfl⟩ := hi
  have hR : r+s+s+s ≤ inputWidth r s := by rw [inputWidth_eq]; linarith
  have hu := (ha.mem.restrict hR).1
  have hd := ha.deriv.restrict hR
  have hb := hd.2.trans ha.small
  have hp : 0 ≤ r+s+s := by linarith
  have h₀ := (hu.restrict (le_add_of_nonneg_right hs.le)).1
  have ht := compose_diff hv (mem_zero _) hp hv' (by rw [size_zero]; exact hs.le) hu hd.1
  rw [compose_zero hp h₀,sub_zero] at ht
  have hc := (compose_on_ball hp hu hv hv').1
  have he : size (r+s+s) (candidate u v - u) ≤ 3*s/2 := by
    rw [candidate,add_sub_assoc]
    apply (hv.add (hc.sub h₀).1).2.trans
    linarith [ht.trans (mul_le_mul hb hv' (size_nonneg _ _) (by norm_num))]
  have h₁ : Mem (r+s/2+3*s/2) u := by rw [show r+s/2+3*s/2 = r+s+s by ring]; exact h₀
  have h₂ := ha.deriv.restrict (show r+s/2+3*s/2 ≤ inputWidth r s by
    rw [inputWidth_eq];linarith)
  have hh := recenter_cost (by linarith : 0 ≤ r+s/2) h₁ h₂.1
    ((h₂.2.trans ha.small).trans (by norm_num)) ha.normalized
    (f := candidate u v) (by rw [show r+s/2+3*s/2 = r+s+s by ring]; exact (hv.add hc).1)
    (by rw [show r+s/2+3*s/2 = r+s+s by ring]; exact he)
  have hl := ha.mem.restrict (show r+s/2 ≤ inputWidth r s by rw [inputWidth_eq];linarith)
  have hl' := hl.2.trans ((norm_by_derivative ha.deriv ha.normalized).trans ha.small)
  refine ⟨hh.1,?_⟩
  have hh' := hh.2.1
  rw [show r+s/2+3*s/2 = r+s+s by ring] at hh'
  have h₃ := ((hh.1.sub hl.1).1.add hl.1).2
  rw [sub_add_cancel] at h₃
  linarith

end KAM.I.Newton.Parameters
