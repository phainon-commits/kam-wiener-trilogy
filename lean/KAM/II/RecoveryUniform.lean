import KAM.II.RecoveryPath
import KAM.II.RecoveryTests

/-! The uniform leading term and its relative consequence, from real
derivatives on the one-wave tests and the sequential tail paths. -/
namespace KAM.II.Recovery
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nonempty I]
variable {u : X → Y} {π : X →L[ℝ] X} {ok : X → Prop}
  {H : I → X} {v : X → I → Y} {t ρ E C : ℝ}

theorem Tests.upper (s : Tests u π ok H v t ρ E) {f : X} (hf : feasible π ok t f)
    (p : TailPath u H v (π f) f t ρ E) :
    ‖u f - u (π f)‖ ≤ t*Lambda v π ok t + t*E := by
  have ht := s.pos
  have he := s.error
  have hρ := s.rho_nonneg
  have hL := hρ.trans s.rho_le
  have hg := s.project hf
  apply p.bound (by positivity)
  intro i
  rw [mul_add, mul_max_of_nonneg _ _ (sub_nonneg.mpr hg.1)]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (sub_le_self _ (norm_nonneg _)) he)
  apply max_le
  · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (norm_nonneg _)) hρ).trans
      (mul_le_mul_of_nonneg_left s.rho_le ht.le)
  · rw [← score_scale ht]
    exact mul_le_mul_of_nonneg_left (s.le_Lambda hg i) ht.le

theorem uniform (s : Tests u π ok H v t ρ (C*t*ρ))
    (p : ∀ f, feasible π ok t f → Nonempty (TailPath u H v (π f) f t ρ (C*t*ρ))) :
    t*Lambda v π ok t - C*t^2*ρ ≤ J u π ok t ∧
    J u π ok t ≤ B u π ok t ∧ B u π ok t ≤ t*Lambda v π ok t + C*t^2*ρ := by
  rw [show C*t^2*ρ=t*(C*t*ρ) by ring]
  apply sandwich
  · exact ⟨s.zero.1,by rw [map_zero]; exact s.base⟩
  · intro f hf
    obtain ⟨path⟩ := p f hf
    exact s.upper hf path
  · intro A r ha
    exact s.lower ha

theorem relative (s : Tests u π ok H v t ρ (C*t*ρ))
    (p : ∀ f, feasible π ok t f → Nonempty (TailPath u H v (π f) f t ρ (C*t*ρ)))
    (hc : 0 ≤ C) (ht : C*t ≤ 1/2) :
    B u π ok t ≤ (1+4*C*t) * J u π ok t := by
  obtain ⟨hl,_,hu⟩ := uniform s p
  have hρ := s.rho_nonneg
  have hp := s.pos
  have hJ : t*ρ ≤ 2*J u π ok t := by
    linarith [mul_le_mul_of_nonneg_left s.rho_le hp.le,
      mul_le_mul_of_nonneg_right ht (mul_nonneg hp.le hρ)]
  linarith [mul_le_mul_of_nonneg_left hJ (mul_nonneg hc hp.le)]

end KAM.II.Recovery
