import KAM.II.FixedNecessary

/-! Consequences of the recovery sandwich at a fixed rotation.
All constants here can depend on the rotation. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)


def Sandwich (ω A r : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ t₀ B : ℝ, 0 < t₀ ∧ 0 < B ∧ ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
    t*w.envelope A t (w.baseWeight r) ≤ B*F N t ∧
    F N t ≤ B*(t*w.envelope A t (w.curvature r))

def controlled (hw : Irrational ω) (A r : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ {N n : ℕ} (w : Window ω N), w.u = CF.pair hw n →
    cross hw A n * w.curvature r ≤ B*(P hw n)^2

variable {F : ℕ → ℝ → ℝ} {t B : ℝ}

theorem necessary_law (a : Assumptions ω τ γ r s)
    (h : Sandwich ω (r-s) r F) (hl : LinearLaw ω (r-s) F) : test hw (r-s) r := by
  obtain ⟨u,b,hu,hb,h₁⟩ := h
  obtain ⟨v,c,hv,hc,h₂⟩ := hl
  have hp : 0 < min u v := lt_min hu hv
  apply necessary hw a hp (mul_pos hb hc)
  intro N w
  apply le_of_mul_le_mul_left _ hp
  exact ((h₁ w hp (min_le_left _ _)).1.trans (mul_le_mul_of_nonneg_left
    (h₂ N _ hp (min_le_right _ _)).2 hb.le)).trans_eq (by ring)

theorem root_le {x C p : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hc : 0 ≤ C) (ht : t ≤ 1) (hb : 0 < B) (h : x*C ≤ B*p^2) :
    Real.sqrt (t*x*C)/p ≤ Real.sqrt B := by
  rw [div_le_iff₀ hp]
  have hh := (mul_le_of_le_one_left (mul_nonneg hx.le hc) ht).trans h
  rw [← mul_assoc] at hh
  simpa only [Real.sqrt_mul hb.le,Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt hh

theorem score_bound (a : Assumptions ω τ γ r s) (w : Window ω N)
    (he : w.u = CF.pair hw n) (hc : 0 ≤ w.curvature r)
    (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < B)
    (h : cross hw (r-s) n * w.curvature r ≤ B*(P hw n)^2) :
    w.envelope (r-s) t (w.curvature r) ≤
      max 1 (blockCost (r-s)*Real.sqrt B)*rho ω (r-s) N := by
  have hp := (a.rho_pos N).le
  apply max_le (le_mul_of_one_le_left hp (le_max_left _ _))
  have hh := score_max hw a.bdd (by linarith [a.weight]) n (first_pos N) ht.le hc
  have hl := block_lower hw a w he
  unfold Window.P Window.Q at hl ⊢
  rw [he] at hl ⊢
  have hr := root_le (Ppos hw n) (cross_pos hw a.bdd n) hc hu hb h
  refine hh.trans ((mul_le_mul hl hr (div_nonneg (Real.sqrt_nonneg _) (Ppos hw n).le)
    (mul_nonneg (blockCost_pos _).le hp)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp

theorem sufficient_law (a : Assumptions ω τ γ r s)
    (h : Sandwich ω (r-s) r F) (hc : controlled hw (r-s) r) :
    LinearLaw ω (r-s) F := by
  obtain ⟨u,b,hu,hb,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := hc
  let V := max 1 (blockCost (r-s)*Real.sqrt B)
  have hv : 1 ≤ V := le_max_left _ _
  have hv' := zero_lt_one.trans_le hv
  refine ⟨min u 1,b*V,by positivity,mul_pos hb hv',?_⟩
  intro N t ht hs
  let w := window hw N
  obtain ⟨hw',n,he⟩ := w.genuine
  have he' : w.u = CF.pair hw n := he
  obtain ⟨hl,hr⟩ := h₁ w ht (le_min_iff.mp hs).1
  have hf := (mul_pos ht (w.envelope_pos a t (w.baseWeight r))).trans_le hl
  have hy : 0 < F N t := pos_of_mul_pos_right hf hb.le
  constructor
  · exact ((mul_le_mul_of_nonneg_left (w.rho_envelope _ _ _) ht.le).trans hl).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb.le hv) hy.le)
  have hh := score_bound hw a w he' (w.curvature_pos hw r).le ht (le_min_iff.mp hs).2 hB
    (h₂ w he')
  apply (hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht.le)
    hb.le)).trans_eq
  unfold V
  ring

end Fixed
end KAM.II
