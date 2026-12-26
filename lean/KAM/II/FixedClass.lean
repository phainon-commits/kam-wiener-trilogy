import KAM.II.FixedApplication
import KAM.II.ClassThreshold

/-! Uniform linear recovery on a class, with equality permitted in
the exponent comparison. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

def UniformEstimate (τ γ r s : ℝ) : Prop :=
  ∃ t₀ B : ℝ, 0 < t₀ ∧ 0 < B ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
    ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
      t*w.envelope (r-s) t (w.baseWeight r) ≤ B*actualJ ω r s N (fun _ => True) t ∧
      actualJ ω r s N (fun _ => True) t ≤ actualB ω r s N (fun _ => True) t ∧
      actualB ω r s N (fun _ => True) t ≤ B*(t*w.envelope (r-s) t (w.curvature r))

def UniformLinear (τ γ r s : ℝ) : Prop :=
  ∃ t₀ B : ℝ, 0 < t₀ ∧ 0 < B ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
    ∀ (N : ℕ) {t : ℝ}, 0 < t → t ≤ t₀ →
      t*rho ω (r-s) N ≤ B*actualJ ω r s N (fun _ => True) t ∧
      actualJ ω r s N (fun _ => True) t ≤ actualB ω r s N (fun _ => True) t ∧
      actualB ω r s N (fun _ => True) t ≤ B*(t*rho ω (r-s) N)

namespace Fixed

def classCost (γ A : ℝ) := (2*Real.pi/γ)^(A/(A+2))
theorem classCost_pos (hg : 0 < γ) (A : ℝ) : 0 < classCost γ A := by
  unfold classCost
  positivity

theorem class_cross (a : Assumptions ω τ γ r s) (w : Window ω N)
    (he : w.u = CF.pair a.irr n) :
    cross a.irr (r-s) n ≤ classCost γ (r-s) * P a.irr n ^ (ClassTest.cross τ (r-s)) := by
  let A := r-s
  have ha : 0 ≤ A := by unfold A; linarith [a.weight]
  have ht : 0 < A+2 := by linarith
  have hp := Ppos a.irr n
  have hg := a.pos
  have hc := classCost_pos a.pos A
  have hx : 0 < cross a.irr A n := cross_pos a.irr a.bdd n
  have hq : Q a.irr n ≤ (2*Real.pi/γ)*P a.irr n ^ τ := by
    have hh := w.Q_upper a
    unfold Window.P Window.Q at hh
    rw [he] at hh
    exact hh
  change cross a.irr A n ≤ classCost γ A * P a.irr n ^ (ClassTest.cross τ A)
  rw [← Real.rpow_le_rpow_iff hx.le (by positivity) ht]
  apply ((cross_bill a.irr a.bdd ha n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Qpos a.irr n).le hq ha) (sq_nonneg _))).trans_eq
  rw [Real.mul_rpow hc.le (by positivity),classCost,← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ ht.ne',ClassTest.cross,← Real.rpow_mul hp.le,
    div_mul_cancel₀ _ ht.ne',Real.rpow_add hp,Real.rpow_two,Real.rpow_mul hp.le,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem class_control (a : Assumptions ω τ γ r s) (h : ClassTest.criterion τ r s)
    (w : Window ω N) (he : w.u = CF.pair a.irr n) :
    cross a.irr (r-s) n * w.curvature r ≤
      classCost γ (r-s)*(γ⁻¹)^2 * P a.irr n ^ 2 := by
  have hu := w.regular_curvature a
  unfold Window.P at hu
  rw [he] at hu
  have hv := (ClassTest.criterion_iff (by linarith [a.weight] : s < r)).mp h
  have he' : ClassTest.cross τ (r-s) + max 0 (2+2*τ-r) ≤ 2 := by
    have h₁ : ClassTest.slack τ r ≤ 1 := min_le_left _ _
    have h₂ : ClassTest.slack τ r ≤ r-2*τ-1 := min_le_right _ _
    rcases le_total 0 (2+2*τ-r) with hh|hh
    · rw [max_eq_right hh]; linarith
    rw [max_eq_left hh]; linarith
  have hp := Ppos a.irr n
  have hc := classCost_pos a.pos (r-s)
  refine (mul_le_mul (class_cross a w he) hu (w.curvature_pos a.irr r).le
    (by positivity)).trans ?_
  have hd := Real.rpow_le_rpow_of_exponent_le (Pge a.irr n) he'
  rw [Real.rpow_add hp,Real.rpow_two] at hd
  change _ * ((γ⁻¹)^2 * P a.irr n ^ (max 0 (2+2*τ-r))) ≤ _
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hd (mul_nonneg hc.le (sq_nonneg _))

end Fixed

theorem class_positive (hg : 0 < γ) (hc : ClassTest.criterion τ r s)
    (he : UniformEstimate τ γ r s) : UniformLinear τ γ r s := by
  obtain ⟨t₀,B,h₀,hB,h⟩ := he
  let Z := Fixed.classCost γ (r-s)*(γ⁻¹)^2
  let V := max 1 (Fixed.blockCost (r-s)*Real.sqrt Z)
  have hv : 1 ≤ V := le_max_left _ _
  have hv' := zero_lt_one.trans_le hv
  have hz : 0 < Z := mul_pos (Fixed.classCost_pos hg _) (by positivity)
  refine ⟨min t₀ 1,B*V,by positivity,mul_pos hB hv',?_⟩
  intro ω a N t ht hs
  let w := window a.irr N
  obtain ⟨_,n,hn⟩ := w.genuine
  obtain ⟨hl,hm,hr⟩ := h a w ht (le_min_iff.mp hs).1
  have hx := (mul_pos ht (w.envelope_pos a t (w.baseWeight r))).trans_le hl
  refine ⟨((mul_le_mul_of_nonneg_left (w.rho_envelope _ _ _) ht.le).trans hl).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hv)
      (pos_of_mul_pos_right hx hB.le).le),hm,?_⟩
  have hh := Fixed.score_bound a.irr a w hn (w.curvature_pos a.irr r).le ht
    (le_min_iff.mp hs).2 hz (Fixed.class_control a hc w hn)
  apply (hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht.le)
    hB.le)).trans_eq
  unfold V
  ring

end KAM.II
