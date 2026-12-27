import KAM.Supplement.JumpRows
import KAM.Supplement.JumpSite

/-! Comparing two fixed budgets in the observed problem. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile
variable {hw : Irrational ω} (h : WidePairs hw)

/-- The frequency in the free one-site class may be chosen. Prescribing it changes the answer. -/
theorem prescribed_single (q : ℕ → ℕ) (hq : ∀ᶠ j in atTop, ¬ h.P j ∣ q j) :
    asymptoticRisk ω h.P h.Q (fun j => oneSite (h.P j))
      (fun j => max (Zd 1) (h.delayRatio j)) ∧
    asymptoticRisk ω h.P h.Q (fun j => oneSite (q j))
      (fun j => max W (h.delayRatio j)) :=
  ⟨oneSite_P_risk h (wide_inputs h),oneSite_off_lattice_risk h (wide_inputs h) q hq⟩

private theorem strict_risk_of_limits {p q : ℕ → ℕ} {f g : ℕ → X → Prop} {x y : ℝ}
    (hx : riskLimit ω p q f x) (hy : riskLimit ω p q g y) (hxy : x < y) :
    ∀ᶠ j in atTop, ∀ l : Loss,
      measureError l ω (p j) (q j) (f j) < measureError l ω (p j) (q j) (g j) := by
  obtain ⟨z,hz,hz'⟩ := exists_between hxy
  filter_upwards [hx.1.eventually (gt_mem_nhds hz),hx.2.eventually (gt_mem_nhds hz),
    hy.1.eventually (lt_mem_nhds hz'),hy.2.eventually (lt_mem_nhds hz')] with
    j hx₁ hx₂ hy₁ hy₂
  intro l
  cases l
  · exact lt_trans hx₁ hy₁
  · exact lt_trans hx₂ hy₂

/-- The index after which a strict difference holds may depend on both fixed budgets. -/
theorem eventual_strict_gain (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1)
    {s v : ℕ} (hsv : s < v) :
    ∀ᶠ j in atTop, ∀ l : Loss,
      measureError l ω (h.P j) (h.Q j) (Sparse s) <
        measureError l ω (h.P j) (h.Q j) (Sparse v) ∧
      measureError l ω (h.P j) (h.Q j) (few (h.P j) s) <
        measureError l ω (h.P j) (h.Q j) (few (h.P j) v) := by
  have ha := h.ceiling_of_original hd
  have hh := Zsharp_strictMono hsv
  obtain ⟨ls,rs⟩ := (wide_inputs h).both_sparse s
  obtain ⟨lv,rv⟩ := (wide_inputs h).both_sparse v
  have h₁ := strict_risk_of_limits (fixed_max_limit ha (W_le_Zsharp _) ls)
    (fixed_max_limit ha (W_le_Zsharp _) lv) hh
  have h₂ := strict_risk_of_limits (fixed_max_limit ha (W_le_Zsharp _) rs)
    (fixed_max_limit ha (W_le_Zsharp _) rv) hh
  filter_upwards [h₁,h₂] with j hj hk
  exact fun l => ⟨hj l,hk l⟩

theorem prescribed_strict_gain (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1)
    (q : ℕ → ℕ) (hq : ∀ᶠ j in atTop, ¬ h.P j ∣ q j) :
    ∀ᶠ j in atTop, ∀ l : Loss,
      measureError l ω (h.P j) (h.Q j) (oneSite (q j)) <
        measureError l ω (h.P j) (h.Q j) (oneSite (h.P j)) := by
  have ha := h.ceiling_of_original hd
  obtain ⟨hp,hq'⟩ := prescribed_single h q hq
  exact strict_risk_of_limits (fixed_max_limit ha le_rfl hq')
    (fixed_max_limit ha (W_le_Zd _) hp) W_lt_Zd_one

end KAM.Supplement
