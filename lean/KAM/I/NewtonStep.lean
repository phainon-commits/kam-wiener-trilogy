import KAM.I.NewtonFlux
import KAM.I.NewtonUpdate

/-! The analytic correction in terms of a bound on one difference inverse. -/
noncomputable section
namespace KAM.I.Newton
open Strip

/-- Input norm for a difference inverse. There is no control required on the boundary. -/
def SupBound (ρ M : ℝ) (f : Strip.Seq) : Prop :=
  ∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M

/-- Constants for the two linear inversions at the widths in use. -/
structure Costs (ω ρ σ J : ℝ) : Prop where
  nonneg : 0 ≤ J
  first : ∀ {f : Strip.Seq} {M : ℝ}, Mem ρ f → SupBound ρ M f →
    size (ρ-σ) (solveMinus ω f) ≤ J * M
  second : ∀ {f : Strip.Seq}, Mem (ρ-σ) f →
    size (ρ-σ-σ) (solvePlus ω f) ≤ J * size (ρ-σ) f

/-- The entire force is represented on every finite strip. The proof only uses
boundedness of the error and smallness of the slope in Wiener norm. -/
structure Approx (ω ρ e : ℝ) (F u : Strip.Seq) : Prop where
  normalized : u 0 = 0
  mem : Mem ρ u
  deriv : Mem ρ (D u)
  small : size ρ (D u) ≤ 1/16
  error : ∀ z : ℂ, |z.im| < ρ → ‖Flux.defect (ω:ℂ) (eval F) (lift u) z‖ ≤ e

variable {r σ τ γ ω e J ρ : ℝ} {F u : Strip.Seq}

theorem Approx.source_bound (h : Approx ω ρ e F u) (hF : Force F) :
    SupBound ρ (2*e) (source ω F u) := by
  intro z hz
  have h₁ := ((unit_mem ρ).add h.deriv).2
  rw [unit_size] at h₁
  have h₂ : ‖eval (slope u) z‖ ≤ 2 :=
    ((mem_slope h.deriv).eval_bound hz.le).trans (h₁.trans (by linarith [h.small]))
  rw [eval_source h.mem h.deriv hF ω hz.le, norm_neg, norm_mul]
  exact mul_le_mul h₂ (h.error z hz) (norm_nonneg _) (by norm_num)

def inputWidth (r σ : ℝ) := Width r σ+σ+σ+σ+σ

theorem inputWidth_eq (r σ : ℝ) : inputWidth r σ = r + 7 * σ := by
  unfold inputWidth Width
  ring

def Trace (ω r σ : ℝ) (F u U : Strip.Seq) : Prop :=
  ∃ w, FluxData ω (Width r σ+σ+σ+σ) F u w ∧ InverseData r σ u w U

/-- One and the same correction satisfies every additional two-inverse
bound available for these widths. -/
theorem step (hr : 0 ≤ r) (hs : 0 < σ) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ) (hF : Force F) (h : Approx ω (inputWidth r σ) e F u)
    (hJ : Costs ω (inputWidth r σ) σ J)
    (hsmall : 40 * J^2 * e ≤ σ) :
    ∃ U, Trace ω r σ F u U ∧ U 0 = 0 ∧ Mem r U ∧ Mem r (D U) ∧
      (∀ V, Costs ω (inputWidth r σ) σ V →
        size r (U-u) ≤ 120 * V^2 * e ∧
        size r (D U - D u) ≤ σ⁻¹ * (120 * V^2 * e)) ∧
      ∀ z ∈ tube r, ‖Flux.defect (ω:ℂ) (eval F) (lift U) z‖ ≤
        16040 * σ⁻¹ * J^2 * e^2 := by
  let R := Width r σ+σ+σ
  have hp : 0 ≤ R := by unfold R Width; linarith
  have hi : 0 ≤ inputWidth r σ := by rw [inputWidth_eq]; linarith
  have hs' : R ≤ inputWidth r σ := by change R ≤ R+σ+σ; linarith
  have ht : Width r σ ≤ R := by unfold R; linarith
  obtain ⟨w, hw, _, hy, hy', hw₀, hflux, hbal⟩ :=
    solve_balance hp hs hτ hg hd hF h.mem h.deriv h.small
  have hyb (V : ℝ) (hV : Costs ω (inputWidth r σ) σ V) :
      size (R+σ) (translate ω w-w) ≤ 20 * V * e := by
    have h₁ := hV.first (mem_source hi h.mem h.deriv hF ω) (h.source_bound hF)
    change size (R+σ+σ-σ) _ ≤ _ at h₁
    rw [add_sub_cancel_right] at h₁
    exact hy'.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 10)).trans_eq
      (by ring))
  have hwb (V : ℝ) (hV : Costs ω (inputWidth r σ) σ V) :
      size R w ≤ 20 * V^2 * e := by
    have h₁ : Mem (inputWidth r σ-σ) (translate ω w-w) := by
      change Mem (R+σ+σ-σ) _
      rw [add_sub_cancel_right]
      exact hy
    have h₂ := hV.second h₁
    change size (R+σ+σ-σ-σ) _ ≤ V * size (R+σ+σ-σ) _ at h₂
    rw [add_sub_cancel_right, add_sub_cancel_right, ← hw₀] at h₂
    exact h₂.trans ((mul_le_mul_of_nonneg_left (hyb V hV) hV.nonneg).trans_eq (by ring))
  have hδ : σ⁻¹ * (20 * J^2 * e) ≤ 1/2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hs]; linarith
  have h₁ := hy.restrict (le_add_of_nonneg_right hs.le)
  have h₂ := h.deriv.restrict hs'
  obtain ⟨U, hinv, hU, hU₁, hU₂, hU₃, hU₄, hU₅⟩ :=
    correction hr hs (h.mem.restrict hs').1 h₂.1 h.normalized
      (h₂.2.trans (h.small.trans (by norm_num))) hw (hwb J hJ) hδ h₁.1
      (h₁.2.trans (hyb J hJ)) (fun z hz => hbal z ((show |z.im| ≤ _ from hz).trans ht))
      (fun z hz => h.error z ((show |z.im| ≤ Width r σ from hz).trans_lt
        (by unfold inputWidth; linarith)))
  refine ⟨U,⟨w,hflux,hinv⟩,hU,hU₁,hU₂,?_,?_⟩
  · intro V hV
    have hh : 6 * size R w ≤ 120 * V^2 * e := by linarith [hwb V hV]
    exact ⟨hU₃.trans hh, hU₄.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩
  · intro z hz
    exact (hU₅ z hz).trans_eq (by ring)

end KAM.I.Newton
