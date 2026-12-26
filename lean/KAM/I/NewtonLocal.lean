import KAM.I.FluxBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-! Local, complex version of the cancellation estimate on a convex domain. -/
namespace KAM.I.Newton
open KAM.I.Flux

variable {s : Set ℂ} {w b c : ℂ → ℂ} {x y d a : ℂ} {B C : ℝ}

theorem increment (hs : Convex ℝ s) (dw : ∀ z ∈ s, HasDerivAt w (b z) z)
    (hb : ∀ z ∈ s, ‖b z‖ ≤ B) (hx : x ∈ s) (hy : y ∈ s) :
    ‖w y - w x‖ ≤ B * ‖y-x‖ :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (dw z hz).hasDerivWithinAt) hb hx hy

theorem taylor (hs : Convex ℝ s) (dw : ∀ z ∈ s, HasDerivAt w (b z) z)
    (db : ∀ z ∈ s, HasDerivAt b (c z) z) (hc : ∀ z ∈ s, ‖c z‖ ≤ C)
    (hn : 0 ≤ C) (hx : x ∈ s) (hd : x+d ∈ s) (ha : ‖b x - a‖ ≤ B) :
    ‖rem w x d a‖ ≤ (C * ‖d‖ + B) * ‖d‖ := by
  let t := s ∩ Metric.closedBall x ‖d‖
  have ht : Convex ℝ t := hs.inter (convex_closedBall _ _)
  have h₁ : x ∈ t := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : x+d ∈ t := ⟨hd, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  let f := fun z => w z - a*z
  have hf (z) (hz : z ∈ t) : HasDerivAt f (b z - a) z := by
    have h := (dw z hz.1).sub ((hasDerivAt_id' z).const_mul a)
    rw [mul_one] at h
    exact h
  have hfb (z) (hz : z ∈ t) : ‖b z - a‖ ≤ C * ‖d‖ + B := by
    have hle : ‖z-x‖ ≤ ‖d‖ := by rw [← dist_eq_norm]; exact hz.2
    have hh := (increment hs db hc hx hz.1).trans (mul_le_mul_of_nonneg_left hle hn)
    have he := norm_add_le (b z - b x) (b x - a)
    rw [sub_add_sub_cancel] at he
    exact he.trans (add_le_add hh ha)
  have hh := increment ht hf hfb h₁ h₂
  rw [add_sub_cancel_left, show f (x+d) - f x = rem w x d a by unfold f rem; ring] at hh
  exact hh

theorem local_delta {φ : ℂ → ℂ} {q : ℂ} {D : ℝ}
    (hs : Convex ℝ s) (dw : ∀ z ∈ s, HasDerivAt w (b z) z)
    (hb : ∀ z ∈ s, ‖b z‖ ≤ 1/2)
    (hi : φ x - w (φ x) = x) (hi' : φ (x+q) - w (φ (x+q)) = x+q)
    (hx : φ x + q ∈ s) (hy : φ (x+q) ∈ s)
    (hD : ‖w (φ x + q) - w (φ x)‖ ≤ D) :
    ‖delta φ x q‖ ≤ 2 * D := by
  have he : delta φ x q = w (φ (x+q)) - w (φ x) := by
    unfold delta
    linear_combination hi' - hi
  have ht := norm_add_le (w (φ (x+q)) - w (φ x+q)) (w (φ x+q)-w (φ x))
  rw [sub_add_sub_cancel, ← he] at ht
  have h := increment hs dw hb hx hy
  change _ ≤ 1/2 * ‖delta φ x q‖ at h
  linarith

theorem cancellation_at {φ w h F a : ℂ → ℂ} {ω : ℂ}
    (h0 : φ x - w (φ x) = x) (hp : φ (x+ω) - w (φ (x+ω)) = x+ω)
    (hm : φ (x + -ω) - w (φ (x + -ω)) = x + -ω)
    (he : balance ω a w (φ x) = -defect ω F h (φ x)) (b : ℂ) :
    (1-b) * defect ω F (h ∘ φ) x =
      -b * defect ω F h (φ x) +
      a (φ x + ω) * rem w (φ x + ω) (delta φ x ω) b +
      a (φ x - ω) * rem w (φ x - ω) (delta φ x (-ω)) b +
      (1-b) * (rem h (φ x + ω) (delta φ x ω) (a (φ x + ω)) +
        rem h (φ x - ω) (delta φ x (-ω)) (a (φ x - ω))) := by
  unfold balance defect at he
  simp only [defect, Function.comp_apply, rem, delta, ← sub_eq_add_neg, add_sub_cancel]
  simp only [sub_eq_add_neg] at he ⊢
  linear_combination he + a (φ x + ω) * (hp - h0) + a (φ x + -ω) * (hm - h0)

theorem local_defect {φ h F p r : ℂ → ℂ} {ω : ℂ} {M N e D L : ℝ}
    (hs : Convex ℝ s)
    (dw : ∀ z ∈ s, HasDerivAt w (b z) z)
    (db : ∀ z ∈ s, HasDerivAt b (c z) z)
    (dh : ∀ z ∈ s, HasDerivAt h (p z) z)
    (dp : ∀ z ∈ s, HasDerivAt p (r z) z)
    (hb : ∀ z ∈ s, ‖b z‖ ≤ B) (hc : ∀ z ∈ s, ‖c z‖ ≤ C)
    (hB : B ≤ 1/2) (hp : ∀ z ∈ s, ‖p z‖ ≤ M) (hn : ∀ z ∈ s, ‖r z‖ ≤ N)
    (hx : φ x ∈ s) (hi : φ x - w (φ x) = x)
    (hf : balance ω p w (φ x) = -defect ω F h (φ x))
    (he : ‖defect ω F h (φ x)‖ ≤ e)
    (hshift : ∀ q, q = ω ∨ q = -ω →
      φ x + q ∈ s ∧ φ (x+q) ∈ s ∧ φ (x+q) - w (φ (x+q)) = x+q ∧
      ‖w (φ x + q)-w (φ x)‖ ≤ D ∧ ‖b (φ x + q)-b (φ x)‖ ≤ L) :
    ‖defect ω F (h ∘ φ) x‖ ≤
      2 * (B * e + 2 * M * ((C * (2*D) + L) * (2*D))) + 2 * (N * (2*D) * (2*D)) := by
  have hc₀ := (norm_nonneg _).trans (hc _ hx)
  have hn₀ := (norm_nonneg _).trans (hn _ hx)
  have aux (q) (hq : q = ω ∨ q = -ω) :
      ‖p (φ x+q)‖ ≤ M ∧
      ‖rem w (φ x+q) (delta φ x q) (b (φ x))‖ ≤ (C*(2*D)+L)*(2*D) ∧
      ‖rem h (φ x+q) (delta φ x q) (p (φ x+q))‖ ≤ N*(2*D)*(2*D) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hshift q hq
    have hδ := local_delta hs dw (fun z hz => (hb z hz).trans hB) hi h₃ h₁ h₂ h₄
    have hs' : φ x + q + delta φ x q ∈ s := by rw [delta, add_sub_cancel]; exact h₂
    have hd₀ := (norm_nonneg _).trans hδ
    have hl₀ := (norm_nonneg _).trans h₅
    refine ⟨hp _ h₁, (taylor hs dw db hc hc₀ h₁ hs' h₅).trans ?_, ?_⟩
    · exact mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left hδ hc₀) _)
        hδ (norm_nonneg _) (add_nonneg (mul_nonneg hc₀ hd₀) hl₀)
    have h₆ := taylor hs dh dp hn hn₀ h₁ hs'
      (a := p (φ x+q)) (B := 0) (by simp)
    rw [add_zero] at h₆
    exact h₆.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδ hn₀) hδ
      (norm_nonneg _) (mul_nonneg hn₀ hd₀))
  obtain ⟨hp₁,hp₂,hp₃⟩ := aux ω (.inl rfl)
  have hm := aux (-ω) (.inr rfl)
  simp only [← sub_eq_add_neg] at hm
  exact defect_bound (cancellation_at hi (hshift ω (.inl rfl)).2.2.1
    (hshift (-ω) (.inr rfl)).2.2.1 hf (b (φ x))) (hb _ hx) hB he hp₁
      hm.1 hp₂ hm.2.1 hp₃ hm.2.2

end KAM.I.Newton
