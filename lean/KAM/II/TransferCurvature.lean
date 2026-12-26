import KAM.II.TransferSource
import KAM.II.CurvatureMajorant

/-! Curvature of a general observed trigonometric polynomial. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

def derivativeCost (τ γ r s : ℝ) (n : ℕ) :=
  256^n * bandCost r s * Window.curvatureCost τ γ r s

theorem derivativeCost_nn (τ γ r s : ℝ) (n : ℕ) : 0 ≤ derivativeCost τ γ r s n := by
  unfold derivativeCost bandCost
  have h := Window.curvatureCost_pos τ γ r s
  positivity

theorem curvature (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hr : w.InRange (r-s) L) (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (hp : proj N f = f) :
    let u := axis ω r s f
    (Mem (thin L) (second u) ∧
      size (thin L) (second u) ≤ derivativeCost τ γ r s 2 * t * w.curvature r) ∧
    (Mem (thin L) (third u) ∧
      size (thin L) (third u) ≤ derivativeCost τ γ r s 3 * t * (w.P:ℝ)^2) := by
  have h₂ := prefix_moment a h hr.high (hf.trans ht) hp second 2
    (fun hj hv => (increment_moments hj hv).1)
    (B := Window.curvatureCost τ γ r s * w.curvature r) (by
      intro j hj hj'
      obtain ⟨M,hM,hB,h₂,_⟩ := w.curvatureMajorant a hr hj hj'
      exact ⟨M,hM,hB,by norm_num; exact h₂⟩)
  have h₃ := prefix_moment a h hr.high (hf.trans ht) hp third 3
    (fun hj hv => (increment_moments hj hv).2)
    (B := Window.curvatureCost τ γ r s * (w.P:ℝ)^2) (by
      intro j hj hj'
      obtain ⟨M,hM,hB,_,h₃⟩ := w.curvatureMajorant a hr hj hj'
      exact ⟨M,hM,hB,by norm_num; exact h₃⟩)
  have hv := w.curvature_pos a.irr r
  have hw := Window.curvatureCost_pos τ γ r s
  have hb : 0 ≤ bandCost r s := by unfold bandCost; positivity
  refine ⟨⟨h₂.1,h₂.2.trans ?_⟩,⟨h₃.1,h₃.2.trans ?_⟩⟩
  · unfold derivativeCost
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
    ring
  · unfold derivativeCost
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
    ring

def slopeCost (τ γ C r s : ℝ) := 2*Shell.K τ C r + 2*derivativeCost τ γ r s 3

theorem slopeCost_pos (h : Shell.Regime ω τ γ C r) (s : ℝ) : 0 < slopeCost τ γ C r s := by
  have hg := Shell.K_pos τ h.positive r
  have hc := derivativeCost_nn τ γ r s 3
  unfold slopeCost
  positivity

theorem slope_total (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hr : w.InRange (r-s) L) (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (hp : proj N f = f) :
    Total (thin L) w.P (slopeCost τ γ C r s * t) (D (axis ω r s f)) := by
  have h₀ : 0 < L := Nat.zero_lt_of_lt hr.high
  have he : proj L f = f :=
    (congrArg (proj L) hp.symm).trans ((proj_embed hr.high.le f).trans hp)
  obtain ⟨hu,hv⟩ := finite_prefix h a.irr a.out h₀ (hf.trans ht) he
  have hw : thin L ≤ (1/32:ℝ)/L := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨h₁,h₂⟩ := hu.deriv.restrict hw
  have h₃ := (h₂.trans hv).trans (mul_le_mul_of_nonneg_left hf (Shell.K_pos τ h.positive r).le)
  have hd := (curvature a h hr hf ht hp).2
  have hp' : 0 < (w.P:ℝ) := by exact_mod_cast w.u.hq
  apply (from_second h₁ hd.1 _).mono
  unfold slopeCost
  change 2*size _ _ + 2/(w.P:ℝ)^2 * size (thin L) (third (axis ω r s f)) ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    (mul_le_mul_of_nonneg_left hd.2 (by positivity))).trans_eq ?_
  field_simp

end Transfer
end KAM.II
