import KAM.I.JetLower
import KAM.I.SharpFamily

/-! Uniform sharpness on the actual real polynomial, at an input
independent of the rotation. -/
noncomputable section
namespace KAM.I.Jet
open Strip Filter Topology
open Wiener (X indices)

variable {ω r s τ D : ℝ} {n : ℕ} {Q : X → X}

theorem low_cosine_test (r : ℝ) (hr : 0 ≤ r) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ unpack r x = pair 2 (1/2) 0 0 := by
  obtain ⟨x,hx,h⟩ := cosine hr (p := 1) (q := 1) one_pos le_rfl
  refine ⟨x,hx,?_⟩
  funext k
  simp [h,pair]

theorem cosine_polynomial (hQ : Extends ω r s (n+1) Q) (hw : Irrational ω)
    (hs : 0 ≤ s) {x : X} (hx : unpack r x = pair 2 (1/2) 0 0)
    (h₁ : chord ω 1 ≤ D) (h₂ : chord ω (↑(n+1:ℕ)) ≤ D) :
    ((D^2)⁻¹*(1/2))^(n+1) / (n.factorial:ℝ) ≤ ‖Q x‖ := by
  obtain ⟨_,_,he,_⟩ := formal_front ω (p := 2) (by decide) (T := indices 2)
    (by simp) (by simp) (by norm_num : (0:ℝ) ≤ 1/2) (le_refl 0) (Nat.lt_succ_self n)
  have hg (k : ℤ) (hk : k ≠ 0) (hb : chord ω k ≤ D) : (D^2)⁻¹ ≤ gap ω k := by
    have hp := chord_pos hw hk
    exact (inv_le_inv₀ (sq_pos_of_pos (hp.trans_le hb)) (sq_pos_of_pos hp)).mpr
      (pow_le_pow_left₀ hp.le hb 2)
  have h₁' := hg _ (by decide) h₁
  have h₂' := hg _ (by omega) h₂
  have hd := gap_nonneg ω 1
  have hd' := gap_nonneg ω (n+1)
  have hn : (1:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  have hx' : Supported (indices 2) (unpack r x) := by
    rw [hx]
    exact pair_supported (p := 2) (by decide) _ _ _
  have hb := unpack_bound (Q x) s (Nat.succ_pos n)
  rw [hQ 2 x hx',hx] at hb
  have hh := he.amplitude (by positivity)
  rw [Int.natCast_add,Int.natCast_one] at h₂'
  rw [show (↑n.succ:ℤ) = ↑n+1 by omega] at hb
  apply le_trans _ hb
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hn hs))
  refine le_trans ?_ hh
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi])))
  rw [pow_succ,mul_comm _ ((D^2)⁻¹*(1/2))]
  calc
    _ = (D^2)⁻¹ * (1/2 * (((D^2)⁻¹*(1/2))^n / (n.factorial:ℝ))) := by ring
    _ ≤ _ := by gcongr

theorem sharp_real (τ r : ℝ) (hτ : 1 ≤ τ) (hr : 0 ≤ r) (n : ℕ) :
    Tendsto (fun m : ℕ => gamma (nearZero m) τ) atTop (𝓝 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ m : ℕ, 0 < m →
      Irrational (nearZero m) ∧ 0 < gamma (nearZero m) τ ∧
      ∀ s : ℝ, 0 ≤ s → ∀ Q, Extends (nearZero m) r s (n+1) Q →
        c * ((gamma (nearZero m) τ)⁻¹)^(2*(n+1)) ≤ ‖Q x‖ := by
  let D := 8*Real.pi*(↑(n+1:ℕ):ℝ)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨x,hx,he⟩ := low_cosine_test r hr
  refine ⟨nearZero_small hτ,((D^2)⁻¹*(1/2))^(n+1)/(n.factorial:ℝ),by positivity,
    x,hx,fun m hm => ⟨nearZero_irrational hm,
      lt_of_lt_of_le (by positivity) (nearZero_gamma hm hτ).1,?_⟩⟩
  intro s hs Q hQ
  let g := gamma (nearZero m) τ
  have hq (q : ℕ) (hq : q ≤ n+1) : chord (nearZero m) q ≤ D*g := by
    apply (nearZero_upper m q hm).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (nearZero_gamma hm hτ).1 hd.le)
    apply le_trans (b := 4 * Real.pi * (↑(n+1:ℕ):ℝ) / m) (by gcongr)
    unfold D
    field_simp
    norm_num
  refine le_trans ?_ (cosine_polynomial hQ (nearZero_irrational hm) hs he
    (D := D*g) (by simpa using hq 1 (by omega)) (hq (n+1) le_rfl))
  change _ * (g⁻¹)^(2*(n+1)) ≤ _
  rw [pow_mul,div_mul_eq_mul_div,← mul_pow,← inv_pow,mul_pow D,mul_inv]
  exact le_of_eq (by ring)

end KAM.I.Jet
