import KAM.I.ShellRefine

/-! The one-correction bound with the total strip loss as parameter. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {ω τ γ C ρ σ e : ℝ} {F u : Strip.Seq}

def base (τ C : ℝ) := C * (1/7:ℝ)^(-τ)
def fine (a : ℝ) := 120 * (twoCost a)^2 * (1/7:ℝ)^(-a)

theorem total_scale (τ C : ℝ) (hs : 0 < σ) :
    (scale τ C (σ/7))^2 = (base τ C)^2 * σ^(-(2*τ)) := by
  rw [scale,base,show σ/7 = 1/7 * σ by ring,
    Real.mul_rpow (by norm_num) hs.le, ← mul_assoc, mul_pow, ← Real.rpow_mul_natCast hs.le]
  rw [show -τ*(↑(2:ℕ):ℝ) = -(2*τ) by push_cast;ring]

theorem total_slope (τ C : ℝ) (hs : 0 < σ) :
    (σ/7)⁻¹ * (scale τ C (σ/7))^2 = 7 * (base τ C)^2 * σ^(-(2*τ+1)) := by
  rw [total_scale τ C hs, neg_add,Real.rpow_add hs,Real.rpow_neg_one,inv_div]
  ring

theorem price_total {a b V t : ℝ} (hb : 0 ≤ b)
    (hv : 0 < V) (ht : 0 < t) (hs : 0 < σ) (he : 0 ≤ e) :
    120 * (Shell.price a b V t (σ/7))^2 * e ≤
      fine a * e * V * σ^(-a) * (1+(σ/t)^b) := by
  have h₁ : (σ/7/t)^b ≤ (σ/t)^b := Real.rpow_le_rpow
    (by positivity) (div_le_div_of_nonneg_right (by linarith) ht.le) hb
  rw [Shell.price_sq a b hv ht (by positivity),fine]
  calc
    _ = 120 * (twoCost a)^2 * (1/7:ℝ)^(-a) * e * V * σ^(-a) * (1+(σ/7/t)^b) := by
      rw [show (σ/7)^(-a) = (1/7:ℝ)^(-a) * σ^(-a) by
        rw [← Real.mul_rpow (by norm_num) hs.le,show 1/7*σ = σ/7 by ring]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) (by positivity)

theorem one_correction (hw : Irrational ω) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ρ σ e : ℝ} {F u : Strip.Seq}, 0 < σ → σ < ρ → ρ ≤ 1 →
      Force F → Approx ω ρ e F u → 280 * B * e * σ^(-(2*τ+1)) ≤ 1 →
      ∃ U, Trace ω (ρ-σ) (σ/7) F u U ∧ U 0 = 0 ∧ Mem (ρ-σ) U ∧ Mem (ρ-σ) (D U) ∧
        size (ρ-σ) (U-u) + σ * size (ρ-σ) (D U-D u) ≤ 960 * B * e * σ^(-(2*τ)) ∧
        (∀ z ∈ tube (ρ-σ), ‖Flux.defect (ω:ℂ) (eval F) (lift U) z‖ ≤
          112280 * B * e^2 * σ^(-(2*τ+1))) ∧
        (∀ a b V t : ℝ, 0 ≤ b → b ≤ a → 0 < V → 0 < t → TwoMajorant ω a b V t →
          size (ρ-σ) (U-u) ≤ fine a * e * V * σ^(-a) * (1+(σ/t)^b)) ∧
        (RealSeq F → RealSeq u → RealSeq U) := by
  obtain ⟨C,hc,hcost⟩ := standard_bounds hτ
  refine ⟨(base τ (C/γ))^2,by unfold base; positivity,?_⟩
  intro ρ σ e F u hs hρ hr hf h ht
  have hs' : 0 < σ/7 := by positivity
  have hδ : inputWidth (ρ-σ) (σ/7) = ρ := by rw [inputWidth_eq];ring
  have ha : Approx ω (inputWidth (ρ-σ) (σ/7)) e F u := by rwa [hδ]
  have hh := total_slope τ (C/γ) hs
  have hm : 40 * (scale τ (C/γ) (σ/7))^2 * e ≤ σ/7 := by
    have h₁ : (σ/7)⁻¹ * (40 * (scale τ (C/γ) (σ/7))^2 * e) ≤ 1 := by
      linear_combination ht + 40*e*hh
    rwa [inv_mul_eq_div,div_le_iff₀ hs',one_mul] at h₁
  have hpos := (sub_pos.mpr hρ).le
  obtain ⟨U,htr,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := scaled_step hτ hg hd (div_pos hc hg)
    (hcost hg hd) hf hpos hs' (hδ.trans_le hr) ha hm
  refine ⟨U,htr,h₀,h₁,h₂,?_,?_,?_,htr.real hpos hs' hf ha.mem ha.deriv⟩
  · refine (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ hs.le)).trans_eq ?_
    rw [total_scale τ (C/γ) hs]
    field_simp
    ring
  · intro z hz
    refine (h₆ z hz).trans_eq ?_
    linear_combination 16040*e^2*hh
  intro a b V t hb hab hv ht' hmajor
  have hpr := costs_of_single hs' (by linarith : 2*(σ/7)<ρ) hr
    (mul_pos (twoCost_pos (hb.trans hab)) (twoScale_pos a b hv ht' hs')).le
    (Shell.cost_two hw hmajor hb hab hv ht' hs')
  rw [hδ] at h₅
  have he := (norm_nonneg _).trans (h.error 0 (by simp;linarith))
  exact (h₅ _ hpr).trans (price_total hb hv ht' hs he)

end KAM.I.Newton
