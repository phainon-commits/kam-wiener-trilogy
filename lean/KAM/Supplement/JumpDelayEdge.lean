import KAM.Supplement.JumpInputs

/-! The counting threshold and growing budgets when the delayed row may dominate. -/
noncomputable section
namespace KAM.Supplement.JumpInputs

open KAM.III.Profile Filter Topology

variable {ω : ℝ} {p q : ℕ → ℕ} {a : ℕ → ℝ}

/-- A target strictly below the delayed row by one uniform margin is hit with zero budget. -/
theorem nu_eq_zero_of_delay_margin (h : JumpInputs ω p q a) {z δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ᶠ j in atTop, z+δ ≤ a j) :
    ∀ᶠ j in atTop, ∀ (m : ℕ) (l : Loss) (b : CountRange),
      nu l b ω (p j) (q j) m z = 0 := by
  have hgain : ∀ᶠ j in atTop, ∀ (m : ℕ) (l : Loss) (b : CountRange),
      z ≤ countedError l b ω (p j) (q j) m 0 := by
    by_cases hz : z < W
    · filter_upwards [h.lower, h.flat (fun _ G => G = 0) (fun _ => rfl) z hz] with j hl hj
      intro m l b
      have h0 := counted_zero b (p j) m 0
      exact (hl _ _ h0 (hj.mono fun G hG => hG.symm ▸ h0)).bound l
    · filter_upwards [h.lower, h.delayed δ hδ, ha] with j hl hj ha'
      intro m l b
      have h0 := counted_zero b (p j) m 0
      have hW : W < a j := lt_of_le_of_lt (le_of_not_gt hz) (by linarith only [ha', hδ])
      have hb := (hl _ _ h0 (hj hW _ h0)).bound l
      exact (le_sub_iff_add_le.mpr ha').trans hb
  filter_upwards [hgain] with j hj
  intro m l b
  change countMin (countedError l b ω (p j) (q j) m) z = ((0 : ℕ) : WithTop ℕ)
  exact countMin_spec.mpr ⟨hj m l b, fun k hk => (Nat.not_lt_zero k hk).elim⟩

/-- Both count ranges attain the moving leading term on the two distinguished bands. -/
theorem superlog_max (h : JumpInputs ω p q a) {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (n j:ℝ)/Real.log (p j)) atTop atTop) (b : CountRange) :
    asymptoticRisk ω p q (fun j => counted b (p j) (p j-1) (n j))
      (fun j => max (Zd 1) (a j)) ∧
    asymptoticRisk ω p q (fun j => counted b (p j) (cut (p j)) (n j))
      (fun j => max K (a j)) := by
  have h₁ := W_le_Zd 1
  have h₂ := h₁.trans (Zd_le_K _)
  exact ⟨recover_max h.transfer h.lower h.delayed h₁ (fun _ => counted_zero ..)
    (first_counted_caps b n h.top h.bands)
    (growing_tests (m:=fun j => p j-1) b h.top h.shift hn (by decide : 0 < 1)
      (fun _ hc => first_offset h.top hc)),
    recover_max h.transfer h.lower h.delayed h₂ (fun _ => counted_zero ..)
      (h.full _) (growing_last_tests b h.top h.shift hn)⟩

end KAM.Supplement.JumpInputs
