import KAM.I.StripRotation
import KAM.I.StripReciprocal

/-! A two-inversion estimate with an explicit analytic width loss. -/
noncomputable section
namespace KAM.I.Strip

theorem removeMean_eq {f : Seq} (h : f 0 = 0) : Coeff.removeMean f = f := by
  funext k
  by_cases hk : k = 0
  · simp [hk, Coeff.removeMean, h]
  · simp [hk, Coeff.removeMean]


theorem slope_reciprocal {ρ ω : ℝ} {d : Seq} (hp : 0 ≤ ρ) (hd : Mem ρ d)
    (hs : size ρ d ≤ 1/16) :
    let a := unit + d
    let A := conv a (translate ω a)
    Mem ρ A ∧ ∃ b, Mem ρ b ∧ size ρ b ≤ 2 ∧ conv A b = unit ∧ 1/2 ≤ ‖b 0‖ := by
  intro a A
  have hu := unit_mem ρ
  have ha := hu.add hd
  obtain ⟨hm, hn⟩ := hd.translate_bound ω
  have hp' : translate ω a = unit + translate ω d := by
    funext k
    by_cases h : k = 0
    · simp [a, h, translate, wave, mode]
    · simp [a, h, translate, unit, spike]
  let p := translate ω d + conv d (translate ω a)
  obtain ⟨hf, hf'⟩ := ha.1.translate_bound ω
  obtain ⟨hc, hc'⟩ := hd.product hf hp
  obtain ⟨hx, hx'⟩ := hm.add hc
  have hb : size ρ p ≤ 1/4 := by
    have hu' := ha.2
    rw [unit_size] at hu'
    have hh : size ρ (translate ω a) ≤ 2 := hf'.trans_le (hu'.trans (by linarith))
    have hq := mul_le_mul hs hh (size_nonneg _ _) (by norm_num)
    exact hx'.trans (by rw [hn]; linarith)
  have he : A = unit + p := by
    change conv (unit+d) (translate ω a) = _
    rw [add_conv (weight_pos ρ) (weight_add hp) hu.summable hd.summable hf.summable,
      show conv unit (translate ω a) = translate ω a from unit_conv _, hp']
    unfold p
    rw [hp', add_assoc]
  obtain ⟨b, h₁,h₂,h₃,_,h₄⟩ := reciprocal hp hx (hb.trans (by norm_num))
  rw [he]
  exact ⟨(hu.add hx).1,b,h₁,h₂,h₃, (show (1:ℝ)/2 ≤ 1 - 2 * size ρ p by linarith).trans h₄⟩

/-- Use an already estimated first solve, so that the initial size may
come from a supremum estimate. The second solve is on weighted sequences. -/
theorem flux_solve {ρ σ τ γ ω : ℝ} {A b g : Seq}
    (hp : 0 ≤ ρ) (hs : 0 < σ) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ)
    (hA : Mem (ρ+σ) A) (hb : Mem (ρ+σ) b)
    (hi : conv A b = unit) (h₁ : size (ρ+σ) b ≤ 2) (h₂ : 1/2 ≤ ‖b 0‖)
    (hm : Mem (ρ+σ+σ) g) (h₀ : g 0 = 0) :
    let K := rate τ σ / γ
    ∃ w, Mem ρ w ∧ size ρ w ≤ 10 * K * size (ρ+σ) (solveMinus ω g) ∧
      Mem (ρ+σ) (translate ω w - w) ∧
      size (ρ+σ) (translate ω w - w) ≤ 10 * size (ρ+σ) (solveMinus ω g) ∧
      w = solvePlus ω (translate ω w - w) ∧
      w = solvePlus ω (adjusted b (solveMinus ω g)) ∧
      let p := conv A (translate ω w - w)
      p - translate (-ω) p = g := by
  intro K
  have hk : 0 ≤ K := by unfold K rate; positivity
  have sm := hm.solve_minus hs hτ hg hd
  dsimp only at sm
  rw [add_sub_cancel_right, removeMean_eq h₀] at sm
  obtain ⟨hz, _, hz₀, _⟩ := sm
  obtain ⟨y, c, hy, hy', hyform, hy₀, ha⟩ :=
    obstruction (add_nonneg hp hs.le) hA hb hi h₁ h₂ hz
  have sp := hy.solve_plus hs hτ hg hd
  dsimp only at sp
  rw [add_sub_cancel_right, removeMean_eq hy₀] at sp
  obtain ⟨hw, hw', hw₀, _⟩ := sp
  have hyb := hy'
  refine ⟨solvePlus ω y, hw, hw'.trans ?_, ?_, ?_, ?_, congrArg (solvePlus ω) hyform, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hyb hk).trans_eq (by unfold K; ring)
  · rw [hw₀]
    exact hy
  · rw [hw₀]
    exact hyb
  · rw [hw₀]
  · dsimp only
    rw [hw₀, ha]
    refine Eq.trans ?_ hz₀
    funext k
    simp only [Pi.sub_apply, translate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk₀ : k = 0
    · simp [hk₀, wave, mode]
    · simp [unit, spike, hk₀]

end KAM.I.Strip
