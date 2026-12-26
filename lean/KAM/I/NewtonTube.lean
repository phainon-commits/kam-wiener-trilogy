import KAM.I.NewtonData
import KAM.I.NewtonLocal

/-! The common-width estimates controlling the error of the inverse update. -/
noncomputable section
namespace KAM.I.Newton
open Strip

def tube (ρ : ℝ) := {z : ℂ | |z.im| ≤ ρ}

theorem tube_convex (ρ : ℝ) : Convex ℝ (tube ρ) := by
  intro x hx y hy a b ha hb hab
  change |x.im| ≤ ρ at hx
  change |y.im| ≤ ρ at hy
  change |(a • x + b • y).im| ≤ ρ
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab, one_mul])

variable {ρ σ ω : ℝ} {u w : Strip.Seq}

theorem shift_tube {z : ℂ} (hz : z ∈ tube ρ) (q : ℝ) : z+q ∈ tube ρ := by
  simpa [tube] using hz

theorem translate_diff_flip (ω : ℝ) (w : Strip.Seq) :
    translate (-ω) w - w = -translate (-ω) (translate ω w - w) := by
  funext k
  have he : wave k (-ω : ℝ) * wave k (ω:ℂ) = 1 := by
    rw [← wave_translate]
    simp [wave]
  simp only [Pi.sub_apply, Pi.neg_apply, translate, mul_sub, ← mul_assoc, he, one_mul, neg_sub]

theorem shift_operator {Y : ℝ} (hy : Mem ρ (translate ω w - w))
    (hb : size ρ (translate ω w - w) ≤ Y) (q : ℝ) (hq : q = ω ∨ q = -ω) :
    Mem ρ (translate q w - w) ∧ size ρ (translate q w - w) ≤ Y := by
  rcases hq with rfl | rfl
  · exact ⟨hy,hb⟩
  · rw [translate_diff_flip]
    have ht := hy.translate_bound (-ω)
    exact ⟨ht.1.neg, (size_neg _ _).trans_le (ht.2.trans_le hb)⟩

theorem eval_shift_diff {Y : ℝ} (hs : 0 < σ) (hw : Mem (ρ+σ) w)
    (hy : Mem (ρ+σ) (translate ω w - w)) (hb : size (ρ+σ) (translate ω w - w) ≤ Y)
    {z : ℂ} (hz : z ∈ tube ρ) {q : ℂ} (hq : q = (ω:ℂ) ∨ q = -(ω:ℂ)) :
    ‖eval w (z+q) - eval w z‖ ≤ Y ∧
    ‖eval (D w) (z+q) - eval (D w) z‖ ≤ σ⁻¹ * Y := by
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℝ, (t = ω ∨ t = -ω) ∧ q = (t:ℂ) := by
    rcases hq with rfl | rfl
    · exact ⟨ω,.inl rfl,rfl⟩
    · exact ⟨-ω,.inr rfl,(Complex.ofReal_neg _).symm⟩
  obtain ⟨hm,hn⟩ := shift_operator hy hb t ht
  have hz' : |z.im| ≤ ρ+σ := (show |z.im| ≤ ρ from hz).trans (le_add_of_nonneg_right hs.le)
  have hd := (hw.derivative hs).1
  have ht := hm.derivative hs
  rw [add_sub_cancel_right] at hd ht
  change Mem ρ (D w) at hd
  have he : Coeff.diagonal mode (translate t w - w) = translate t (D w) - D w := by
    rw [map_sub, ← D_translate]
  rw [he] at ht
  have h₁ := hm.eval_bound hz'
  have h₂ := ht.1.eval_bound (show |z.im| ≤ ρ from hz)
  rw [(hw.translate_bound t).1.eval_sub hw hz', eval_translate] at h₁
  rw [(hd.translate_bound t).1.eval_sub hd hz, eval_translate] at h₂
  exact ⟨h₁.trans hn,h₂.trans (ht.2.trans (mul_le_mul_of_nonneg_left hn (by positivity)))⟩

end KAM.I.Newton
