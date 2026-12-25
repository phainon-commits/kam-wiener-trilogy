import KAM.I.StripEval
import KAM.I.StripInverse

/-! The two Fourier inversions for a real translation. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ σ τ γ ω : ℝ} {f : Seq}

def translate (ω : ℝ) (f : Seq) (k : ℤ) : ℂ := wave k ω * f k

theorem wave_real (ω : ℝ) (k : ℤ) : ‖wave k ω‖ = 1 := by
  rw [wave, mode, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem Mem.translate_bound (hf : Mem ρ f) (ω : ℝ) :
    Mem ρ (translate ω f) ∧ size ρ (translate ω f) = size ρ f := by
  have he : mass ρ (translate ω f) = mass ρ f := by
    funext k
    simp only [mass, translate, norm_mul, wave_real, one_mul]
  unfold Mem size
  rw [he]
  exact ⟨hf, rfl⟩

theorem eval_translate (ω : ℝ) (f : Seq) (z : ℂ) :
    eval (translate ω f) z = eval f (z+ω) := by
  apply tsum_congr
  intro k
  rw [translate, wave_translate]
  ring

def symbol (ω : ℝ) (k : ℤ) := wave k ω - 1

def dioph (ω τ γ : ℝ) := ∀ k ≠ 0, γ ≤ ‖symbol ω k‖ * |(k:ℝ)| ^ τ

theorem symbol_flip (ω : ℝ) (k : ℤ) : ‖symbol (-ω) k‖ = ‖symbol ω k‖ := by
  have he : wave k (-ω : ℝ) * wave k (ω:ℂ) = 1 := by
    rw [← wave_translate]
    simp [wave]
  rw [← mul_one ‖symbol (-ω) k‖, ← wave_real ω k, ← norm_mul, symbol, sub_mul, he,
    one_mul, norm_sub_rev, symbol]

theorem dioph.neg (hd : dioph ω τ γ) : dioph (-ω) τ γ := by
  intro k hk
  rw [symbol_flip]
  exact hd k hk

def solvePlus (ω : ℝ) (f : Seq) := Coeff.invertOffZero (symbol ω) f

def solveMinus (ω : ℝ) (f : Seq) := -solvePlus (-ω) f

theorem Mem.solve_plus (hf : Mem ρ f) (hs : 0 < σ) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ) :
    let v := solvePlus ω f
    Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ rate τ σ / γ * size ρ f ∧
      translate ω v - v = Coeff.removeMean f ∧ v 0 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.diophantine (m := symbol ω) hs hτ hg hd
  refine ⟨h₁,h₂,?_,h₄⟩
  rw [← h₃]
  funext k
  simp only [Pi.sub_apply, translate, solvePlus, Coeff.diagonal_apply, symbol, sub_mul, one_mul]

theorem Mem.solve_minus (hf : Mem ρ f) (hs : 0 < σ) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ) :
    let v := solveMinus ω f
    Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ rate τ σ / γ * size ρ f ∧
      v - translate (-ω) v = Coeff.removeMean f ∧ v 0 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.solve_plus hs hτ hg hd.neg
  obtain ⟨hn, hm⟩ := h₁.scale (-1)
  rw [neg_one_smul] at hn hm
  rw [norm_neg, norm_one, one_mul] at hm
  refine ⟨hn, hm.trans_le h₂, ?_, by simp [solveMinus, h₄]⟩
  rw [← h₃]
  funext k
  simp only [Pi.sub_apply, solveMinus, Pi.neg_apply, translate]
  ring

end KAM.I.Strip
