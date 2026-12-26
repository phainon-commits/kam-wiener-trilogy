import KAM.III.MomentJets

/-! Extra ordinary derivatives on a smaller strip for Taylor remainders. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

theorem Bound.derivative (h : Control d U ρ f a) (hu : 0 < U) (hs : 0 < σ) :
    Control d U (ρ-σ) (D f) (σ⁻¹*a) := by
  refine h.compare (scaled_pos hu) (by positivity) ?_
  intro k
  have hw := weight_pos (ρ-σ) k
  have hv := step_pos hu k
  rw [D,Coeff.diagonal_apply,norm_mul,scaled,scaled]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mode_loss hs k) (norm_nonneg _)) (by positivity)).trans_eq ?_
  have he : weight (ρ-σ) k * weight σ k = weight ρ k := by rw [← weight_split,sub_add_cancel]
  rw [← he]
  ring

theorem Bound.extra (h : Control d U ρ f a) (hu : 0 < U) (hs : 0 < σ) (n : ℕ)
    (hn : (n:ℝ)*σ ≤ ρ) (x : ℝ) :
    |evalJet f (d+n) x| ≤ σ⁻¹^n * ((2*Real.pi*U)^d*a) := by
  have hj := unstrip (h.fourier hu (le_refl d))
  have he := fourierJet_strip hs hj.1 n
  have eq : fourierJet (d+n) f = fourierJet n (fourierJet d f) := by
    funext k
    simp only [fourierJet,Coeff.diagonal_apply,pow_add]
    ring
  rw [evalJet,eq]
  exact (strip he.1 (he.2.trans (mul_le_mul_of_nonneg_left hj.2 (by positivity)))).value_le
    (sub_nonneg.mpr hn) x

end KAM.III.Moment
