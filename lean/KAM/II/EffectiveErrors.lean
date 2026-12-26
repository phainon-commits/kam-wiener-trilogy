import KAM.II.EffectiveTerminal

/-! Explicit score and risk errors. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell Recovery
open Wiener (X proj)

def estimate (N D m W : ℕ) (F : X → X) (t R : ℝ) := maximum N D m W F t R / t

def Precision (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t Λ E : ℝ) :=
  |Λ-actualLambda ω r s N ok t| ≤ E*t*rho ω (r-s) N ∧
    |actualJ ω r s N ok t-t*Λ| + |actualB ω r s N ok t-t*Λ| ≤ E*t^2*rho ω (r-s) N

variable {ω τ γ C r s t δ B M P : ℝ} {N D m W : ℕ} {ok : X → Prop} {F : X → X}

theorem terminal (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hD : 0 < D) (ho : Matches N m ok)
    (hf : Accurate (actual ω r s) F W t δ) (hδ : 0 ≤ δ)
    (hm : Stable (actual ω r s) W t M) (hM : 0 ≤ M)
    (b : ColumnBounds ω r s N ok t B) (hc : Discard ω r s N W t B)
    (hp : 0 ≤ P) (he : M*((10*N+4:ℝ)*t/D) + δ ≤ P*t^2*rho ω (r-s) N) :
    Precision ω r s N ok t (estimate N D m W F t (rho ω (r-s) N)) (4*B+2*P) := by
  have hz := (ho 0 (map_zero _)).mpr (sparse_zero _)
  obtain ⟨hl,hj,hu⟩ := b.recovery a h ht hs hz
  have h₁ := maximum_upper (D:=D) a h ht hs ho hf hδ b
  have h₂ := maximum_lower a h ht hs hD ho hf hδ hm hM b hc
  have h₃ : 0 ≤ M*((10*N+4:ℝ)*t/D) := by positivity
  have hr := a.rho_pos N
  have h₄ := mul_nonneg (mul_nonneg b.nonneg (sq_nonneg t)) hr.le
  have h₅ : 0 ≤ P*t^2*rho ω (r-s) N := by positivity
  unfold Precision estimate
  constructor
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ ht];linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ ht];linarith
  · rw [mul_div_cancel₀ _ ht.ne']
    apply le_trans (b := ((2*B+P)*t^2*rho ω (r-s) N) + ((2*B+P)*t^2*rho ω (r-s) N))
    · apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith
    · exact le_of_eq (by ring)

end KAM.II.Effective
