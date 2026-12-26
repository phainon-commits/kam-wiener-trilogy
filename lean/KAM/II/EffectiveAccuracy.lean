import KAM.II.EffectiveOutput
import KAM.II.EffectiveTrack
import KAM.II.EffectiveFeasible

/-! Uniform accuracy for the finite score, with the same threshold for every sparsity. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell Strip Filter
open Wiener (X)
variable {ω τ γ r s : ℝ}

def solver (ω τ r s : ℝ) (W : ℕ) := solve ω r s W (W^2) (W^2) (W^steps τ r s)

def answer (ω τ r s : ℝ) (N m W : ℕ) (t R : ℝ) :=
  output ω τ r s N m W (solver ω τ r s W) t R

theorem uniform_accuracy (htau : 0 ≤ τ) (hg : 0 < γ) (hs : 0 ≤ s) (r : ℝ) :
    ∃ E T : ℝ, 0 < E ∧ 0 < T ∧ T ≤ 1 ∧
      ∀ {ω : ℝ} (_a : Assumptions ω τ γ r s) {N m : ℕ} (w : Window ω N)
        {t R : ℝ}, 0 < t → t ≤ T → (r-s = 2*τ → R = rho ω (r-s) N) →
        ∀ {ok : X → Prop}, Matches N m ok →
          Precision ω r s N ok t (answer ω τ r s N m (w.W t) t R) E := by
  obtain ⟨B,hB,hbound⟩ := Newton.standard_bounds htau
  let C := B / γ
  have hc := div_pos hB hg
  obtain ⟨W₀,hW⟩ := eventually_atTop.1 (polynomial_plan htau hc hs r)
  let T := min 1 (min (small τ C r) (min Window.Wsmall
    (min (1/(4*(γ⁻¹)^2)) (1/((W₀:ℝ)+1)))))
  have he := Window.uniformCost_pos τ γ C r s
  have hf := factor_pos τ C hc hs
  have hk := small_pos τ hc r
  have hm := Window.Wsmall_pos
  refine ⟨accuracyCost τ γ C r s,T,?_,?_,min_le_left _ _,?_⟩
  · unfold accuracyCost gridError
    positivity
  · unfold T C
    positivity
  intro ω a N m w t R ht ht₀ hR ok ho
  obtain ⟨ht',hts,htw,htg,htq⟩ := (show t ≤ 1 ∧ t ≤ small τ C r ∧ t ≤ Window.Wsmall ∧
      t ≤ 1/(4*(γ⁻¹)^2) ∧ t ≤ 1/((W₀:ℝ)+1) by simpa only [T,le_min_iff] using ht₀)
  have h : Regime ω τ γ C r := ⟨htau,hg,a.divisor,hc,hbound hg a.divisor,a.regular⟩
  have hi : W₀ ≤ w.W t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (mul_le_mul_iff_left₀ ht).mp
    have hj := (le_div_iff₀ (by positivity : 0 < (W₀:ℝ)+1)).mp htq
    exact le_trans (by nlinarith [w.Q_ge, Nat.cast_nonneg (α:=ℝ) N] : (W₀:ℝ)*t ≤ w.Q)
      (w.W_mul ht)
  have hi' := (le_div_iff₀ (by positivity : 0 < 4*(γ⁻¹)^2)).mp htg
  exact output_precision a h w ht ht' hts htw (by rwa [mul_comm]) ho
    ((hW _ hi).accurate a h ht' hts) hR

end KAM.II.Effective
