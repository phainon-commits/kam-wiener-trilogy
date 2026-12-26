import KAM.II.SingletonTest

/-! Uniform lower bounds also hold for any larger observation
class containing zero and the selected half-radius input. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

variable {ω τ γ C r s t U D : ℝ} {N q : ℕ} {ok : X → Prop}

theorem singletonWeight_nn (ω r : ℝ) (P q : ℕ) : 0 ≤ singletonWeight ω r P q := by
  unfold singletonWeight K
  positivity

theorem Window.single_eq (w : Window ω N) (A r t : ℝ) (q : ℕ) :
    w.envelope A t (singletonWeight ω r w.P q) =
      max (rho ω A N) (gain A w.P w.Q ((N:ℝ)+1)*amplitude ω r t w.P q ((N:ℝ)+1)) := by
  rw [Window.envelope,amplitude_eq,mul_div_assoc]

namespace ArithmeticRegime
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem single_test (ho : ok 0) (hq : 0 < q) (hn : q ≤ N) (hf : ok (halfInput t q)) :
    w.envelope (r-s) t (singletonWeight ω r w.P q)
      ≤ singletonLower γ r s D*actualLambda ω r s N ok t ∧
    w.envelope (r-s) t (singletonWeight ω r w.P q)
      ≤ singletonLower γ r s D*w.projection r s ok t := by
  obtain ⟨h1,h2,h3,h4⟩ := singletonLower_ge γ r s a.pick
  have ha := a.baseline w ho
  have hb := w.rho_projection a.data a.regime a.pos a.small ok
  have hy := (a.data.rho_pos N).trans_le ha
  have hz := (a.data.rho_pos N).trans_le hb
  rw [w.single_eq]
  have h₁ := ha.trans (le_mul_of_one_le_left hy.le h1)
  have h₂ := hb.trans (le_mul_of_one_le_left hz.le h1)
  by_cases he : w.Eligible (r-s) q
  · obtain ⟨hx,ht⟩ := a.selected w ho hq hn hf he
    exact ⟨max_le h₁ (hx.trans (mul_le_mul_of_nonneg_right h4 hy.le)),
      max_le h₂ (ht.trans (mul_le_mul_of_nonneg_right h3 hz.le))⟩
  have hh := w.ineligible a.data hq a.pos a.one he
  have hf₁ := zero_le_one.trans h1
  exact ⟨max_le h₁ (hh.trans (mul_le_mul h2 ha (a.data.rho_pos N).le hf₁)),
    max_le h₂ (hh.trans (mul_le_mul h2 hb (a.data.rho_pos N).le hf₁))⟩

theorem single_lower (ho : ok 0) (hq : 0 < q) (hn : q ≤ N) (hf : ok (halfInput t q)) :
    t*w.envelope (r-s) t (singletonWeight ω r w.P q)
      ≤ 2*singletonLower γ r s D*actualJ ω r s N ok t := by
  have hx := (a.single_test w ho hq hn hf).1
  have hy := (a.costs w ho).1
  have hh := zero_le_one.trans (singletonLower_ge γ r s a.pick).1
  linarith only [mul_le_mul_of_nonneg_left hx a.pos.le,mul_le_mul_of_nonneg_left hy hh]

end ArithmeticRegime
end KAM.II
