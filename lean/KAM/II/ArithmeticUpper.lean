import KAM.II.SingletonLower

/-! The same upper argument applies to any controlled residue mass.
The flat input also handles the case of no observed frequencies. -/
noncomputable section
namespace KAM.II.ArithmeticRegime
open I I.Strip Transfer
open Wiener (X proj)

variable {ω τ γ C r s t U D W B : ℝ} {N q : ℕ} {g : X} {ok : X → Prop}
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem each (i : Hidden N) (hg : Recovery.observed (proj N) ok t g)
    (hb : 0 < B) (hw : 0 ≤ W) (hd : w.InRange (r-s) i.L →
      ResidueBound w.P (transported ω r s i.L g) (B*(1+Real.sqrt (t*i.L*W)/w.P))) :
    ‖Hidden.v ω r s g i‖ ≤ arithmeticUpper τ γ r s B * w.envelope (r-s) t W := by
  have he := w.envelope_pos a.data t W
  have hρ := w.rho_envelope (r-s) t W
  have hx := a.data.rho_pos N
  have hL : (N:ℝ)+1 ≤ i.L := by exact_mod_cast i.high
  obtain ⟨_,h₁,h₂⟩ := arithmeticUpper_ge τ γ r s hb
  by_cases hr : w.InRange (r-s) i.L
  · have hm := (w.transfer a.data a.regime hr hg.1 a.small a.threshold hg.2.2
      (hd hr)).coarse i.z i.unit
    have hcost := gainCost_pos (r-s)
    have hG := (w.gain_any a.data hL).trans (mul_le_mul_of_nonneg_left hρ hcost.le)
    have hM := w.envelope_any a.data hL a.pos.le hw
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ he.le)
    apply coarse_gain (factor_positive ..).le hG _ hm
    rw [mul_left_comm,mul_add,mul_one,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add hG hM) hb.le
  have hc := w.weighted_each a.data a.regime i.pos (hg.1.trans a.small)
    (Window.observed_embed hg.2.2 i) i.unit
  rw [mul_assoc] at hc
  have hu := (w.outside a.data i.high hr).1
  have hh := w.budget_pos a.data (show 0 < (i.L:ℝ) by exact_mod_cast i.pos)
  apply hc.trans
  apply (mul_le_mul (le_abs_self _) hu (by positivity) (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul ((comparison_each ..).trans h₁) hρ hx.le
    ((comparison_pos τ γ r s).le.trans h₁)

theorem lambda_all (ho : ok 0) :
    actualLambda ω r s N ok t ≤ arithmeticUpper τ γ r s (largestFactor τ γ r s) *
      w.envelope (r-s) t (w.curvature r) := by
  apply a.cap_tests ho
  intro g hg i
  exact a.each w i hg (largestFactor_pos ..) (w.curvature_pos a.data.irr r).le
    (fun hr => largest a.data a.regime hr hg.1 a.small hg.2.2)

theorem each_one (i : Hidden N) (hg : Recovery.observed (proj N) ok t g)
    (hq : 0 < q) (hf : OneMode q g) :
    ‖Hidden.v ω r s g i‖ ≤ arithmeticUpper τ γ r s U *
      w.envelope (r-s) t (singletonWeight ω r w.P q) := by
  apply a.each w i hg a.up (singletonWeight_nn ..)
  intro _
  rw [← amplitude_eq]
  exact a.pure.upper hq w.u.hq hf hg.1

theorem lambda_one (hq : 0 < q) :
    actualLambda ω r s N (OneMode q) t ≤ arithmeticUpper τ γ r s U *
      w.envelope (r-s) t (singletonWeight ω r w.P q) := by
  apply a.cap_tests (oneMode_zero q)
  exact fun _ hg i => a.each_one w i hg hq hg.2.1

end KAM.II.ArithmeticRegime
