import KAM.II.ArithmeticSparse
import KAM.II.ArithmeticBase
import KAM.II.PickResult

/-! A common radius, chosen before the rotation, the cutoff, and the observed filter. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

variable {ω τ γ C r s t U D : ℝ} {N : ℕ} {ok : X → Prop}

theorem arithmetic_common (hτ : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ t₀ C U D : ℝ, 0 < t₀ ∧ 0 < U ∧ 0 < D ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
      ∀ {t : ℝ}, 0 < t → t ≤ t₀ → ArithmeticRegime ω τ γ C r s t U D := by
  obtain ⟨C,_,hsmall,hreg⟩ := common_regime hτ hg r
  obtain ⟨η,U,D,hη,hU,hD,hp⟩ := pure_laws hτ hg hr hs
  have hv := Window.uniformCost_pos τ γ C r s
  have hh := Transfer.threshold_positive τ γ C r s
  let b := 1+|absorption τ γ C r s U D|
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min η (min 1 (min (Shell.small τ C r) (min (Transfer.threshold τ γ C r s)
    (min ((1/2) / Window.uniformCost τ γ C r s) ((1/2) / b))))),
    C,U,D,by positivity,hU,hD,?_⟩
  intro ω h t ht hu
  simp only [le_min_iff] at hu
  obtain ⟨hn,h1,hs',hh',hv',hb'⟩ := hu
  refine ⟨h,hreg h,ht,h1,hs',hh',(le_div_iff₀' hv).mp hv',hU,hD,?_,hp h ht hn⟩
  have ha : absorption τ γ C r s U D ≤ b :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right ha ht.le).trans ((le_div_iff₀' hb).mp hb')

def projectionCost (γ r s D : ℝ) := baseCost γ (r-s)*(2*singletonLower γ r s D)

theorem projectionCost_pos (γ r s : ℝ) (hd : 0 < D) :
    0 < projectionCost γ r s D := mul_pos (zero_lt_one.trans_le (baseCost_ge ..))
      (mul_pos zero_lt_two (zero_lt_one.trans_le (singletonLower_ge γ r s hd).1))

theorem ArithmeticRegime.base (a : ArithmeticRegime ω τ γ C r s t U D)
    (w : Window ω N) (ho : ∀ g, Sparse 1 g → ok g) :
    t*w.envelope (r-s) t (w.baseWeight r) ≤ projectionCost γ r s D*actualJ ω r s N ok t ∧
    w.envelope (r-s) t (w.baseWeight r) ≤ projectionCost γ r s D*w.projection r s ok t := by
  have hu := w.base_sparse a.data a.pos a.one
  have hc := zero_le_one.trans (baseCost_ge γ (r-s))
  have he := (a.lower_sparse w ho).2
  have hv := (w.envelope_pos a.data t _).trans_le he
  constructor
  · unfold projectionCost
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu a.pos.le).trans ?_
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (a.lower_family w ho) hc
  unfold projectionCost
  rw [mul_assoc,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (he.trans (le_mul_of_one_le_left hv.le (by norm_num))) hc)

theorem projection_base (hτ : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ProjectionBase τ γ r s := by
  obtain ⟨t₀,C,U,D,ht₀,_,hd,ha⟩ := arithmetic_common hτ hg hr hs
  exact ⟨t₀,_,ht₀,projectionCost_pos γ r s hd,fun {_} h {_} w {_} ht hu _ ho =>
    (ha h ht hu).base w ho⟩

theorem th_proj (hτ : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ProjectionConclusion τ γ r s :=
  th_proj_of_base hτ hg (projection_base hτ hg hr hs)

end KAM.II
