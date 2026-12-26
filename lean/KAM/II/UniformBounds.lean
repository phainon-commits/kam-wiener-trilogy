import KAM.II.UniformFar
import KAM.II.ActualRecovery

/-! Uniform choice of the comparison constant. -/
noncomputable section
namespace KAM.II.Window
open KAM.I
open Wiener (X proj)
variable {ω τ γ C r s t : ℝ} {N : ℕ} {g : X}

def singleCost (τ γ r s : ℝ) := comparisonCost r s γ (lowFactor τ γ r s+1)

def nearCost (τ γ r s : ℝ) :=
  comparisonCost r s γ (lowFactor τ γ r s + 2*lowFactor τ γ r s)

def uniformCost (τ γ C r s : ℝ) :=
  1+|singleCost τ γ r s|+|nearCost τ γ r s|+|farCost τ γ C r s|

theorem uniformCost_pos (τ γ C r s : ℝ) : 0 < uniformCost τ γ C r s := by
  unfold uniformCost
  positivity

theorem pay {B : ℝ} (h : Assumptions ω τ γ r s) (ht : 0 < t)
    (hb : B ≤ uniformCost τ γ C r s) :
    B*t*rho ω (r-s) N ≤ uniformCost τ γ C r s*t*rho ω (r-s) N :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ht.le) (h.rho_pos N).le

theorem far_le (τ γ C r s : ℝ) : farCost τ γ C r s ≤ uniformCost τ γ C r s := by
  exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

theorem observed_embed (hp : proj N g = g) (i : Hidden N) : proj i.L g = g :=
  (congrArg (proj i.L) hp.symm).trans ((proj_embed i.high.le g).trans hp)

variable (w : Window ω N)

include w in
theorem columnBounds (h : Assumptions ω τ γ r s) (a : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) (ok : X → Prop) :
    ColumnBounds ω r s N ok t (uniformCost τ γ C r s) := by
  refine ⟨(uniformCost_pos ..).le,?_,?_⟩
  · intro g hg i y hy
    have he : singleCost τ γ r s ≤ uniformCost τ γ C r s := by
      unfold uniformCost
      linarith only [le_abs_self (singleCost τ γ r s), abs_nonneg (nearCost τ γ r s),
        abs_nonneg (farCost τ γ C r s)]
    exact (w.single_column h a i.high (observed_embed hg.2.2 i) i.unit hs hy).trans (pay h ht he)
  intro i x hx hp _
  rcases le_total (i.L:ℝ) (2*w.cutoff (r-s)) with hi|hi
  · have he : nearCost τ γ r s ≤ uniformCost τ γ C r s := by
      unfold uniformCost
      linarith only [le_abs_self (nearCost τ γ r s), abs_nonneg (singleCost τ γ r s),
        abs_nonneg (farCost τ γ C r s)]
    have hu := (w.near_column h a i.high hp i.unit hs hx zero_le_two hi).trans (pay h ht he)
    apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hu)
  exact ((show w.Far (r-s) i.L from hi).compare h a ht hs i.high.le hx hp i.unit).trans
    (add_le_add le_rfl (pay h ht (far_le ..)))

end KAM.II.Window
