import KAM.II.EffectiveErrors
import KAM.II.EffectivePowers
import KAM.II.EffectiveLipschitz

/-! The dimension-free polynomial accuracy required at each finite input. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell
open Wiener (X)

variable {ω τ γ C r s t B : ℝ} {N m : ℕ} {ok : X → Prop} {F : X → X}

def gridError (τ C s B : ℝ) := 4*B + 2*((14*factor τ C s + 1)*4)

theorem evaluate (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r) (w : Window ω N)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : t ≤ small τ C r) (ho : Matches N m ok)
    (b : ColumnBounds ω r s N ok t B) (hc : Discard ω r s N (w.W t) t B)
    (hf : Accurate (actual ω r s) F (w.W t) t (((w.W t):ℝ)^prec r s)⁻¹) :
    Precision ω r s N ok t
      (estimate N ((w.W t)^mesh τ r s) m (w.W t) F t (rho ω (r-s) N)) (gridError τ C s B) := by
  have hp := w.W_pos t
  have hw : 0 < w.W t := by exact_mod_cast hp
  have hM := factor_pos τ C h.positive a.out
  apply terminal a h ht hs (by positivity) ho hf (by positivity)
    (stable a h hs hw) (by positivity) b hc (by positivity)
  have he := mesh_error τ r s (Nat.one_le_cast.mpr hw) (w.W_N ht ht') ht ht' hM.le
  refine (add_le_add he le_rfl).trans ?_
  rw [← add_one_mul]
  exact (mul_le_mul_of_nonneg_left (tolerance a w ht ht') (by positivity)).trans_eq (by ring)

end KAM.II.Effective
