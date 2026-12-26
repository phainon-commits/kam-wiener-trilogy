import KAM.II.UniformLimit
import KAM.II.EffectiveGrid
import KAM.II.EffectiveScan

/-! Finite grid output with a supplied baseline only at equality. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell
open Wiener (X)
variable {ω τ γ C r s t : ℝ} {N m : ℕ} {ok : X → Prop} {F : X → X}

def baseline (ω τ A : ℝ) (N W : ℕ) (R : ℝ) :=
  if 2*τ < A then scan ω A N (W^scanExponent τ A) else R

def output (ω τ r s : ℝ) (N m W : ℕ) (F : X → X) (t R : ℝ) :=
  estimate N (W^mesh τ r s) m W F t (baseline ω τ (r-s) N W R)

def accuracyCost (τ γ C r s : ℝ) := gridError τ C s (Window.uniformCost τ γ C r s)

theorem output_precision (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r) (w : Window ω N)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : t ≤ small τ C r)
    (hw : t ≤ Window.Wsmall) (hg : 4*(γ⁻¹)^2*t ≤ 1)
    (ho : Matches N m ok)
    (hf : Accurate (actual ω r s) F (w.W t) t (((w.W t):ℝ)^prec r s)⁻¹)
    {R : ℝ} (hr : r-s = 2*τ → R = rho ω (r-s) N) :
    Precision ω r s N ok t (output ω τ r s N m (w.W t) F t R) (accuracyCost τ γ C r s) := by
  have hR : baseline ω τ (r-s) N (w.W t) R = rho ω (r-s) N := by
    unfold baseline
    split
    · exact scan_exact a ‹_› w ht ht' hg
    · exact hr (le_antisymm (le_of_not_gt ‹_›) a.gap)
  rw [output,hR]
  exact evaluate a h w ht ht' hs ho (w.columnBounds a h ht hs ok)
    (fun _ hp hq => w.large_W a h ht hs ht' hw hp hq) hf

end KAM.II.Effective
