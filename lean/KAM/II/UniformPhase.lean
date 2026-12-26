import KAM.II.ColumnDiagonal
import KAM.II.ColumnSmall
import KAM.II.CentralComparison
import KAM.II.ColumnCarrier

/-! Pass from the actual lifts to the two unit phases and quantify
the cost of moving between them. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
open Wiener (X proj)
variable {ω τ γ r s C t : ℝ} {N L : ℕ} {f : X}

def transported (ω r s : ℝ) (L : ℕ) (f : X) :=
  carrier (L:ℤ) (axis ω r s f)

theorem transported_phase (h : Assumptions ω τ γ r s) (a : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hf : ‖f‖ ≤ t) (hs : t ≤ Shell.small τ C r) (hp : proj L f = f) :
    Phase (transported ω r s L f) ∧
      Localized L (Shell.K τ C r*t) (transported ω r s L f) := by
  have hu := (finite_prefix a h.irr h.out hL (hf.trans hs) hp).1.mem
  obtain ⟨hm,he⟩ := carrier_axis hu (Jet.unpack_real _ _).2 (by positivity) L
  refine ⟨⟨hm,he⟩,?_⟩
  intro i _
  simpa only [Int.cast_natCast,transported] using Window.parts h a hL hf hs hp (i:ℤ)

namespace Window
variable {w : Window ω N}

def phaseCost (τ γ r s : ℝ) :=
  2*Real.pi * stripFactor r s γ * lowFactor τ γ r s

theorem phaseCost_pos (h : Assumptions ω τ γ r s) : 0 < phaseCost τ γ r s := by
  have := stripFactor_pos h
  have := lowFactor_pos h.pos τ r s
  unfold phaseCost
  positivity

theorem Far.project_phase (hw : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (a : Shell.Regime ω τ γ C r)
    (hL : N ≤ L) (hf : ‖f‖ ≤ t) (hs : t ≤ Shell.small τ C r) (hp : proj L f = f) :
    ∃ D, NearPhase (transported ω r s L f) (transported ω r s L (proj N f)) D ∧
      w.xi (r-s) L * D ≤ phaseCost τ γ r s*t := by
  have he : (1/64:ℝ)/L ≤ (1/32:ℝ)/L :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hu := ((finite_prefix a h.irr h.out hw.nat (hf.trans hs) hp).1.mem.restrict he).1
  have hv := ((finite_prefix a h.irr h.out hw.nat
    ((Wiener.proj_norm N f).trans (hf.trans hs)) (proj_embed hL f)).1.mem.restrict he).1
  refine ⟨2*Real.pi*L*(stripFactor r s γ * w.eps r s * t),fun x => ?_,?_⟩
  · exact (carrier_distance hu hv (Jet.unpack_real _ _).2 (Jet.unpack_real _ _).2
      (by positivity) L x).trans (mul_le_mul_of_nonneg_left
      (w.distance h a hL hf hs hp) (by positivity))
  have ht := (norm_nonneg _).trans hf
  have hk := stripFactor_pos h
  have hh := mul_le_mul_of_nonneg_left (hw.xi_dist h)
    (by positivity : 0 ≤ 2*Real.pi*stripFactor r s γ*t)
  unfold phaseCost
  calc
    _ = 2*Real.pi*stripFactor r s γ*t * (w.xi (r-s) L*(L*w.eps r s)) := by ring
    _ ≤ _ := hh.trans_eq (by ring)

end Window
end KAM.II
