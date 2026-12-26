import KAM.III.FlowEntry
import KAM.III.FlowCurrent

/-! Two passes across fixed fractions of the original strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

def c₂ : ℝ := c₁ / 4
def spare (L : ℕ) := c₂ / L

theorem c₂_pos : 0 < c₂ := div_pos c₁_pos (by norm_num)
theorem spare_pos (hl : 0 < L) : 0 < spare L := div_pos c₂_pos (Nat.cast_pos.mpr hl)
theorem reach_eq (L : ℕ) : reach L = 4*spare L := by unfold spare c₂ reach; ring

structure Passage {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j L : ℕ) : Prop where
  long : 8*h.U (j+1) < h.P (j+1)
  pos : 0 < L
  hi : (L:ℝ) ≤ High.M (h.P (j+1))

namespace Passage

variable (b : Passage h j L)
include b
theorem room : 0 < spare L := spare_pos b.pos
theorem Upos : 0 < h.U (j+1) := by have := b.pos; exact SparsePairs.den_pos hw _
theorem scale : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr b.Upos

theorem off_pass (ht : τ + spare L ≤ ρ)
    (hf : Control d (h.U (j+1)) ρ Z a) :
    Control d (h.U (j+1)) τ (inverseOff (h.U (j+1)) ω Z)
      (single c₂ * h.U (j+1) * a) := by
  let w := jumpWindow h (j+1) b.long
  have he : 8*(w.P:ℝ) ≤ w.Q := by exact_mod_cast b.long.le
  have hs : c₂/L ≤ ρ-τ := by change spare L ≤ _; linarith
  have hn := inverse_control (w:=w) h he b.pos b.hi c₂_pos hs hf
  rw [sub_sub_cancel] at hn
  exact hn

theorem strip_pass (ht : τ + spare L ≤ ρ) (hf : Bound (weight ρ) Z a) :
    Bound (weight τ) (inverseOff (h.U (j+1)) ω Z) (single c₂ * h.U (j+1) * a) := by
  have hm : Control 0 (h.U (j+1)) ρ Z a := by
    simpa [Control,funext (show ∀ k, scaled 0 (h.U (j+1)) ρ k = weight ρ k by
      intro k; simp [scaled])] using hf
  have hh := (b.off_pass ht hm).plain b.scale
  exact strip hh.1 hh.2

theorem relay_pass (hτ : 0 ≤ τ) (ht : τ + spare L ≤ ρ) (hq : 0 < q)
    (hf : Bound (enriched d (h.U (j+1)) q (earlyCost (h.P (j+1))) ρ) Z a) :
    Bound (hybrid d (h.U (j+1)) q τ) (inverseOff (h.U (j+1)) ω Z)
      (translateCost c₂ * earlyCost (h.P (j+1)) * a) := by
  have hs : c₂/L ≤ ρ-τ := by change spare L ≤ _; linarith
  have hn := inverse_hybrid h j b.long b.pos b.hi c₂_pos hs (by linarith : ρ-τ ≤ ρ) hq hf
  rw [sub_sub_cancel] at hn
  exact hn

end Passage
end KAM.III.Flow
