import KAM.III.PairQuietEntry
import KAM.III.FlowTorus

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter
open Wiener (X proj)

def quietGap : ℝ := 1/262144
def quietSpare (L : ℕ) : ℝ := quietGap/L

theorem quietGap_pos : 0 < quietGap := by norm_num [quietGap]
theorem quietSpare_pos {L : ℕ} (hL : 0 < L) : 0 < quietSpare L :=
  div_pos quietGap_pos (Nat.cast_pos.mpr hL)

theorem quiet_room_eq (L : ℕ) : flowWidth L/2 = 4*quietSpare L := by
  unfold flowWidth Relative.narrow quietSpare quietGap
  push_cast
  ring

structure QuietThreshold (p : ℝ) : Prop where
  base : Flow.Threshold p
  inverse : Flow.Under p (single quietGap) slack
  price : Flow.Under p (translateCost quietGap) slack

theorem quiet_threshold_late : ∀ᶠ p in atTop, QuietThreshold p := by
  filter_upwards [Flow.threshold_late,
    Flow.Under.late (single_pos quietGap).le (by norm_num [slack] : 0 < slack),
    Flow.Under.late (translateCost_pos quietGap).le (by norm_num [slack] : 0 < slack)]
    with p h₀ h₁ h₂ using ⟨h₀,h₁,h₂⟩

variable {ω : ℝ} {hw : Irrational ω} {j L : ℕ}
variable (h : Realization hw)

structure QuietPassage (h : Realization hw) (j L : ℕ) : Prop where
  quiet : (blocks j).loud=false
  long : 8*(blocks j).U.curr < (blocks j).P.curr
  pos : 0 < L
  hi : (L:ℝ) ≤ High.M (blocks j).P.curr

variable {h}
namespace QuietPassage

theorem Upos (b : QuietPassage h j L) : 0 < (blocks j).U.curr := by
  have := b.pos
  exact (blocks j).U_valid.1.trans_le (blocks j).U_valid.2

theorem scale (b : QuietPassage h j L) : 0 < ((blocks j).U.curr:ℝ) := Nat.cast_pos.mpr b.Upos

variable (b : QuietPassage h j L)
include b
variable {ρ τ a q : ℝ} {d : ℕ} {f : Seq}

theorem off (ht : τ+quietSpare L ≤ ρ)
    (hf : Control d (blocks j).U.curr ρ f a) :
    Control d (blocks j).U.curr τ (inverseOff (blocks j).U.curr ω f)
      (single quietGap*(blocks j).U.curr*a) := by
  have hs : quietGap/L ≤ ρ-τ := by change quietSpare L ≤ _; linarith
  have hh := h.quiet_inverse_control j b.long b.pos b.hi quietGap_pos hs hf
  rw [sub_sub_cancel] at hh
  exact hh

theorem strip_pass (ht : τ+quietSpare L ≤ ρ) (hf : Bound (weight ρ) f a) :
    Bound (weight τ) (inverseOff (blocks j).U.curr ω f) (single quietGap*(blocks j).U.curr*a) := by
  have hf' : Control 0 (blocks j).U.curr ρ f a := by
    change Bound (scaled 0 (blocks j).U.curr ρ) f a
    rw [show scaled 0 (blocks j).U.curr ρ = weight ρ from funext (fun i => by simp [scaled])]
    exact hf
  have hh := (b.off ht hf').plain b.scale
  exact strip hh.1 hh.2

theorem relay (hτ : 0 ≤ τ) (ht : τ+quietSpare L ≤ ρ) (hq : 0 < q)
    (hf : Bound (enriched d (blocks j).U.curr q (earlyCost (blocks j).P.curr) ρ) f a) :
    Bound (hybrid d (blocks j).U.curr q τ) (inverseOff (blocks j).U.curr ω f)
      (translateCost quietGap*earlyCost (blocks j).P.curr*a) := by
  have hs : quietGap/L ≤ ρ-τ := by change quietSpare L ≤ _; linarith
  have hh := h.quiet_inverse_relay j b.quiet b.long b.pos b.hi quietGap_pos hs (by linarith : ρ-τ ≤ ρ) hq hf
  rw [sub_sub_cancel] at hh
  exact hh

end QuietPassage

end KAM.III.History
