import KAM.III.FlowPass
import KAM.III.FlowMismatch

/-! The transmitted term, the direct term, and the price of replacing the endpoints. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

def directBound (V z : ℝ) := single c₂*V*(4*z)
def relayBound (p y : ℝ) := translateCost c₂*earlyCost p*(4*y)
def errorBound (V m e y : ℝ) := single c₂*V*(16*(m*e)*y)
def earlyBound (V p m x y z : ℝ) :=
  relayBound p y + directBound V z + errorBound V m x y

variable (w : Passage h j L)
  (s : Entry u ξ Z (h.U (j+1)) (reach L) σ q (earlyCost (h.P (j+1))) x y z m n)
include w s
namespace Passage

theorem direct_est :
    Control 4 (h.U (j+1)) (2*spare L) (direct (h.U (j+1)) ω u ξ Z)
      (directBound (h.U (j+1)) z) :=
  w.off_pass (by rw [reach_eq]; linarith [w.room]) (s.direct_input ω)

theorem id_est :
    Control 4 (h.U (j+1)) (2*spare L) (idirect (h.U (j+1)) ω u ξ Z)
      (2*directBound (h.U (j+1)) z) := by
  have hr := w.room
  have hf := s.factor_hybrid (by positivity : 0 ≤ 2*spare L) (by rw [reach_eq]; linarith)
  have hg := (forget_residue w.Upos s.qpos hf).lower w.scale (by decide : 4 ≤ 5) le_rfl
  exact hg.mul (w.direct_est s) (scaled_good w.scale (by positivity))

theorem relay_est :
    Bound (hybrid 5 (h.U (j+1)) q (2*spare L)) (relay (h.U (j+1)) ω u ξ Z)
      (relayBound (h.P (j+1)) y) :=
  w.relay_pass (by linarith [w.room]) (by rw [reach_eq]; linarith [w.room]) s.qpos (s.relay_input ω)

theorem it_est :
    Bound (hybrid 5 (h.U (j+1)) q (2*spare L)) (it (h.U (j+1)) ω u ξ Z)
      (2*relayBound (h.P (j+1)) y) := by
  have hr := w.room
  exact (s.factor_hybrid (by positivity) (by rw [reach_eq]; linarith)).mul (w.relay_est s)
    (hybrid_good w.Upos s.qpos (by positivity))

theorem error_est (ha : 0 ≤ a) (ht : τ ≤ reach L) (hb : a + spare L ≤ τ)
    (he : Bound (weight τ) (Lattice.drop (h.U (j+1)) ξ) e) :
    Bound (weight a) (inverseOff (h.U (j+1)) ω (mismatch (h.U (j+1)) ω u ξ Z))
      (errorBound (h.U (j+1)) m e y) :=
  w.strip_pass hb (s.difference ω (by linarith [w.room]) ht he)

theorem early_est (hZ : Z = current ω u ξ) :
    Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ)
      (earlyBound (h.U (j+1)) (h.P (j+1)) m x y z) := by
  have hh := chart_split s.start hw (h.U (j+1)) (s.chart.plain w.scale).1 s.strip_a s.strip_b
  dsimp only at hh
  rw [← hZ] at hh
  have hr := w.room
  have he := w.error_est s (by positivity : 0 ≤ 2*spare L) le_rfl
    (by rw [reach_eq]; linarith) s.init
  have ht := (forget_residue w.Upos s.qpos (w.relay_est s)).plain w.scale
  have hd := (w.direct_est s).plain w.scale
  rw [hh]
  exact ((strip ht.1 ht.2).add (strip hd.1 hd.2) (weight_pos _)).add he (weight_pos _)

theorem final_est (he : Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ) e) :
    Bound (weight (spare L)) (inverseOff (h.U (j+1)) ω (mismatch (h.U (j+1)) ω u ξ Z))
      (errorBound (h.U (j+1)) m e y) :=
  w.error_est s w.room.le (by rw [reach_eq]; linarith [w.room]) (by linarith) he

end Passage
end KAM.III.Flow
