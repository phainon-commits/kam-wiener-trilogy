import KAM.III.FlowCorrection
import KAM.III.LatticePay
import KAM.III.LatticeTransmit

/-! Analytic data used in both passes through the off-lattice inverse. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a b e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

structure Entry (u ξ Z : Strip.Seq) (U : ℕ) (ρ σ q p x y z m n : ℝ) : Prop where
  pos : 0 < U
  start : 0 ≤ ρ
  qpos : 0 < q
  ppos : 0 < p
  chart : Control 5 U ρ ξ x
  all : Control 5 U ρ Z y
  part : Control 4 U ρ (Lattice.drop U Z) z
  slow : Bound (weight σ) (D u) (1/8)
  first : Bound (weight σ) (D (D u)) m
  second : Bound (weight σ) (D (D (D u))) n
  room : ρ + 5/(U:ℝ) + x ≤ σ
  small : 1/8 + m/q + (m + n/q)/p ≤ 1/2

variable (s : Entry u ξ Z U ρ σ q p x y z m n)
include s

namespace Entry

theorem scale : 0 < (U:ℝ) := Nat.cast_pos.mpr s.pos
theorem room' : ρ+x ≤ σ := by linarith only [s.room,show 0 ≤ (5:ℝ)/U by positivity]

theorem proj : Control 5 U ρ (keep U ξ) x :=
  s.chart.project (scaled_pos s.scale) (multiples _)

theorem slopeA : Control 5 U ρ (compose (D u) ξ) (1/2) := by
  refine (scale_comp s.scale s.start ?_ s.slow s.chart).weaken (by norm_num)
  simpa using s.room

theorem slopeB : Bound (enriched 5 U q p ρ) (compose (D u) (keep U ξ)) (1/2) :=
  (enriched_comp s.pos s.qpos s.ppos s.start (by simpa using s.room)
    s.chart s.slow s.first s.second).weaken s.small

theorem factor : Bound (enriched 5 U q p ρ) (slope u (keep U ξ)) 2 := by
  have he : Regular (enriched 5 U q p ρ) := enriched_good s.pos s.qpos s.ppos s.start
  exact ((unit_bound he).add s.slopeB he.pos).weaken (by norm_num)

theorem slopeC : Control 5 U ρ (compose (D u) (keep U ξ)) (1/2) :=
  forget_residue s.pos s.qpos (forget_extra s.pos s.qpos s.ppos s.start s.slopeB)

theorem factor_hybrid {τ : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ ρ) :
    Bound (hybrid 5 U q τ) (slope u (keep U ξ)) 2 := by
  refine (forget_extra s.pos s.qpos s.ppos s.start s.factor).mono
    (hybrid_good s.pos s.qpos hτ).pos ?_
  intro k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (weight_mono ht k)
    (pow_nonneg (step_pos s.scale k).le _)) (residue_pos s.qpos U k).le

theorem full_coefficient (ω : ℝ) : Control 5 U ρ (conduct ω u ξ) 4 :=
  s.slopeA.dual_est (scaled_good s.scale s.start) ω

theorem direct_input (ω : ℝ) :
    Control 4 U ρ (conv (conduct ω u ξ) (Lattice.drop U Z)) (4*z) :=
  ((s.full_coefficient ω).lower s.scale (by decide : 4 ≤ 5) le_rfl).mul s.part
    (scaled_good s.scale s.start)

theorem relay_input (ω : ℝ) :
    Bound (enriched 5 U q p ρ) (conv (conduct ω u (keep U ξ)) (keep U Z)) (4*y) := by
  have he : Regular (enriched 5 U q p ρ) := enriched_good s.pos s.qpos s.ppos s.start
  exact (s.slopeB.dual_est he ω).mul (keep_enriched s.pos s.qpos s.ppos s.start s.all) he

theorem strip_a : Bound (weight ρ) (compose (D u) ξ) (1/2) :=
  strip (s.slopeA.plain s.scale).1 (s.slopeA.plain s.scale).2

theorem strip_b : Bound (weight ρ) (compose (D u) (keep U ξ)) (1/2) :=
  strip (s.slopeC.plain s.scale).1 (s.slopeC.plain s.scale).2

end Entry
end KAM.III.Flow
