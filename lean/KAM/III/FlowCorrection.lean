import KAM.III.MomentDistance
import KAM.III.LatticeOff

/-! Exact splitting of the off-lattice chart, using the coefficient at the lattice chart at both endpoints. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a b e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

def conduct (ω : ℝ) (u ξ : Strip.Seq) := Moment.dual ω (compose (D u) ξ)

def direct (U : ℕ) (ω : ℝ) (u ξ Z : Strip.Seq) :=
  inverseOff U ω (conv (conduct ω u ξ) (Lattice.drop U Z))

def relay (U : ℕ) (ω : ℝ) (u ξ Z : Strip.Seq) :=
  inverseOff U ω (conv (conduct ω u (keep U ξ)) (keep U Z))

def mismatch (U : ℕ) (ω : ℝ) (u ξ Z : Strip.Seq) :=
  conv (conduct ω u ξ - conduct ω u (keep U ξ)) (keep U Z)

def it (U : ℕ) (ω : ℝ) (u ξ Z : Strip.Seq) :=
  conv (slope u (keep U ξ)) (relay U ω u ξ Z)

def idirect (U : ℕ) (ω : ℝ) (u ξ Z : Strip.Seq) :=
  conv (slope u (keep U ξ)) (direct U ω u ξ Z)

theorem conduct_cancel (hr : 0 ≤ ρ) (ω : ℝ) (hξ : Mem ρ ξ)
    (hf : Bound (weight ρ) (compose (D u) ξ) (1/2)) :
    conv (conduct ω u ξ) (current ω u ξ) = edge ω ξ := by
  have hh := (unstrip hf).1
  have ha : Mem ρ (slope u ξ) := ((unit_mem ρ).add hh).1
  have ht := (ha.translate_bound ω).1
  have hc : Mem ρ (pair ω u ξ) := (ha.product ht hr).1
  have he := (edge_mem ω hξ).1
  have hi := (unstrip (hf.reciprocal (strip_reg hr))).1
  have hj := (hi.translate_bound ω).1
  have hb : Mem ρ (conduct ω u ξ) := (hi.product hj hr).1
  have hz : Mem ρ (current ω u ξ) := (hc.product he hr).1
  have H (w : ℂ) (hw' : |w.im| ≤ ρ) :
      eval (slope u ξ) w * eval (recip (compose (D u) ξ)) w = 1 := by
    rw [slope,(unit_mem _).eval_add hh hw',eval_unit]
    exact recip_eval hf hr hw'
  apply (hb.product hz hr).1.eval_ext he hr hr
  intro r
  have hr₁ : |(r:ℂ).im| ≤ ρ := by simpa
  have hr₂ : |((r:ℂ)+ω).im| ≤ ρ := by simpa
  rw [hb.eval_conv hz hr₁, current,hc.eval_conv he hr₁,pair,ha.eval_conv ht hr₁,
    conduct,Moment.dual,hi.eval_conv hj hr₁,eval_translate,eval_translate]
  conv_rhs => rw [← one_mul (eval _ _), ← H _ hr₁, ← one_mul (eval (edge ω ξ) _), ← H _ hr₂]
  ring

theorem chart_split (hr : 0 ≤ ρ) (hw : Irrational ω) (U : ℕ) (hξ : Mem ρ ξ)
    (hf : Bound (weight ρ) (compose (D u) ξ) (1/2))
    (hg : Bound (weight ρ) (compose (D u) (keep U ξ)) (1/2)) :
    let Y := current ω u ξ
    Lattice.drop U ξ = relay U ω u ξ Y + direct U ω u ξ Y +
      inverseOff U ω (mismatch U ω u ξ Y) := by
  let Y := current ω u ξ
  have hA : Mem ρ (slope u ξ) := ((unit_mem ρ).add (unstrip hf).1).1
  have hB := (hA.product (hA.translate_bound ω).1 hr).1
  have hY : Mem ρ Y := (hB.product (edge_mem ω hξ).1 hr).1
  have hF : Mem ρ (conduct ω u ξ) := (unstrip (hf.dual_est (strip_reg hr) ω)).1
  have hG : Mem ρ (conduct ω u (keep U ξ)) := (unstrip (hg.dual_est (strip_reg hr) ω)).1
  have hZ := strip hY le_rfl
  have hK : Mem ρ (keep U Y) := (unstrip (hZ.project (weight_pos _) (multiples U))).1
  have hD : Mem ρ (Lattice.drop U Y) := (unstrip (hZ.project (weight_pos _) (off U))).1
  have hh : conv (conduct ω u (keep U ξ)) (keep U Y) +
      conv (conduct ω u ξ) (Lattice.drop U Y) + mismatch U ω u ξ Y = edge ω ξ := by
    rw [mismatch,hF.sub_conv hG hK hr,add_right_comm,add_sub_cancel,
      conv_comm _ (keep U Y),conv_comm _ (Lattice.drop U Y),
      ← add_conv (weight_pos _) (weight_add hr) hK.summable hD.summable hF.summable,
      Lattice.split,conv_comm]
    exact conduct_cancel hr ω hξ hf
  have hk := congrArg (inverseOff U ω) hh
  rw [inverse_add,inverse_add,inv_edge hw] at hk
  exact hk.symm

end KAM.III.Flow
