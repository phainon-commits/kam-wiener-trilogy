import KAM.III.FlowBounds

/-! The exact relative flux identity with both expansion points at the shifted endpoints. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}

structure Path (ω : ℝ) (F u ξ v : Strip.Seq) (ρ R : ℝ) (H : ℂ → ℂ) : Prop where
  box : Box ρ R ξ
  chart : Relative.IsChart u v ξ
  eqn : ∀ z ∈ tube ρ, defect (ω:ℂ) (eval F) (Newton.lift v) z = H z

def residual (u : Strip.Seq) (z d : ℂ) := rem (eval u) z d (eval (D u) z)

theorem expand (u : Strip.Seq) (y d : ℂ) :
    Newton.lift u (y+d) = Newton.lift u y + (1+eval (D u) y)*d + residual u y d := by
  unfold Newton.lift residual rem
  ring

theorem edge_eval (ω : ℝ) (h : Mem ρ ξ) (hz : z ∈ tube ρ) :
    eval (edge ω ξ) z = eval ξ (z+ω) - eval ξ z := by
  rw [edge,(h.translate_bound ω).1.eval_sub h hz,eval_translate]

theorem back_tube (hz : z ∈ tube ρ) (ω : ℝ) : z-ω ∈ tube ρ := by
  simpa [tube] using hz

theorem forward_point (ω : ℝ) (h : Mem ρ ξ) (hz : z ∈ tube ρ) :
    Newton.lift ξ z + ω = Newton.lift ξ (z+ω) + -eval (edge ω ξ) z := by
  rw [edge_eval ω h hz,Newton.lift,Newton.lift]
  ring

theorem backward_point (ω : ℝ) (h : Mem ρ ξ) (hz : z ∈ tube ρ) :
    Newton.lift ξ z - ω = Newton.lift ξ (z-ω) + eval (edge ω ξ) (z-ω) := by
  rw [edge_eval ω h (back_tube hz ω),sub_add_cancel,Newton.lift,Newton.lift]
  ring

theorem Anchor.slope_eval (a : Anchor ω F u R M N) (x : Box ρ R ξ) (hz : z ∈ tube ρ) :
    eval (slope u ξ) z = 1+eval (D u) (Newton.lift ξ z) := by
  have hg : ρ+size ρ ξ ≤ 8*R := (add_le_add_right x.bound _).trans x.gap
  rw [slope,(unit_mem ρ).eval_add (a.cost x).1 hz, eval_unit,
    eval_compose x.mem (a.deriv.restrict hg).1 hz]
  rfl

theorem Anchor.current_eval (a : Anchor ω F u R M N) (x : Box ρ R ξ) (hz : z ∈ tube ρ) :
    eval (current ω u ξ) z =
      eval (slope u ξ) z * eval (slope u ξ) (z+ω) * eval (edge ω ξ) z := by
  have h := (a.slope_bound x).1
  rw [current,(a.pair_bound x).1.eval_conv (edge_mem ω x.mem).1 hz,pair,
    h.eval_conv (h.translate_bound ω).1 hz,eval_translate]

variable {H : ℂ → ℂ}

theorem Path.coord (p : Path ω F u ξ v ρ R H) (a : Anchor ω F u R M N) (hz : z ∈ tube ρ) :
    Newton.lift v z = Newton.lift u (Newton.lift ξ z) := by
  have h := p.box
  have he := (compose_on_ball h.nn (a.mem.restrict h.gap).1 h.mem h.bound).1
  have hg : ρ+size ρ ξ ≤ 8*R := (add_le_add_right h.bound _).trans h.gap
  have hv := p.chart
  unfold Relative.IsChart at hv
  rw [← hv,Newton.lift,h.mem.eval_add he hz,eval_compose h.mem (a.mem.restrict hg).1 hz,Newton.lift,Newton.lift,add_assoc]

def forwardRem (ω : ℝ) (u ξ : Strip.Seq) (z : ℂ) :=
  residual u (Newton.lift ξ (z+ω)) (-eval (edge ω ξ) z)

def backwardRem (ω : ℝ) (u ξ : Strip.Seq) (z : ℂ) :=
  residual u (Newton.lift ξ (z-ω)) (eval (edge ω ξ) (z-ω))

theorem Path.identity (p : Path ω F u ξ v ρ R H) (a : Anchor ω F u R M N) (hz : z ∈ tube ρ) :
    eval (source ω u ξ) z =
      eval (slope u ξ) z * (H z + forwardRem ω u ξ z + backwardRem ω u ξ z) := by
  have x := p.box
  have ht := back_tube hz ω
  have hs := shift_tube hz ω
  have h₀ := a.eqn _ (x.lift hz)
  have h₁ := p.eqn _ hz
  unfold defect at h₀ h₁
  rw [p.coord a hz,p.coord a ht,p.coord a hs] at h₁
  rw [forward_point ω x.mem hz,backward_point ω x.mem hz,
    expand u (Newton.lift ξ (z+ω)),expand u (Newton.lift ξ (z-ω))] at h₀
  have hc := a.current_mem x
  rw [source,hc.eval_sub (hc.translate_bound _).1 hz,eval_translate,Complex.ofReal_neg,
    ← sub_eq_add_neg,a.current_eval x hz,a.current_eval x ht,sub_add_cancel,
    a.slope_eval x hz,a.slope_eval x hs,a.slope_eval x ht,forwardRem,backwardRem]
  linear_combination (1+eval (D u) (Newton.lift ξ z)) * (h₁ - h₀)

end KAM.III.Flow
