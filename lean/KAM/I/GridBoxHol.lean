import KAM.I.GridRestart

/-! Holomorphy on parameter curves in the independent-radius domain. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip
open Wiener (X L1)
variable {ω τ γ C r q ν A s : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)
variable {S : Set ℂ} {z w : ℂ → ℂ}

theorem hol (ho : IsOpen S) (hz : DifferentiableOn ℂ z S) (hw : DifferentiableOn ℂ w S)
    (ha : ∀ x ∈ S, ‖z x‖ ≤ 2) (hb : ∀ x ∈ S, ‖w x‖ ≤ 4) :
    Hol S (fun x => h.liftSeq (z x) (w x)) := by
  have hz' := hz.const_mul (((A*q:ℝ):ℂ)⁻¹)
  have hw' := hw.const_mul (((A*ν:ℝ):ℂ)⁻¹)
  have hi : Hol S (fun x => h.initial (z x)) :=
    h.reg.curve (from_unit r a h.unit) ho hz' (fun x hx => h.low_allowed (ha x hx))
  have hf : Hol S (fun x => h.load (z x) (w x)) := fun i =>
    (hz'.mul_const (Jet.unpack r a i)).add (hw'.mul_const (Jet.unpack r b i))
  have hm : Bound S 2 (amount A ν * size 2 (Jet.unpack r a) + amount A ν * size 2 (Jet.unpack r b))
      (fun x => h.load (z x) (w x)) := by
    intro x hx
    have hd : Data r (Jet.unpack r a) := from_unit r a h.unit
    have h₁ := hd.cut_force 1
    rw [h.base] at h₁
    have hu := (h₁.1 2).scale (shift A q (z x))
    have hv := (h.band.1.1 2).scale (shift A ν (w x))
    refine ⟨(hu.1.add hv.1).1,(hu.1.add hv.1).2.trans ?_⟩
    rw [hu.2,hv.2]
    exact add_le_add (mul_le_mul_of_nonneg_right (h.low_budget (ha x hx)).1 (size_nonneg _ _))
      (mul_le_mul_of_nonneg_right (h.high_budget (hb x hx)) (size_nonneg _ _))
  exact hol_produced ho hi hf hm (fun x _ => h.setup (z x) (w x))
    (fun x hx => (h.ready (ha x hx) (hb x hx)).produced)

def output (h : Box ω τ γ C r q ν A a b) (s : ℝ) (z w : ℂ) :=
  Fit.chart s (h.liftSeq z w)

theorem output_hol (hs : 0 ≤ s) (ho : IsOpen S)
    (hz : DifferentiableOn ℂ z S) (hw : DifferentiableOn ℂ w S)
    (ha : ∀ x ∈ S, ‖z x‖ ≤ 2) (hb : ∀ x ∈ S, ‖w x‖ ≤ 4) :
    DifferentiableOn ℂ (fun x => h.output s (z x) (w x)) S :=
  Fit.chart_hol hs (radius_pos h.qpos) ho (h.hol ho hz hw ha hb)
    (M := 2/q) (fun x hx =>
      ⟨(h.ready (ha x hx) (hb x hx)).sol.mem,(h.ready (ha x hx) (hb x hx)).sup⟩)

theorem poly (hs : 0 ≤ s) {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 4) :
    Wiener.Mem (Wiener.weight s) (h.liftSeq z w) ∧
    ‖h.output s z w‖ ≤ conversion s * q^s * (2/q) := by
  have hh := h.ready hz hw
  have h₁ := poly_weight hs h.qpos hh.sol.mem hh.sol.normalized
  have hp := conversion_pos hs
  have hq := h.qpos
  exact ⟨h₁.1,(Fit.chart_norm s h₁.1).trans_le (h₁.2.trans
    (mul_le_mul_of_nonneg_left hh.sup (by positivity)))⟩

end KAM.I.Shell.Box
