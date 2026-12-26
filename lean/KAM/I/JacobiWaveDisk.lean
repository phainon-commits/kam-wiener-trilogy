import KAM.I.JacobiWaveActual

/-! Analytic prefix curves in the polynomial-weight chart. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open Wiener (X L1)

variable {ω τ γ C r s ρ R : ℝ} {f v : Strip.Seq} {x : X}

theorem chart_read (hm : Wiener.Mem (Wiener.weight s) v) :
    Jet.read s (Fit.chart s v) = v := by
  let a := Wiener.pack (Wiener.weight_pos s) hm
  have hh := Fit.chart_coeff s a
  have he : Wiener.coeff (Wiener.weight s) a = v := Wiener.coeff_pack (Wiener.weight_pos s) hm
  rw [he] at hh
  rwa [hh]

theorem coefficient_eq {t : ℂ} (hr : 0 ≤ ρ) (h : Solution ω ρ (t • f) v)
    (hf : Force f) :
    Jet.delta ω v = t • compose f v := by
  have hs := h.mem
  have h₁ := (hs.translate_bound ω).1
  have h₂ := (hs.translate_bound (-ω)).1
  have hc := (compose_bound hs hr (hf.1 _)).1
  apply (Jet.delta_mem ω hs).eval_ext (hc.scale t).1 hr hr
  intro y
  have hy : |(y:ℂ).im| ≤ ρ := by simpa using hr
  rw [Jet.delta,(h₁.add h₂).1.eval_sub (hs.scale _).1 hy,h₁.eval_add h₂ hy,
    eval_translate,eval_translate,eval_scale,eval_scale,eval_compose hs (hf.1 _) hy,
    Complex.ofReal_neg,← sub_eq_add_neg]
  have he := h.exact_eq _ hy
  rw [Flux.defect,eval_scale] at he
  unfold Newton.lift at he
  linear_combination he

def curve (ω τ C r s R : ℝ) (n : ℕ) (f : Strip.Seq) (z : ℂ) :=
  Fit.chart s (branch ω τ C r f (R*z) n)

variable {n : ℕ}

theorem Regime.prefix_mem (h : Regime ω τ γ C r) (d : Data r f) (hs : 0 ≤ s)
    {z : ℂ} (hz : Allowed τ C r n z) :
    Wiener.Mem (Wiener.weight s) (branch ω τ C r f z n) ∧
      Wiener.size (Wiener.weight s) (branch ω τ C r f z n) ≤
        conversion s * (level n/2)^s * (1/16) := by
  have a := (h.at_level d hz).1.solution
  obtain ⟨hm,hb⟩ := poly_weight hs (half_pos (level_pos n)) a.mem a.normalized
  have hh := (norm_by_derivative a.deriv a.normalized).trans a.small
  have hc := conversion_pos hs
  have hl := level_pos n
  exact ⟨hm,hb.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩

theorem Regime.branch_zero (h : Regime ω τ γ C r) (d : Data r f) (n : ℕ) :
    branch ω τ C r f 0 n = 0 := by
  have hz : Allowed τ C r n 0 :=
    .inr (by rw [norm_zero];exact div_nonneg (small_pos τ h.positive r).le (level_pos n).le)
  have a := (h.at_level d hz).1
  have hb := (norm_by_derivative a.solution.deriv a.solution.normalized).trans a.slope
  apply a.solution.mem.size_eq_zero
  simpa using hb

theorem allowed_disk (hr : 0 < R) (hm : 2*R ≤ small τ C r / level n)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Allowed τ C r n ((R:ℂ)*z) := by
  apply Or.inr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hz hr.le).trans (by linarith)
