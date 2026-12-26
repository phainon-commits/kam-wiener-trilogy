import KAM.I.ShellBranch

/-! Uniformity along holomorphic curves of the two parameters. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

def last (ω τ C r : ℝ) (n : ℕ) (f : Strip.Seq) (z θ : ℂ) :=
  extend ω τ C r n f (branch ω τ C r f z n) z θ

variable {S : Set ℂ} {ω τ γ C r : ℝ} {f : Strip.Seq} {n : ℕ} {z θ : ℂ → ℂ}

theorem load_hol (hz : DifferentiableOn ℂ z S) (ht : DifferentiableOn ℂ θ S)
    (n : ℕ) (f : Strip.Seq) :
    Hol S (fun w => loadBand n f (z w) (θ w)) :=
  fun i => (hz.mul_const (cut n f i)).add ((hz.mul ht).mul_const (band n f i))

theorem load_bound (d : Data r f) (hc : 0 < C)
    (ha : ∀ w ∈ S, Allowed τ C r n (z w)) (hb : ∀ w ∈ S, ‖θ w‖ ≤ 2) :
    Bound S 2 (small τ C r * size 2 (cut n f) + small τ C r * 2 * size 2 (band n f))
      (fun w => loadBand n f (z w) (θ w)) := by
  intro w hw
  have hf := (d.cut_force n).1 2
  have hg := (d.band_bound n).1.1 2
  have hx := hf.scale (z w)
  have hy := hg.scale (z w * θ w)
  have hh := hx.1.add hy.1
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [hx.2,hy.2,norm_mul]
  have he := (ha w hw).le hc
  exact add_le_add (mul_le_mul_of_nonneg_right he (size_nonneg _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul he (hb w hw) (norm_nonneg _)
      (small_pos τ hc r).le) (size_nonneg _ _))

theorem Regime.curve_step (h : Regime ω τ γ C r) (d : Data r f) (ho : IsOpen S)
    (hz : DifferentiableOn ℂ z S) (ht : DifferentiableOn ℂ θ S)
    (ha : ∀ w ∈ S, Allowed τ C r n (z w)) (hb : ∀ w ∈ S, ‖θ w‖ ≤ 2)
    (hu : Hol S (fun w => branch ω τ C r f (z w) n)) :
    Hol S (fun w => Shell.last ω τ C r n f (z w) (θ w)) := by
  have hh w hw := h.last d (ha w hw) (hb w hw)
  exact hol_produced ho hu (load_hol hz ht n f) (load_bound d h.positive ha hb)
    (fun w hw => Good.setup h d (ha w hw) (hh w hw))
    (fun w hw => (hh w hw).2.produced)

theorem Regime.curve (h : Regime ω τ γ C r) (d : Data r f) (ho : IsOpen S)
    (hz : DifferentiableOn ℂ z S) (ha : ∀ w ∈ S, Allowed τ C r n (z w)) :
    Hol S (fun w => branch ω τ C r f (z w) n) := by
  induction n with
  | zero => exact fun k => differentiableOn_const _
  | succ n ih =>
    have hp := fun w hw => (ha w hw).prev h.positive
    exact h.curve_step d ho hz (differentiableOn_const 1) hp (fun _ _ => by simp) (ih hp)

theorem Regime.disk (h : Regime ω τ γ C r) (d : Data r f)
    (n : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 2) :
    Hol (Metric.ball (0:ℂ) (small τ C r / level n))
      (fun w => Shell.last ω τ C r n f w c - branch ω τ C r f w n) := by
  have ha : ∀ w ∈ Metric.ball (0:ℂ) (small τ C r / level n), Allowed τ C r n w :=
    fun w hw => Or.inr (by simpa using (Metric.mem_ball.mp hw).le)
  have hu := h.curve d Metric.isOpen_ball differentiableOn_id ha
  exact (h.curve_step d Metric.isOpen_ball differentiableOn_id (differentiableOn_const c)
    ha (fun _ _ => hc) hu).minus hu

theorem Regime.theta (h : Regime ω τ γ C r) (d : Data r f)
    {c : ℂ} (hc : Allowed τ C r n c) :
    Hol (Metric.ball (0:ℂ) 2) (fun w => Shell.last ω τ C r n f c w) :=
  h.curve_step d Metric.isOpen_ball (differentiableOn_const c) differentiableOn_id
    (fun _ _ => hc) (fun w hw => by simpa using (Metric.mem_ball.mp hw).le)
    (fun _ => differentiableOn_const _)

end KAM.I.Shell
