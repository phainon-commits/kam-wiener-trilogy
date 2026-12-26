import KAM.I.NewtonSchedule

/-! Induction of analytic corrections with the derivative budget closed at every step. -/
noncomputable section
namespace KAM.I.Newton
open Strip

structure Setup (ω τ γ C r s e : ℝ) (F : Strip.Seq) : Prop where
  tau : 0 ≤ τ
  gamma : 0 < γ
  dio : dioph ω τ γ
  positive : 0 < C
  bounds : ∀ σ : ℝ, 0 < σ → SingleCost ω σ (scale τ C σ)
  force : Force F
  radius : 0 ≤ r
  loss_pos : 0 < s
  width_le : r + 14 * s ≤ 1
  error : 0 ≤ e
  initial : cost τ C s * ratio τ * e ≤ 1/2

structure State (ω τ C r s e : ℝ) (F : Strip.Seq) (n : ℕ) (u : Strip.Seq) : Prop
    extends Approx ω (width r s n) (errors τ C s e n) F u where
  reserve : size (width r s n) (D u) + budget τ C s e n ≤ 1/16

structure Advance (ω τ C r s e : ℝ) (F : Strip.Seq) (n : ℕ) (u v : Strip.Seq) : Prop where
  trace_step : Trace ω (width r s (n+1)) (loss s n) F u v
  size_le : size (width r s (n+1)) (v-u) ≤
    120 * (scale τ C (loss s n))^2 * errors τ C s e n
  slope_le : size (width r s (n+1)) (D v - D u) ≤ budget τ C s e n / 2
  refined : ∀ V : ℝ, Costs ω (width r s n) (loss s n) V →
    size (width r s (n+1)) (v-u) ≤ 120 * V^2 * errors τ C s e n

variable {r s τ C γ e ω : ℝ} {F u : Strip.Seq}

theorem Setup.advance (a : Setup ω τ γ C r s e F) {n : ℕ} (b : State ω τ C r s e F n u) :
    ∃ v, State ω τ C r s e F (n+1) v ∧ Advance ω τ C r s e F n u v := by
  have hρ := a.radius.trans (width_lower (r := r) a.loss_pos (n+1)).le
  have hσ := Newton.loss_pos a.loss_pos n
  have h₀ := b.reserve
  have hsmall := step_small τ a.positive a.loss_pos a.error n
    ((le_add_of_nonneg_left (size_nonneg _ _)).trans h₀)
  have h := scaled_step (e := errors τ C s e n) (u := u) a.tau a.gamma a.dio a.positive a.bounds a.force hρ hσ
  rw [width_succ] at h
  obtain ⟨v,htrace,hv,hm,hd,hs,ht,hr,he⟩ :=
    h ((width_upper a.loss_pos n).trans a.width_le) b.toApprox hsmall
  have hder := ht.trans (derivative_budget τ a.positive a.loss_pos a.error n)
  have hh : width r s (n+1) ≤ width r s n := by
    have hw := width_succ r s n
    rw [inputWidth_eq] at hw
    linarith
  have hu := b.deriv.restrict hh
  have hsum := ((hd.sub hu.1).1.add hu.1).2
  rw [sub_add_cancel] at hsum
  have hb := (budget_decay a.tau a.positive a.loss_pos a.error a.initial n).2
  have hres : size (width r s (n+1)) (D v) + budget τ C s e (n+1) ≤ 1/16 := by
    linarith [hu.2]
  have hsm : size (width r s (n+1)) (D v) ≤ 1/16 :=
    (le_add_of_nonneg_right (budget_nonneg τ a.positive a.loss_pos a.error (n+1))).trans hres
  exact ⟨v, ⟨⟨hv,hm,hd,hsm,fun z hz => he z hz.le⟩,hres⟩,⟨htrace,hs,hder,hr⟩⟩

theorem Setup.trajectory (a : Setup ω τ γ C r s e F) (h : State ω τ C r s e F 0 u) :
    ∃ U : ℕ → Strip.Seq, U 0 = u ∧ (∀ i, State ω τ C r s e F i (U i)) ∧
      ∀ i, Advance ω τ C r s e F i (U i) (U (i+1)) := by
  let S := fun n => {v : Strip.Seq // State ω τ C r s e F n v}
  have step' (n) (x : S n) : ∃ y : S (n+1), Advance ω τ C r s e F n x.val y.val := by
    obtain ⟨v,hv,ha⟩ := a.advance x.property
    exact ⟨⟨v,hv⟩,ha⟩
  let f := fun n x => (step' n x).choose
  let X : ∀ n, S n := Nat.rec (motive := S) ⟨u,h⟩ f
  exact ⟨fun n => (X n).val,rfl,fun n => (X n).property,
    fun n => (step' n (X n)).choose_spec⟩

end KAM.I.Newton
