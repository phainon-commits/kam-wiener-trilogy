import KAM.I.NewtonSum
import KAM.I.SmallInverse

/-! Solution at the limiting radius for an entire zero-mean force. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {r s τ C γ e ω : ℝ} {F u f : Strip.Seq} {U : ℕ → Strip.Seq}

theorem standard_bounds (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω γ : ℝ}, 0 < γ → dioph ω τ γ →
      ∀ σ : ℝ, 0 < σ → SingleCost ω σ (scale τ (C/γ) σ) := by
  obtain ⟨C,hC,h⟩ := sup_inverse τ hτ
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd σ hs ρ M f hw hρ hf hm
  obtain ⟨_,h₁,_,h₂⟩ := h hγ hd hs hw hρ hf hm
  rw [scale, div_mul_eq_mul_div]
  exact ⟨h₁,h₂⟩

structure Solution (ω r : ℝ) (F u : Strip.Seq) : Prop where
  normalized : u 0 = 0
  mem : Mem r u
  deriv : Mem r (D u)
  small : size r (D u) ≤ 1/16
  exact_eq : ∀ z : ℂ, |z.im| ≤ r → Flux.defect (ω:ℂ) (eval F) (lift u) z = 0

theorem Setup.limit_eq (a : Setup ω τ γ C r s e F)
    (h : ∀ i, State ω τ C r s e F i (U i))
    (ht : ∀ z : ℂ, |z.im| ≤ r → Tendsto (fun i => eval (U i) z) atTop (𝓝 (eval f z)))
    (z : ℂ) (hz : |z.im| ≤ r) : Flux.defect (ω:ℂ) (eval F) (lift f) z = 0 := by
  have hl (x : ℂ) (hx : |x.im| ≤ r) :
      Tendsto (fun i => lift (U i) x) atTop (𝓝 (lift f x)) := (ht x hx).const_add x
  have hx := hl z hz
  have hc : ContinuousAt (eval F) (lift f z) :=
    ((a.force.1 (|(lift f z).im|+1)).hasDeriv (z := lift f z) (by linarith)).continuousAt
  have hh : Tendsto (fun i => Flux.defect (ω:ℂ) (eval F) (lift (U i)) z)
      atTop (𝓝 (Flux.defect (ω:ℂ) (eval F) (lift f) z)) :=
    (((hl (z+ω) (by simpa using hz)).add (hl (z-ω) (by simpa using hz))).sub
      (hx.const_mul 2)).sub (hc.tendsto.comp hx)
  have he : Summable (errors τ C s e) := by
    simpa using (weighted_sum a.tau a.positive a.loss_pos a.error a.initial zero_le_one).1
  exact tendsto_nhds_unique hh (squeeze_zero_norm
    (fun i => (h i).error z (hz.trans_lt (width_lower a.loss_pos i))) he.tendsto_atTop_zero)


def Produced (ω τ C r s e : ℝ) (F u f : Strip.Seq) : Prop :=
  ∃ U : ℕ → Strip.Seq, U 0 = u ∧ (∀ i, State ω τ C r s e F i (U i)) ∧
    (∀ i, Advance ω τ C r s e F i (U i) (U (i+1))) ∧
    ∀ k, Tendsto (fun i => U i k) atTop (𝓝 (f k))

theorem Setup.solve (a : Setup ω τ γ C r s e F) (b : State ω τ C r s e F 0 u) :
    ∃ f, Solution ω r F f ∧ Produced ω τ C r s e F u f ∧ size r (f-u) ≤ s * (cost τ C s * e) ∧
      size r (D f - D u) ≤ cost τ C s * e ∧
      ∀ V : ℕ → ℝ, (∀ i, Costs ω (width r s i) (loss s i) (V i)) →
        ∀ v B : ℝ, 0 ≤ v → 0 ≤ B → (∀ i, (V i)^2 ≤ B * v^i) →
        size r (f-u) ≤ 120 * B * (e * ∑' i, Flux.envelope v i) := by
  obtain ⟨U,h₀,h,ha⟩ := a.trajectory b
  obtain ⟨hs,hb,hs',hb'⟩ := a.sums h ha
  have hr (i) := (width_lower (r := r) a.loss_pos i).le
  have hu (i) := ((h i).mem.restrict (hr i)).1
  have hd (i) := ((h i).deriv.restrict (hr i)).1
  obtain ⟨f,hf,hsize,ht,hz⟩ := convergence hu hs
  obtain ⟨g,hg,hder,ht',_⟩ := convergence hd hs'
  have hde : D f = g := by
    funext k
    exact tendsto_nhds_unique ((ht k).const_mul (mode k)) (ht' k)
  subst g
  have hsmall := (closed_bound ht' hd
    (fun i => ((h i).deriv.restrict (hr i)).2.trans (h i).small)).2
  rw [← h₀]
  refine ⟨f,⟨?_,hf,hg,hsmall,a.limit_eq h hz⟩,⟨U,rfl,h,ha,ht⟩,hsize.trans hb,hder.trans hb',?_⟩
  · exact tendsto_nhds_unique (ht 0) (tendsto_const_nhds.congr
      (fun i => (h i).normalized.symm))
  intro V hV v B hv hB hbound
  obtain ⟨hs₁, hs₂⟩ := weighted_sum a.tau a.positive a.loss_pos a.error a.initial hv
  have hmax (i) : size r (inc U i) ≤ 120 * B * (v^i * errors τ C s e i) := by
    have hr' : width r s (i+1) ≤ width r s i := by
      have hw := width_succ r s i
      rw [inputWidth_eq] at hw
      linarith [Newton.loss_pos a.loss_pos i]
    have hm := (h (i+1)).mem.sub ((h i).mem.restrict hr').1
    refine ((hm.1.restrict (hr _)).2.trans ((ha i).refined _ (hV i))).trans ?_
    rw [← mul_assoc, mul_assoc 120 B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound i) (by norm_num))
      (errors_nonneg τ a.positive a.loss_pos a.error i)
  refine hsize.trans ((hs.tsum_le_tsum hmax (hs₁.mul_left (120*B))).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs₂ (by positivity)

end KAM.I.Newton
