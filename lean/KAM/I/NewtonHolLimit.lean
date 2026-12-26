import KAM.I.NewtonHolStep

/-! Uniform parameter convergence for the genuine Newton trajectory. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {r s τ C γ ω e : ℝ} {F u v : Strip.Seq}

theorem Advance.increment {i : ℕ} (h : Advance ω τ C r s e F i u v)
    (a : Setup ω τ γ C r s e F) (b : State ω τ C r s e F i u)
    (c : State ω τ C r s e F (i+1) v) (k : ℤ) : ‖v k - u k‖ ≤ loss s i := by
  have hσ := loss_pos a.loss_pos i
  have hr : width r s (i+1) ≤ width r s i := by
    have hw := width_succ r s i
    rw [inputWidth_eq] at hw
    linarith
  have hp := a.radius.trans (width_lower (r := r) a.loss_pos (i+1)).le
  have hm := ((c.mem.sub (b.mem.restrict hr).1).1.restrict hp)
  have he := (hm.1.coeff k).trans (hm.2.trans h.size_le)
  rw [mass,weight_real,one_mul,Pi.sub_apply] at he
  have hb := derivative_budget τ a.positive a.loss_pos a.error i
  rw [inv_mul_eq_div, div_le_iff₀' hσ] at hb
  exact he.trans (hb.trans (mul_le_of_le_one_right hσ.le
    (by linarith [b.reserve, size_nonneg (width r s i) (D u)])))

theorem State.error_le {i : ℕ} (h : State ω τ C r s e F i u)
    (a : Setup ω τ γ C r s e F) :
    errors τ C s e i ≤ (cost τ C (loss s i))⁻¹ := by
  rw [← one_div,le_div_iff₀' (cost_pos τ a.positive (loss_pos a.loss_pos i))]
  change budget τ C s e i ≤ 1
  linarith [h.reserve, size_nonneg (width r s i) (D u)]

theorem hol_produced {S : Set ℂ} {M : ℝ} {F u v : ℂ → Strip.Seq} {e : ℂ → ℝ}
    (ho : IsOpen S) (hu : Hol S u) (hf : Hol S F) (h₃ : Bound S 2 M F)
    (a : ∀ z ∈ S, Setup ω τ γ C r s (e z) (F z))
    (h : ∀ z ∈ S, Produced ω τ C r s (e z) (F z) (u z) (v z)) :
    Hol S v := by
  classical
  by_cases hn : S.Nonempty
  swap
  · exact fun _ z hz => False.elim (hn ⟨z,hz⟩)
  obtain ⟨z₀,hz₀⟩ := hn
  have a₀ := a z₀ hz₀
  obtain ⟨U,ht⟩ := select_on (show ∀ z ∈ S, ∃ V : ℕ → Strip.Seq, V 0 = u z ∧
    (∀ i, State ω τ C r s (e z) (F z) i (V i)) ∧
    (∀ i, Advance ω τ C r s (e z) (F z) i (V i) (V (i+1))) ∧
    ∀ k, Tendsto (fun i => V i k) atTop (𝓝 (v z k)) from h)
  have hb z hz i := (ht z hz).2.1 i
  have ha z hz i := (ht z hz).2.2.1 i
  have hg (i : ℕ) : Hol S (fun z => U z i) := by
    induction i with
    | zero => exact fun k => (hu k).congr (fun z hz => congrFun (ht z hz).1 k)
    | succ i ih =>
      have hi := loss_pos a₀.loss_pos i
      have hr := a₀.radius.trans (width_lower (r := r) a₀.loss_pos (i+1)).le
      refine hol_step (e := fun z => errors τ C s (e z) i)
        ho hr hi a₀.tau a₀.gamma a₀.dio ih hf (fun z hz => (a z hz).force) h₃
        ?_ (fun z hz => (ha z hz i).trace_step) (a₀.bounds _ hi)
        (scale_pos a₀.positive hi).le ?_ (fun z hz => (hb z hz i).error_le (a z hz))
      · rw [width_succ]; exact fun z hz => (hb z hz i).toApprox
      · rw [width_succ]; exact (width_upper a₀.loss_pos i).trans a₀.width_le
  intro k
  let G := fun i z => U z (i+1) k - U z i k
  have hs : Summable (loss s) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left s
  have he (i z) (hz : z ∈ S) : ‖G i z‖ ≤ loss s i :=
    (ha z hz i).increment (a z hz) (hb z hz i) (hb z hz (i+1)) k
  have hd : ∀ i, DifferentiableOn ℂ (G i) S := fun i => (hg (i+1) k).sub (hg i k)
  have H := Complex.differentiableOn_tsum_of_summable_norm hs hd ho he
  apply (H.add (hg 0 k)).congr
  intro z hz
  have hsum := Summable.of_norm_bounded hs (f := fun i => G i z) (fun i => he i z hz)
  apply tendsto_nhds_unique ((ht z hz).2.2.2 k)
  apply (hsum.hasSum.tendsto_sum_nat.add_const (U z 0 k)).congr
  intro n
  dsimp [G]
  rw [Finset.sum_range_sub (fun i => U z i k),sub_add_cancel]

end KAM.I.Newton
