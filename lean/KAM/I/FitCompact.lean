import KAM.I.FitShell

/-! Uniform tails on compact sets and a two-part summation estimate. -/
open Filter Topology
namespace KAM.I.Fit
open Wiener (X proj proj_norm)

theorem compact_tail {s : Set X} (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ x ∈ s, ‖x‖ - ‖pref N x‖ ≤ ε := by
  let U (i : ℕ) := {x : X | ‖x‖ - ‖pref (i+1) x‖ < ε}
  have ho (i : ℕ) : IsOpen (U i) :=
    isOpen_lt (continuous_norm.sub (pref (i+1)).continuous.norm) continuous_const
  have hcover : s ⊆ ⋃ i, U i := by
    intro x _
    have h : Tendsto (fun i => ‖x‖ - ‖pref (i+1) x‖) atTop (𝓝 (‖x‖ - ‖x‖)) :=
      tendsto_const_nhds.sub (pref_limit x).norm
    obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds (show ‖x‖-‖x‖ < ε by simpa))).exists
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hu : Monotone U := by
    intro i j hij x hx
    have h := proj_norm (size i) (proj (size j) x)
    rw [nested (size_mono hij)] at h
    exact lt_of_le_of_lt (sub_le_sub_left h ‖x‖) hx
  obtain ⟨N,hN⟩ := hs.elim_directed_cover U ho hcover
    (fun i j => ⟨max i j,hu (le_max_left _ _),hu (le_max_right _ _)⟩)
  exact ⟨N+1,fun _ hx => le_of_lt (hN hx)⟩

variable {Y : Type*} [NormedAddCommGroup Y]

theorem split_error {g : ℕ → Y} {y : Y} {x : X} {a b : ℝ} (N : ℕ)
    (hz : g 0 = 0) (hl : Tendsto (fun n => g (n+1)) atTop (𝓝 y))
    (ha : ∀ i, i < N → ‖inc g i‖ ≤ a * mass x i)
    (hb : ∀ i, N ≤ i → ‖inc g i‖ ≤ b * mass x i) :
    ‖y‖ ≤ a * ‖pref N x‖ + b * (‖x‖ - ‖pref N x‖) := by
  have hN : ‖g N‖ ≤ a * ‖pref N x‖ := by
    have h := (norm_sum_le (Finset.range N) (inc g)).trans
      (Finset.sum_le_sum (fun i hi => ha i (Finset.mem_range.mp hi)))
    rw [sum_inc,hz,sub_zero,← Finset.mul_sum,mass_total] at h
    exact h
  have hbound (k : ℕ) (hk : N ≤ k) :
      ‖g k‖ ≤ a * ‖pref N x‖ + b * (‖pref k x‖ - ‖pref N x‖) := by
    induction k, hk using Nat.le_induction with
    | base => simpa using hN
    | succ k hk ih =>
      have h := (norm_sub_le_norm_sub_add_norm_sub (g (k+1)) (g k) 0)
      rw [sub_zero,sub_zero] at h
      apply (h.trans (add_le_add (hb k hk) ih)).trans
      rw [← mass_add x k]
      exact le_of_eq (by ring)
  have h : Tendsto (fun k => a * ‖pref N x‖ + b * (‖pref (k+1) x‖ - ‖pref N x‖))
      atTop (𝓝 (a * ‖pref N x‖ + b * (‖x‖ - ‖pref N x‖))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((pref_limit x).norm.sub_const _))
  apply le_of_tendsto_of_tendsto hl.norm h
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hbound (k+1) (hk.trans (Nat.le_succ k))

end KAM.I.Fit
