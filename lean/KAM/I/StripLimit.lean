import KAM.I.NewtonData

/-! Norm control of analytic limits by summable increments. -/
noncomputable section
namespace KAM.I.Strip
open Filter Topology

variable {ρ M : ℝ} {u : ℕ → Seq} {f : Seq}

theorem closed_bound (ht : ∀ k, Tendsto (fun i => u i k) atTop (𝓝 (f k)))
    (hu : ∀ n, Mem ρ (u n)) (hb : ∀ n, size ρ (u n) ≤ M) :
    Mem ρ f ∧ size ρ f ≤ M := by
  have h (s : Finset ℤ) : ∑ k ∈ s, mass ρ f k ≤ M := by
    have hs : Tendsto (fun n => ∑ k ∈ s, mass ρ (u n) k)
        atTop (𝓝 (∑ k ∈ s, mass ρ f k)) :=
      tendsto_finsetSum s fun k _ => (ht k).norm.const_mul (weight ρ k)
    exact le_of_tendsto hs (Eventually.of_forall fun n =>
      ((hu n).summable.sum_le_tsum s (fun k _ => mass_nonneg _ _ k)).trans (hb n))
  have hs := summable_of_sum_le (mass_nonneg ρ f) h
  exact ⟨hs,hs.tsum_le_of_sum_le h⟩

def inc (u : ℕ → Seq) (n : ℕ) := u (n+1) - u n

theorem convergence (hu : ∀ n, Mem ρ (u n)) (hs : Summable fun n => size ρ (inc u n)) :
    ∃ f, Mem ρ f ∧ size ρ (f - u 0) ≤ ∑' n, size ρ (inc u n) ∧
      (∀ k, Tendsto (fun i => u i k) atTop (𝓝 (f k))) ∧
      ∀ z : ℂ, |z.im| ≤ ρ → Tendsto (fun i => eval (u i) z) atTop (𝓝 (eval f z)) := by
  have hm (n) : Mem ρ (inc u n) := ((hu _).sub (hu _)).1
  obtain ⟨hc, hb⟩ := series_bound hm hs
  refine ⟨series (inc u) + u 0, (hc.add (hu 0)).1, ?_, ?_, ?_⟩
  · rwa [add_sub_cancel_right]
  · intro k
    have ht := (series_columns hm hs k).of_norm.hasSum.tendsto_sum_nat
    have h (n) : (∑ i ∈ Finset.range n, inc u i k) + u 0 k = u n k := by
      change (∑ i ∈ Finset.range n, (u (i+1) k - u i k)) + _ = _
      rw [Finset.sum_range_sub (fun i => u i k), sub_add_cancel]
    exact (ht.add_const (u 0 k)).congr h
  intro z hz
  rw [hc.eval_add (hu 0) hz, eval_series hm hs hz]
  have he : Summable fun n => eval (inc u n) z :=
    Summable.of_norm_bounded hs fun n => (hm n).eval_bound hz
  apply (he.hasSum.tendsto_sum_nat.add_const (eval (u 0) z)).congr
  intro n
  have h (i) : eval (inc u i) z = eval (u (i+1)) z - eval (u i) z :=
    (hu _).eval_sub (hu _) hz
  simp_rw [h]
  rw [Finset.sum_range_sub (fun i => eval (u i) z), sub_add_cancel]

end KAM.I.Strip
