import KAM.I.StripWeight

/-! An absolute convergence criterion in the analytic Wiener norm. -/
noncomputable section
namespace KAM.I.Strip

variable {ι : Type*} {ρ : ℝ} {f : ι → Seq}

def series (f : ι → Seq) (k : ℤ) : ℂ := ∑' i, f i k

theorem series_majorant (hf : ∀ i, Mem ρ (f i)) (hs : Summable fun i => size ρ (f i)) :
    Summable (fun p : ι × ℤ => mass ρ (f p.1) p.2) :=
  (summable_prod_of_nonneg (fun _ => mass_nonneg _ _ _)).mpr
    ⟨fun i => (hf i).summable, hs⟩

theorem series_columns (hf : ∀ i, Mem ρ (f i)) (hs : Summable fun i => size ρ (f i))
    (k : ℤ) : Summable fun i => ‖f i k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.div_const (weight ρ k))
  intro i
  exact (le_div_iff₀' (weight_pos _ _)).mpr ((hf i).coeff k)

theorem series_bound (hf : ∀ i, Mem ρ (f i)) (hs : Summable fun i => size ρ (f i)) :
    Mem ρ (series f) ∧ size ρ (series f) ≤ ∑' i, size ρ (f i) := by
  let t := fun p : ℤ × ι => mass ρ (f p.2) p.1
  have ht : Summable t := (series_majorant hf hs).prod_symm
  have hu (p) : 0 ≤ t p := mass_nonneg _ _ _
  obtain ⟨_, hc⟩ := (summable_prod_of_nonneg hu).mp ht
  have h (k) : mass ρ (series f) k ≤ ∑' i, t (k,i) := by
    unfold mass series
    calc
      _ ≤ weight ρ k * ∑' i, ‖f i k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (series_columns hf hs k))
          (weight_pos _ _).le
      _ = _ := tsum_mul_left.symm
  have hm := Summable.of_nonneg_of_le (mass_nonneg _ _ ) h hc
  refine ⟨hm, (hm.tsum_le_tsum h hc).trans_eq ?_⟩
  unfold size
  rw [← ht.tsum_prod, ← (series_majorant hf hs).tsum_prod]
  exact (Equiv.prodComm ℤ ι).tsum_eq (fun p : ι × ℤ => mass ρ (f p.1) p.2)

end KAM.I.Strip
