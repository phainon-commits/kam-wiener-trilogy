import KAM.I.StripParseval
import KAM.I.Chord

/-! A common norm estimate for the forward and backward multipliers. -/

noncomputable section
namespace KAM.I.Strip

def Energy (ρ : ℝ) (f : Seq) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ s : Finset ℤ, ∑ k ∈ s, (mass ρ f k)^2 ≤ 2*M^2

variable {ω σ ρ M C : ℝ} {f u : Seq} {S : Set ℤ}

theorem Mem.energy (hf : Mem ρ f) : Energy ρ f (size ρ f) := by
  refine ⟨size_nonneg _ _, fun s => ?_⟩
  have hs : ∑ i ∈ s, mass ρ f i ≤ size ρ f :=
    hf.summable.sum_le_tsum s (fun _ _ => mass_nonneg _ _ _)
  calc
    _ ≤ ∑ i ∈ s, mass ρ f i * size ρ f :=
      Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hf.coeff i) (mass_nonneg _ _ _)
    _ ≤ (size ρ f)^2 := by
      rw [← Finset.sum_mul, sq]
      exact mul_le_mul_of_nonneg_right hs (size_nonneg _ _)
    _ ≤ _ := by linarith [sq_nonneg (size ρ f)]

theorem energy_open (hρ : 0 < ρ) (hf : ∀ r : ℝ, 0 ≤ r → r < ρ → Mem r f)
    (hb : ∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) :
    Energy ρ f M := by
  obtain ⟨hs,he⟩ := parseval_open hρ hf hb
  exact ⟨(norm_nonneg _).trans (hb 0 (by simpa using hρ)), fun s =>
    (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans he⟩

/-- An input restricted to the open strip need only have Wiener series
on each strictly smaller strip. -/
theorem Energy.of_bound (hf : Energy ρ f M) (hC : 0 ≤ C)
    (w : ℤ → ℝ) (hd : ∀ t : Finset ℤ, (∀ k ∈ t, k ∈ S) →
      (∑ k ∈ t, (w k)^2) ≤ C^2)
    (hu : ∀ k ∈ S, mass (ρ-σ) u k ≤ w k * mass ρ f k)
    (hz : ∀ k ∉ S, u k = 0) :
    Mem (ρ-σ) u ∧ size (ρ-σ) u ≤ 2 * C * M := by
  classical
  have fin (s : Finset ℤ) : ∑ k ∈ s, mass (ρ-σ) u k ≤ 2*C*M := by
    let t := s.filter (· ∈ S)
    have ht (k : ℤ) (hk : k ∈ t) : k ∈ S := (Finset.mem_filter.mp hk).2
    have he : ∑ k ∈ s, mass (ρ-σ) u k = ∑ k ∈ t, mass (ρ-σ) u k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hnt
      have h : k ∉ S := fun h => hnt (Finset.mem_filter.mpr ⟨hk,h⟩)
      simp [mass, hz k h]
    rw [he]
    apply (Finset.sum_le_sum fun k hk => hu k (ht k hk)).trans
    apply (Real.sum_mul_le_sqrt_mul_sqrt t w (mass ρ f)).trans
    have h₁ : Real.sqrt (∑ k ∈ t, (w k)^2) ≤ C :=
      (Real.sqrt_le_sqrt (hd t ht)).trans_eq (Real.sqrt_sq hC)
    have h₂ : Real.sqrt (∑ k ∈ t, (mass ρ f k)^2) ≤ 2*M := by
      have hh : 0 ≤ 2*M := mul_nonneg (by norm_num) hf.1
      apply le_trans _ (Real.sqrt_sq hh).le
      exact Real.sqrt_le_sqrt ((hf.2 t).trans (by nlinarith [sq_nonneg M]))
    rw [show 2*C*M = C*(2*M) by ring]
    exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hC
  exact ⟨summable_of_sum_le (mass_nonneg _ _) fin, Real.tsum_le_of_sum_le (mass_nonneg _ _) fin⟩

def inverse (back : Bool) (ω : ℝ) (f : Seq) : Seq :=
  if back then solveMinus ω f else solvePlus ω f

@[simp] theorem inverse_zero (back : Bool) (ω : ℝ) (f : Seq) :
    inverse back ω f 0 = 0 := by
  cases back <;> simp [inverse, solveMinus, solvePlus, Coeff.invertOffZero]

theorem inverse_norm (back : Bool) (ω : ℝ) (f : Seq) {k : ℤ} (hk : k ≠ 0) :
    ‖inverse back ω f k‖ = (chord ω k)⁻¹ * ‖f k‖ := by
  cases back <;> simp [inverse, solveMinus, solvePlus, Coeff.invertOffZero,
    hk, chord, symbol_flip]

theorem mass_inverse (back : Bool) (ω ρ σ : ℝ) (f : Seq) {k : ℤ} (hk : k ≠ 0) :
    mass (ρ-σ) (inverse back ω f) k =
      ((chord ω k)⁻¹ * weight (-σ) k) * mass ρ f k := by
  rw [mass, inverse_norm _ _ _ hk, mass, sub_eq_add_neg, weight_split]
  ring

theorem Energy.inverse_band (hf : Energy ρ f M) (hC : 0 ≤ C)
    (hS : ∀ k ∈ S, k ≠ 0)
    (hd : ∀ t : Finset ℤ, (∀ k ∈ t, k ∈ S) →
      ∑ k ∈ t, ((chord ω k)⁻¹ * weight (-σ) k)^2 ≤ C^2)
    (back : Bool) :
    let v := S.indicator (inverse back ω f)
    Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ 2*C*M := by
  apply hf.of_bound hC _ hd
  · intro k hk
    rw [mass, Set.indicator_of_mem hk]
    exact le_of_eq (mass_inverse _ _ _ _ _ (hS k hk))
  · intro k hk
    exact Set.indicator_of_notMem hk _

theorem Energy.inverse_all (hf : Energy ρ f M) (hC : 0 ≤ C)
    (hd : ∀ t : Finset ℤ, (∀ k ∈ t, k ≠ 0) →
      ∑ k ∈ t, ((chord ω k)⁻¹ * weight (-σ) k)^2 ≤ C^2)
    (back : Bool) :
    Mem (ρ-σ) (inverse back ω f) ∧ size (ρ-σ) (inverse back ω f) ≤ 2*C*M := by
  apply hf.of_bound (S := {k | k ≠ 0}) hC _ hd
  · exact fun k hk => le_of_eq (mass_inverse _ _ _ _ _ hk)
  · intro k hk
    change ¬ k ≠ 0 at hk
    have hk := not_not.mp hk
    simp [hk]

end KAM.I.Strip
