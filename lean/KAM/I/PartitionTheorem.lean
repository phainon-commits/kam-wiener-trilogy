import KAM.I.PartitionGood

/-! The three-set decomposition of Paper I, with explicit constants. -/
noncomputable section
namespace KAM.I.Strip

def badUnit (A : ℝ) : ℝ := 4 * Real.pi * 2^(A/2)
def goodUnit (A c : ℝ) : ℝ := blockFactor A c * 2^(A/2)
def rowGain (back : Bool) (ω : ℝ) (k : ℤ) : ℝ :=
  (‖symbol (if back then -ω else ω) k‖)⁻¹

variable {ω A ν L : ℝ} {i : ℤ}

theorem badUnit_pos (A : ℝ) : 0 < badUnit A := by unfold badUnit; positivity
theorem goodUnit_pos (hA : 0 ≤ A) {c : ℝ} (hc : 0 < c) : 0 < goodUnit A c :=
  mul_pos (blockFactor_pos hA hc) (by positivity)

theorem badCost_eq (ω A : ℝ) (hv : 0 ≤ ν) :
    badCost ω A ν = badUnit A * Z ω A ν ν := by
  rw [badCost, Z_mul _ _ _ (by norm_num) hv, badUnit,mul_assoc (4*Real.pi)]

theorem rowGain_eq (back : Bool) (ω : ℝ) (k : ℤ) :
    rowGain back ω k = (chord ω k)⁻¹ := by
  cases back <;> simp [rowGain, chord, symbol_flip]

theorem middle_bound (hω : Irrational ω) (hv : 0 ≤ ν) (hi : i ∈ middle ω A ν) :
    (chord ω i)⁻¹ ≤ badUnit A * Z ω A ν ν := by
  rw [← badCost_eq _ _ hv]
  exact (inv_le_iff_one_le_mul₀ (chord_pos hω hi.1)).mpr hi.2.2

theorem low_bound (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) (hv : 0 < ν) (hi : i ∈ low ν) :
    (chord ω i)⁻¹ ≤ badUnit A * Z ω A ν ν * ν / |(i:ℝ)| := by
  have hp : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi.1)
  have hd := chord_pos hω hi.1
  have hh := low_chord (ν := ν) hω h hA hi.1 (by linarith [hi.2])
  rw [← badCost_eq _ _ hv.le,inv_le_iff_one_le_mul₀ hd,div_mul_eq_mul_div,
    one_le_div hp,badCost]
  apply hh.trans
  have hz := Z_pos hω h ν (show 0 < 2*ν by positivity)
  have he : 2 ≤ 4*Real.pi := by linarith [Real.two_le_pi]
  gcongr

/-- Fix one partition before choosing the sign and the strip loss.
All estimates have constants independent of the chosen radius and cutoff. -/
theorem partition (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hv : 1 ≤ ν) (hvL : ν ≤ L) :
    ∃ G B S : Set ℤ, Disjoint G B ∧ Disjoint G S ∧ Disjoint B S ∧
      G ∪ B ∪ S = {k | k ≠ 0} ∧ S ⊆ {k | k ≠ 0 ∧ |(k:ℝ)| < ν/4} ∧
      ∀ back : Bool,
        (∀ i ∈ B, rowGain back ω i ≤ badUnit A * Z ω A ν ν) ∧
        (∀ i ∈ S, rowGain back ω i ≤ badUnit A * Z ω A ν ν * ν / |(i:ℝ)|) ∧
        ∀ c : ℝ, 0 < c → ∀ ρ : ℝ, 0 < ρ → ∀ f : Seq,
          let v := G.indicator (inverse back ω f)
          let cost := goodUnit A c * Z ω A ν L
          ((∀ r : ℝ, 0 ≤ r → r < ρ → Mem r f) → ∀ M : ℝ,
            (∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) →
            Mem (ρ-c/L) v ∧ size (ρ-c/L) v ≤ cost * M) ∧
          (Mem ρ f → Mem (ρ-c/L) v ∧ size (ρ-c/L) v ≤ cost * size ρ f) := by
  have hA : 0 ≤ A := le_trans (by norm_num) (K_exponent hω h)
  have hν : 0 < ν := zero_lt_one.trans_le hv
  obtain ⟨he,hf,hg,hu⟩ := three_sets ω A ν
  refine ⟨good ω A ν,middle ω A ν,low ν,he,hf,hg,hu,Set.Subset.rfl,fun back => ⟨?_,?_,?_⟩⟩
  · intro i hi
    rw [rowGain_eq]
    exact middle_bound hω hν.le hi
  · intro i hi
    rw [rowGain_eq]
    exact low_bound hω h hA hν hi
  intro c hc ρ hρ f
  dsimp only
  rw [goodUnit,mul_assoc (blockFactor _ _) _ (Z _ _ _ _)]
  exact ⟨fun hf _ hm => good_inverse hω h hA hv hvL hc le_rfl (energy_open hρ hf hm) back,
    fun hf => good_inverse hω h hA hv hvL hc le_rfl hf.energy back⟩

end KAM.I.Strip
