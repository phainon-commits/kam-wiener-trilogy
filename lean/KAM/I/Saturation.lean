import KAM.I.SaturationCut
import Mathlib.Data.ENNReal.Real

/-! Paper I, saturation of the arithmetic envelopes. Extended nonnegative
suprema include the case of unbounded inverse divisors. -/
noncomputable section
namespace KAM.I.CF
open KAM.I.Strip KAM.I.Envelope
open scoped ENNReal

def eSup {ι : Type*} (f : ι → ℝ) : ℝ≥0∞ := ⨆ i, ENNReal.ofReal (f i)

theorem lifted {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : BddAbove (Set.range f)) :
    eSup f = ENNReal.ofReal (⨆ i, f i) := by
  have hu : eSup f ≤ ENNReal.ofReal (⨆ i, f i) :=
    iSup_le fun i => ENNReal.ofReal_le_ofReal (le_ciSup hf i)
  have ht := (lt_of_le_of_lt hu ENNReal.ofReal_lt_top).ne
  apply le_antisymm hu
  apply le_trans _ (ENNReal.ofReal_toReal ht).le
  apply ENNReal.ofReal_le_ofReal
  apply ciSup_le
  intro i
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal ht]
  exact le_iSup (fun j => ENNReal.ofReal (f j)) i

theorem eSup_compare {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, f i = 0 ∨ ∃ j, f i ≤ C*g j) :
    eSup f ≤ ENNReal.ofReal C * eSup g := by
  apply iSup_le
  intro i
  rcases h i with he|⟨j,hj⟩
  · rw [he,ENNReal.ofReal_zero]; exact zero_le
  apply (ENNReal.ofReal_le_ofReal hj).trans
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun j => ENNReal.ofReal (g j)) j) zero_le

def tailE (ω A x : ℝ) : ℝ≥0∞ :=
  eSup (fun q : ℕ => if x ≤ (q:ℝ) then K ω A q else 0)

def fitE (ω A t : ℝ) (m : ℕ) : ℝ≥0∞ :=
  eSup (fun q : ℕ => K ω A q * cut t q ^ m)

def cfTail {ω : ℝ} (hω : Irrational ω) (A x : ℝ) : ℝ≥0∞ :=
  eSup fun i => tailTerm A x (cell hω i)

def cfFit {ω : ℝ} (hω : Irrational ω) (A t : ℝ) (m : ℕ) : ℝ≥0∞ :=
  eSup fun i => fitTerm A t m (cell hω i)

def cfExact {ω : ℝ} (hω : Irrational ω) (A t : ℝ) (m : ℕ) : ℝ≥0∞ :=
  eSup fun i => K ω A (cell hω i).q * cut t (cell hω i).q ^ m

variable {ω A x t : ℝ} {m : ℕ}

theorem tailE_eq (hb : BddAbove (Set.range (K ω A))) (x : ℝ) :
    tailE ω A x = ENNReal.ofReal (phi ω A x) := lifted (phi_bdd hb x)

theorem fitE_eq (hb : BddAbove (Set.range (K ω A))) (ht : 0 ≤ t) (m : ℕ) :
    fitE ω A t m = ENNReal.ofReal (M m (K ω A) t) :=
  lifted ((K_weight ω A).bddM hb ht m)

theorem exact_restriction (hω : Irrational ω) (ht : 0 ≤ t) (hm : (m:ℝ) ≤ A) :
    fitE ω A t m = cfExact hω A t m := by
  apply le_antisymm
  · suffices fitE ω A t m ≤ ENNReal.ofReal 1 * cfExact hω A t m by simpa using this
    apply eSup_compare zero_le_one
    intro k
    rcases Nat.eq_zero_or_pos k with h|h
    · left; simp [h]
    right
    obtain ⟨i,hi⟩ := unmodified hω ht hm h
    exact ⟨i, by simpa only [one_mul] using hi⟩
  · apply iSup_le
    intro i
    exact le_iSup (fun k => ENNReal.ofReal (K ω A k * cut t k ^ m)) (cell hω i).q

/-- Both equivalences of the saturation proposition, with constants
2^A and (2π)^2 2^(A+2). The final equality retains the exact chord. -/
theorem saturation (hω : Irrational ω) (hA : 2 ≤ A) (hx : 1 ≤ x) (ht : 0 < t)
    (m : ℕ) :
    tailE ω A x ≤ ENNReal.ofReal (2^A) * cfTail hω A x ∧
    cfTail hω A x ≤ ENNReal.ofReal (tailCost A) * tailE ω A x ∧
    fitE ω A t m ≤ ENNReal.ofReal (2^A) * cfFit hω A t m ∧
    cfFit hω A t m ≤ ENNReal.ofReal (tailCost A) * fitE ω A t m ∧
    ((m:ℝ) ≤ A → fitE ω A t m = cfExact hω A t m) := by
  have ha : 0 ≤ A := by linarith
  have hx' := zero_lt_one.trans_le hx
  refine ⟨eSup_compare (by positivity) ?_,eSup_compare (tailCost_pos A).le ?_,
    eSup_compare (by positivity) ?_,eSup_compare (tailCost_pos A).le ?_,exact_restriction hω ht.le⟩
  · intro k
    by_cases hk : x ≤ (k:ℝ)
    · right
      simpa only [if_pos hk] using tail_upper hω ha hx' hk
    exact Or.inl (if_neg hk)
  · intro i
    obtain ⟨k,hk,he⟩ := tail_lower hω ha hx' i
    exact Or.inr ⟨k,by simpa only [if_pos hk] using he⟩
  · intro k
    rcases Nat.eq_zero_or_pos k with h|h
    · left; simp [h]
    exact Or.inr (fit_upper hω ha ht.le m h)
  · intro i
    obtain ⟨k,_,he⟩ := fit_lower hω ha ht m i
    exact Or.inr ⟨k,he⟩

end KAM.I.CF
