import KAM.I.PartitionSmall

/-! A single frequency partition works at every width loss c/L.
The proof uses Dirichlet at real scale 2X, not a choice of a block origin. -/

noncomputable section
namespace KAM.I.Strip

def low (ν : ℝ) : Set ℤ := {i | i ≠ 0 ∧ |(i:ℝ)| < ν/4}

def middle (ω A ν : ℝ) : Set ℤ :=
  {i | i ≠ 0 ∧ ν/4 ≤ |(i:ℝ)| ∧ 1 ≤ badCost ω A ν * chord ω i}

def good (ω A ν : ℝ) : Set ℤ :=
  {i | i ≠ 0 ∧ ν/4 ≤ |(i:ℝ)| ∧ badCost ω A ν * chord ω i < 1}

variable {ω A ν L X : ℝ} {i : ℤ}

theorem three_sets (ω A ν : ℝ) :
    Disjoint (good ω A ν) (middle ω A ν) ∧
    Disjoint (good ω A ν) (low ν) ∧ Disjoint (middle ω A ν) (low ν) ∧
    good ω A ν ∪ middle ω A ν ∪ low ν = {i | i ≠ 0} := by
  refine ⟨Set.disjoint_left.mpr (fun _ hi hj => hi.2.2.not_ge hj.2.2),
    Set.disjoint_left.mpr (fun _ hi hj => hj.2.not_ge hi.2.1),
    Set.disjoint_left.mpr (fun _ hi hj => hj.2.not_ge hi.2.1),?_⟩
  ext i
  constructor
  · rintro ((h|h)|h) <;> exact h.1
  intro hi
  by_cases h : |(i:ℝ)| < ν/4
  · exact Or.inr ⟨hi,h⟩
  rcases lt_or_ge (badCost ω A ν * chord ω i) 1 with hc|hc
  · exact Or.inl (Or.inl ⟨hi,le_of_not_gt h,hc⟩)
  · exact Or.inl (Or.inr ⟨hi,le_of_not_gt h,hc⟩)

theorem good_excludes (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) (hv : 0 < ν) (hi : i ∈ good ω A ν) (hiX : |(i:ℝ)| ≤ X)
    (hvX : ν ≤ X) {q : ℤ} (hq : q ≠ 0) (he : err ω q ≤ 1/(2*X)) :
    ν ≤ |(q:ℝ)| := by
  by_contra! hq'
  exact hi.2.2.not_ge (determinant_bound (badCost_pos hω h hv)
    (abs_pos.mpr (by exact_mod_cast hq)) hv hi.2.1 hiX hvX he
    (low_err hω h hA hq hq'.le))

theorem good_bound (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) (hv : 1 ≤ ν) (hi : i ∈ good ω A ν) (hiX : |(i:ℝ)| ≤ X)
    (hvX : ν ≤ X) {k : ℤ} (hk : k ≠ 0) (hkX : |(k:ℝ)| ≤ 2*X) :
    (chord ω k)⁻¹ ≤ Z ω A ν (2*X) := by
  have hc (q : ℤ) (hq : q ≠ 0) (hqX : |(q:ℝ)| ≤ 2*X)
      (he : err ω q ≤ 1/(2*X)) : (chord ω q)⁻¹ ≤ Z ω A ν (2*X) :=
    (Z_bound hω h hq (good_excludes hω h hA (by linarith) hi hiX hvX hq he)).trans
      (Z_mono _ _ hA (abs_nonneg _) hqX)
  rcases le_total (err ω k) (1/(2*X)) with h₁|h₁
  · exact hc k hk hkX h₁
  obtain ⟨q,hq,hqX,h₂⟩ := dirichlet ω (show 1 ≤ 2*X by linarith)
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (inv_anti₀ (chord_pos hω hq') (chord_mono (h₂.trans h₁))).trans
  exact hc q hq' (by simpa using hqX) h₂

theorem good_separated (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) (hv : 1 ≤ ν) (hvL : ν ≤ L) :
    Separated ω A L (2^(A/2) * Z ω A ν L) (good ω A ν) := by
  intro j i hi hiX k hk hkX
  have hL : 0 < L := by linarith
  have hx : ν ≤ ((j:ℝ)+1)*L := by
    rw [add_mul,one_mul]
    exact hvL.trans (le_add_of_nonneg_left (by positivity))
  have hh := good_bound hω h hA hv hi hiX hx hk hkX
  apply (inv_le_iff_one_le_mul₀ (chord_pos hω hk)).mp
  apply hh.trans_eq
  rw [Z_mul _ _ _ (by norm_num : (0:ℝ) ≤ 2) (by positivity),
    Z_mul _ _ _ (by positivity : 0 ≤ (j:ℝ)+1) hL.le]
  ring

theorem good_inverse (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) (hv : 1 ≤ ν) (hvL : ν ≤ L)
    {c σ ρ M : ℝ} (hc : 0 < c) (hσ : c/L ≤ σ)
    {f : Seq} (hf : Energy ρ f M) (back : Bool) :
    let v := (good ω A ν).indicator (inverse back ω f)
    Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ blockFactor A c * (2^(A/2) * Z ω A ν L) * M := by
  have hL : 0 < L := by linarith
  have hz := Z_pos hω h ν hL
  exact (good_separated hω h hA hv hvL).inverse_band hA hc hL
    (by positivity) hσ (fun _ hk => hk.1) hf back

end KAM.I.Strip
