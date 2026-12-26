import KAM.III.PairEnvelope

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem term_active {k t : ℝ} {n : ℕ} (hk : 0 < k)
    (hp : Fixed.P hw n ≤ k) : term hw k t n = active hw k t n := by
  unfold term active CF.tailTerm
  rw [max_eq_left hp]
  have hg := gain_scale (A := r) (P := Fixed.P hw n) (Q := Fixed.Q hw n)
    hk (Fixed.Ppos hw n)
  have he : gain r (Fixed.P hw n) (Fixed.Q hw n) (Fixed.P hw n) = (CF.pair hw n).W r :=
    Fixed.gain_self (CF.pair hw n) r
  rw [he] at hg
  change (CF.pair hw n).W r * (min 1 (Fixed.P hw n/k))^(r+2) * _ = _
  rw [min_eq_right ((div_le_one₀ hk).2 hp),hg,mul_comm ((CF.pair hw n).W r)]

include h
theorem envelope_block {k t : ℝ} {n : ℕ} (hk : 0 < k) (ht : t ≤ 1/4)
    (hp : Fixed.P hw n ≤ k) (hq : k ≤ Fixed.Q hw n) :
    envelope hw k t = max (active hw k t n) (Fixed.star hw r n) := by
  have hb : BddAbove (Set.range (Strip.K ω r)) := by simpa using h.data.bdd
  have hpoints (i : ℕ) : term hw k t i ≤ max (active hw k t n) (Fixed.star hw r n) := by
    rcases lt_trichotomy i n with hi|hi|hi
    · apply le_max_of_le_left
      exact (h.term_before hk ht hi hp hq).trans
        (le_mul_of_one_le_right (by unfold gain; positivity) (le_max_left _ _))
    · subst i
      exact le_max_of_le_left (le_of_eq (term_active hk hp))
    · rw [h.term_after hk ht hi hq]
      exact le_max_of_le_right (Fixed.le_star hw hb hi)
  have hd : BddAbove (Set.range (term hw k t)) :=
    ⟨_,fun _ ⟨i,hi⟩ => hi ▸ hpoints i⟩
  apply le_antisymm (ciSup_le hpoints)
  apply max_le
  · rw [← term_active hk hp]
    exact le_ciSup hd n
  · apply Fixed.star_le hw
    intro i hi
    rw [← h.term_after hk ht hi hq]
    exact le_ciSup hd i

end KAM.III.SparsePairs

