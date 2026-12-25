import KAM.I.GridSteps

/-! The half-supremum choice uses the full set of positive integers. -/
namespace KAM.I.Grid
noncomputable section

def weightSet (m : ℕ) (K : ℕ → ℝ) (t : ℝ) : Set ℝ :=
  {x | ∃ q : ℕ, 0 < q ∧ x = K q * min 1 (t*q)^m}

def weight (m : ℕ) (K : ℕ → ℝ) (t : ℝ) := sSup (weightSet m K t)

variable {K : ℕ → ℝ} {B t : ℝ} {m : ℕ}

theorem weight_bdd (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B) (ht : 0 < t) :
    BddAbove (weightSet m K t) := by
  refine ⟨B,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (mul_le_of_le_one_right (hK q hq).1.le
    (pow_le_one₀ (by positivity) (min_le_left _ _))).trans (hK q hq).2

theorem weight_pos (m : ℕ) (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B) (ht : 0 < t) :
    0 < weight m K t :=
  lt_of_lt_of_le (mul_pos (hK 1 one_pos).1 (show 0 < min 1 (t*(↑(1:ℕ)))^m by positivity))
    (le_csSup (weight_bdd hK ht) ⟨1,one_pos,rfl⟩)

theorem weight_choose (m : ℕ) (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B) (ht : 0 < t) :
    ∃ q : ℕ, 0 < q ∧ weight m K t/2 < K q * min 1 (t*q)^m := by
  have hw := weight_pos m hK ht
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := exists_lt_of_lt_csSup
    (show (weightSet m K t).Nonempty from ⟨_,1,one_pos,rfl⟩)
    (show weight m K t/2 < weight m K t by linarith)
  exact ⟨q,hq,he⟩

theorem weight_small {q : ℕ} (hK : ∀ i, 0 < i → 0 < K i ∧ K i ≤ B)
    (ht : 0 < t) (hq : 0 < q) (hsmall : q ≤ 2*m)
    (he : weight m K t/2 < K q * min 1 (t*q)^m) :
    weight m K t ≤ 2*B*(2*(m:ℝ))^m*t^m := by
  have hb : 0 < B := (hK q hq).1.trans_le (hK q hq).2
  have h : K q * min 1 (t*q)^m ≤ B*(t*(2*m))^m := by
    apply mul_le_mul (hK q hq).2 _ (by positivity) hb.le
    exact pow_le_pow_left₀ (by positivity) ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsmall) ht.le)) _
  rw [mul_pow] at h
  linarith

end
end KAM.I.Grid
