import KAM.I.SaturationTail

/-! Saturation at min(m,A+2). The proof compares individual terms,
with witnesses uniform in t. -/
noncomputable section
namespace KAM.I.CF
open KAM.I.Strip KAM.I.Envelope

variable {ω A x t : ℝ} {m : ℕ}

def fitTerm (A t : ℝ) (m : ℕ) (u : Pair ω) : ℝ :=
  u.W A * (cut t u.q)^(min (m:ℝ) (A+2))

theorem prod_cut {x y p : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (m : ℕ) :
    (min 1 (y/x))^p * (min 1 (t*x))^m ≤ (min 1 (t*y))^min (m:ℝ) p := by
  have ha : 0 < min 1 (y/x) := by positivity
  have hb : 0 ≤ min 1 (t*x) := by positivity
  have he : 0 ≤ min (m:ℝ) p := by positivity
  have hab : min 1 (y/x)*min 1 (t*x) ≤ min 1 (t*y) := by
    apply le_min
    · exact (mul_le_of_le_one_right ha.le (min_le_left _ _)).trans (min_le_left _ _)
    apply (mul_le_mul (min_le_right _ _) (min_le_right _ _) hb (by positivity)).trans_eq
    field_simp
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg ha.le hb) hab he)
  rw [Real.mul_rpow ha.le hb, ← Real.rpow_natCast _ m]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_ge ha (min_le_left _ _) (min_le_right _ _)
  · rcases hb.eq_or_lt with hz|hb
    · rw [← hz]
      rcases Nat.eq_zero_or_pos m with h|h
      · simp [h, min_eq_left hp]
      rw [Real.zero_rpow (by exact_mod_cast h.ne')]
      positivity
    exact Real.rpow_le_rpow_of_exponent_ge hb (min_le_left _ _) (min_le_left _ _)

theorem fit_upper (hω : Irrational ω) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (m : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ i : Index hω, K ω A k * cut t k ^ m ≤ 2^A * fitTerm A t m (cell hω i) := by
  have hx : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨i,hi⟩ := tail_upper hω hA hx (le_refl (k:ℝ))
  refine ⟨i,?_⟩
  let u := cell hω i
  apply (mul_le_mul_of_nonneg_right hi (pow_nonneg (cut_nonneg ht k) m)).trans
  rw [tailTerm,fitTerm,mul_assoc, mul_assoc (Pair.W _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (prod_cut (by positivity : 0 ≤ A+2) ht hx u.qpos m)
      (u.W_pos A).le) (by positivity)

theorem fit_choice (u : Pair ω) (A : ℝ) (m : ℕ) (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ fitTerm A t m u = tailTerm A x u * (min 1 (t*x))^m := by
  rcases le_total (m:ℝ) (A+2) with h|h
  · refine ⟨u.q,u.qpos,?_⟩
    rw [fitTerm,tailTerm,min_eq_left h,Real.rpow_natCast,cut,div_self u.qpos.ne',
      min_self,Real.one_rpow,mul_one]
  · refine ⟨1/t,by positivity,?_⟩
    rw [fitTerm,tailTerm,min_eq_right h,cut, one_div, div_inv_eq_mul,
      mul_inv_cancel₀ ht.ne', min_self,one_pow,mul_one,mul_comm t]

theorem fit_lower (hω : Irrational ω) (hA : 0 ≤ A) (ht : 0 < t)
    (m : ℕ) (i : Index hω) :
    ∃ k : ℕ, 0 < k ∧ fitTerm A t m (cell hω i) ≤ tailCost A * (K ω A k * cut t k ^ m) := by
  obtain ⟨x,hx,he⟩ := fit_choice (cell hω i) A m ht
  obtain ⟨k,hk,hk'⟩ := tail_lower hω hA hx i
  refine ⟨k, Nat.cast_pos.mp (hx.trans_le hk),?_⟩
  rw [he,← mul_assoc]
  exact mul_le_mul hk' (pow_le_pow_left₀ (by positivity)
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left hk ht.le)) m) (by positivity)
    (mul_nonneg (tailCost_pos A).le (K_nonneg _ _ _))

theorem unmodified (hω : Irrational ω) (ht : 0 ≤ t) (hm : (m:ℝ) ≤ A)
    {k : ℕ} (hk : 0 < k) :
    ∃ i : Index hω,
    K ω A k * cut t k ^ m ≤ K ω A (cell hω i).q * cut t (cell hω i).q ^ m := by
  obtain ⟨n,hl,hr⟩ := bracket hω hk
  let u := pair hω n
  have hq : u.q < u.Q := lt_of_le_of_lt hl hr
  refine ⟨⟨n,hq⟩,?_⟩
  have ha := (Nat.cast_nonneg m).trans hm
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd := u.chord_best hq hk hr
  have hq0 : 0 < chord ω u.q :=
    chord_pos hω (by exact_mod_cast (show 0 < u.q from u.hq).ne')
  have hw := prod_cut ha ht hk0 u.qpos m
  rw [min_eq_right ((div_le_one hk0).mpr (Nat.cast_le.mpr (show u.q ≤ k from hl))),min_eq_left hm,
    Real.rpow_natCast, Real.div_rpow u.qpos.le hk0.le] at hw
  change K ω A k * cut t k ^ m ≤ K ω A u.q * cut t u.q ^ m
  have hw' : cut t k^m / (k:ℝ)^A ≤ cut t u.q^m / (u.q:ℝ)^A := by
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos u.qpos _)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hw
    simpa only [cut,mul_comm] using hw
  rw [K_ratio,K_ratio,div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc _ (cut t u.q ^ m)]
  exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (hq0.le.trans hd))
    (inv_anti₀ hq0 hd) 2) hw' (div_nonneg (pow_nonneg (cut_nonneg ht _) _) (by positivity))
      (sq_nonneg _)

end KAM.I.CF
