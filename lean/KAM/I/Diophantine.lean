import KAM.I.Arithmetic

/-! Equivalence of divisor bounds, the optimal Diophantine constant,
and the restriction on the exponent from Dirichlet approximation. -/

noncomputable section
namespace KAM.I.Strip

def gamma (ω τ : ℝ) : ℝ :=
  ⨅ q : {q : ℕ // 0 < q}, ((q.val:ℝ)^τ * chord ω q.val)

variable {ω τ γ : ℝ}

theorem dioph.le_gamma (h : dioph ω τ γ) : γ ≤ gamma ω τ := by
  apply le_ciInf
  intro q
  have he := h q.val (by exact_mod_cast q.property.ne')
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at he
  exact he

theorem gamma_le (ω τ : ℝ) {q : ℕ} (hq : 0 < q) :
    gamma ω τ ≤ (q:ℝ)^τ * chord ω q := by
  let f : {q : ℕ // 0 < q} → ℝ := fun n => (n.val:ℝ)^τ * chord ω n.val
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact mul_nonneg (by positivity) (norm_nonneg _)
  exact ciInf_le hb ⟨q,hq⟩

theorem dioph_gamma (ω τ : ℝ) : dioph ω τ (gamma ω τ) := by
  intro k hk
  have he := gamma_le ω τ (Int.natAbs_pos.mpr hk)
  rw [abs_cast, chord_abs, mul_comm] at he
  exact he

theorem K_dioph (ω τ : ℝ) (q : ℕ) :
    K ω (2*τ) q = (((q:ℝ)^τ * chord ω q)⁻¹)^2 := by
  rw [K_ratio, mul_inv, mul_pow, div_eq_mul_inv, inv_pow, inv_pow,
    show 2*τ = τ+τ by ring]
  rcases Nat.eq_zero_or_pos q with h|h
  · simp [h,chord,symbol,wave,mode]
  rw [Real.rpow_add (by positivity), ← sq, mul_comm]

theorem dioph.K_bound (hd : dioph ω τ γ) (hg : 0 < γ) (q : ℕ) :
    K ω (2*τ) q ≤ (γ⁻¹)^2 := by
  rcases Nat.eq_zero_or_pos q with h|h
  · rw [h,K_zero]; positivity
  rw [K_dioph]
  have hh := hd.le_gamma.trans (gamma_le ω τ h)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hg.le.trans hh)) (inv_anti₀ hg hh) 2

theorem gamma_pos_of_bdd (hω : Irrational ω)
    (h : BddAbove (Set.range (K ω (2*τ)))) : 0 < gamma ω τ := by
  obtain ⟨B,hB⟩ := h
  have hp : 0 < B := (K_pos hω (2*τ) one_pos).trans_le (hB (Set.mem_range_self 1))
  apply lt_of_lt_of_le (by positivity : 0 < (Real.sqrt B)⁻¹)
  apply le_ciInf
  intro q
  have hh := hB (Set.mem_range_self q.val)
  rw [K_dioph] at hh
  have he : 0 < (q.val:ℝ)^τ * chord ω q.val :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast q.property) _)
      (chord_pos hω (by exact_mod_cast q.property.ne'))
  have hs := le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt hp.le).symm) (Real.sqrt_nonneg B)
  exact (inv_le_iff_one_le_mul₀ (Real.sqrt_pos_of_pos hp)).mpr
    ((inv_le_iff_one_le_mul₀' he).mp hs)

theorem K_bdd_iff (hω : Irrational ω) :
    BddAbove (Set.range (K ω (2*τ))) ↔ 0 < gamma ω τ := by
  refine ⟨gamma_pos_of_bdd hω, fun h => ⟨((gamma ω τ)⁻¹)^2,?_⟩⟩
  rintro _ ⟨q,rfl⟩
  exact (dioph_gamma ω τ).K_bound h q

theorem dirichlet (ω : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X ∧ err ω q ≤ 1 / X := by
  obtain ⟨q,hq,hq',he⟩ := Real.exists_nat_abs_mul_sub_round_le ω (Nat.floor_pos.mpr hX)
  have hx : 0 < X := zero_lt_one.trans_le hX
  refine ⟨q,hq,(Nat.cast_le.mpr hq').trans (Nat.floor_le hx.le),?_⟩
  rw [err, residue, Int.cast_natCast]
  exact he.trans (one_div_le_one_div_of_le hx (Nat.lt_floor_add_one _).le)

theorem dioph.exponent (hd : dioph ω τ γ) (hg : 0 < γ) : 1 ≤ τ := by
  by_contra! h
  let u := max 0 τ
  have hu : 0 ≤ u := le_max_left _ _
  have ht : τ ≤ u := le_max_right _ _
  have hu1 : 0 < 1-u := sub_pos.mpr (max_lt zero_lt_one h)
  let B := 2 * Real.pi / γ
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨X,hX,hX'⟩ : ∃ X : ℝ, 1 ≤ X ∧ B^((1-u)⁻¹) < X :=
    ⟨max 1 (B^((1-u)⁻¹)+1),le_max_left _ _,
      lt_of_lt_of_le (by linarith : B^((1-u)⁻¹) < B^((1-u)⁻¹)+1) (le_max_right _ _)⟩
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hh := Real.rpow_lt_rpow (by positivity) hX' hu1
  rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hu1.ne', Real.rpow_one] at hh
  obtain ⟨q,hq,hqX,he⟩ := dirichlet ω hX
  have hm := hd q (by exact_mod_cast hq.ne')
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hm
  have hq1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hb : (q:ℝ)^τ ≤ X^u :=
    (Real.rpow_le_rpow_of_exponent_le hq1 ht).trans
      (Real.rpow_le_rpow (by positivity) hqX hu)
  have he' := (chord_upper ω q).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hr : γ ≤ 2 * Real.pi * (1/X) * X^u :=
    hm.trans (mul_le_mul he' hb (by positivity) (by positivity))
  apply hh.not_ge
  rw [Real.rpow_sub hx, Real.rpow_one]
  unfold B
  rw [div_le_div_iff₀ (by positivity) hg]
  field_simp at hr
  linarith

theorem K_exponent {A : ℝ} (hω : Irrational ω)
    (h : BddAbove (Set.range (K ω A))) : 2 ≤ A := by
  have h1 : BddAbove (Set.range (K ω (2*(A/2)))) := by rwa [mul_div_cancel₀ _ (by norm_num)]
  have he := (dioph_gamma ω (A/2)).exponent (gamma_pos_of_bdd hω h1)
  linarith

end KAM.I.Strip
