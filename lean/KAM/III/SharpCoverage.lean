import KAM.III.SharpLambda

/-! Quantitative reduction to the finite-budget transition. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile Filter

theorem gain_large :
    ∀ᶠ P : ℝ in atTop, ∀ Q k : ℝ, P^(1.72:ℝ)/2 ≤ Q → 0 < k → k ≤ P^(1.1:ℝ) →
      Q^(2-r)*Profile.K ≤ gain r P Q k := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).eventually
    (eventually_ge_atTop (2:ℝ))
  have hK := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2.806)).eventually
    (eventually_ge_atTop Profile.K)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlarge,hK] with P hp hu hv
  intro Q k hQ hk hx
  have hp' := zero_lt_one.trans_le hp
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have h₀ : P^(1.7:ℝ) ≤ Q := by
    have ht := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ P^(1.7:ℝ))
    rw [← Real.rpow_add hp',show (1.7:ℝ)+0.02=1.72 by norm_num] at ht
    linarith only [hQ,ht]
  have h₁ : Profile.K ≤ P^2*Q^r*k^(-r-2) := by
    apply hv.trans
    apply (Real.rpow_le_rpow_of_exponent_le hp
      (by norm_num [r] : (2.806:ℝ) ≤ 2+1.7*r+1.1*(-r-2))).trans
    rw [Real.rpow_add hp',Real.rpow_add hp',Real.rpow_two,Real.rpow_mul hp'.le,Real.rpow_mul hp'.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h₀ (by norm_num [r])) (by positivity))
      (Real.rpow_le_rpow_of_nonpos hk hx (by norm_num [r])) (by positivity) (by positivity)
  have he : Q^(2-r)*Q^r = Q^2 := by rw [← Real.rpow_add hq,sub_add_cancel,Real.rpow_two]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ Q^(2-r))).trans_eq
  unfold gain
  rw [mul_pow,← he]
  ring

theorem small_radius {P Q : ℝ} (hp : 0 < P) (hq : P^(1.72:ℝ)/2 ≤ Q)
    (ht : 0 < t) (hb : clusterBudget P Q t ≤ P^(0.0001:ℝ)) :
    t ≤ 8*P^(-0.1499:ℝ) := by
  have hq' : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hu := pow_le_pow_left₀ (by positivity) hq 3
  have hv := (mul_le_mul_of_nonneg_left hu ht.le).trans
    ((div_le_iff₀ (by positivity : 0 < P^r)).mp hb)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (P^(1.72:ℝ)/2)^3)).mp
  apply hv.trans_eq
  rw [div_pow,← Real.rpow_natCast (P^(1.72:ℝ)) 3,← Real.rpow_mul hp.le,
    ← Real.rpow_add hp]
  have he := Real.rpow_add hp (-0.1499) ((1.72:ℝ)*((3:ℕ):ℝ))
  rw [show -0.1499+(1.72:ℝ)*((3:ℕ):ℝ) = (0.0001:ℝ)+r by norm_num [r]] at he
  rw [he]
  ring

def Replacement (P Q N : ℕ) (t A : ℝ) :=
  (Q:ℝ)^(2-r)*Profile.K ≤ lambda P Q N t*(1+A*error P)

theorem replace_late (h : SparsePairs hw) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop, ∀ (N : ℕ) (t : ℝ), 0 < t →
      Replacement (h.P j) (h.Q j) N t A ∨
      ((h.P j:ℝ)^(1.1:ℝ) ≤ (N:ℝ)+1 ∧ clusterBudget (h.P j) (h.Q j) t ≤ (h.P j:ℝ)^(0.0001:ℝ)
        ∧ t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) := by
  obtain ⟨A,hA,hh⟩ := large_transition_replacement
  refine ⟨A,hA,?_⟩
  filter_upwards [(Flow.p_top h).eventually gain_large] with j hj
  intro N t ht
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hΛ := lambda_pos hp hq N t
  have hx := error_pos hp
  rcases le_or_gt ((N:ℝ)+1) ((h.P j:ℝ)^(1.1:ℝ)) with hk|hk
  · exact Or.inl ((hj _ _ (h.Q_bounds j).1 (by positivity) hk).trans
      ((show gain r (h.P j) (h.Q j) ((N:ℝ)+1) ≤ lambda (h.P j) (h.Q j) N t from
        le_max_left _ _).trans (le_mul_of_one_le_right hΛ.le
          (le_add_of_nonneg_right (mul_nonneg hA hx.le)))))
  rcases le_or_gt (clusterBudget (h.P j) (h.Q j) t) ((h.P j:ℝ)^(0.0001:ℝ)) with hb|hb
  · exact Or.inr ⟨hk.le,hb,small_radius (Nat.cast_pos.mpr hp) (h.Q_bounds j).1 ht hb⟩
  left
  apply (mul_le_mul_of_nonneg_left (hh (Nat.one_le_cast.mpr hp) hb.le) (by positivity :
    0 ≤ (h.Q j:ℝ)^(2-r))).trans
  rw [mul_comm (1+A*_ : ℝ),← mul_assoc,mul_comm ((h.Q j:ℝ)^(2-r))]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end KAM.III.Sharp
