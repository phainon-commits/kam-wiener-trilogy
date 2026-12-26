import KAM.I.FormalUnique

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

noncomputable def picard (z : ℂˣ) (a : ℂ) (k : Fin n → ℤ)
    (u : Modes (Jet ℂ n)) : Modes (Jet ℂ n) :=
  multiplier (fun i : ℤ => embedScalar n
    (if i=0 then 0 else (((z^i : ℂˣ) : ℂ)-1)⁻¹ * (1-((z^(-i) : ℂˣ) : ℂ))⁻¹))
    (forceCompose n k a (n+1) u)

theorem picard_inverse_form (z : ℂˣ) (a : ℂ) (k : Fin n → ℤ) (u : Modes (Jet ℂ n)) :
    picard z a k u = offZeroInverse (fun i : ℤ =>
      embedScalar n ((((z^i : ℂˣ) : ℂ)-1)⁻¹) *
      embedScalar n ((1-((z^(-i) : ℂˣ) : ℂ))⁻¹)) (forceCompose n k a (n+1) u) := by
  unfold picard offZeroInverse
  apply AddMonoidAlgebra.coeff_injective
  ext i
  simp only [multiplier_coeff]
  split_ifs <;> simp only [map_zero,map_mul]

theorem FormalSolution.picard_fixed {z : ℂˣ} {a : ℂ} {k : Fin n → ℤ}
    (hrot : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1)
    (u : FormalSolution z a n k) : picard z a k u.u = u.u := by
  rw [picard_inverse_form, ← u.exact_equation]
  rw [(scalarCharacter z n).inverse_delta _ _
    (unit_forward_inverse (embedScalar n) z hrot)
    (unit_backward_inverse (embedScalar n) z hrot)]
  simp [project, u.mean_zero]

theorem HasMomentum.exp_embed {k : Fin n → ℤ} {u : Modes (Jet ℂ n)}
    (h : HasMomentum k u) (μ : ℂ) (N : ℕ) :
    HasMomentum k (jetExp (expCoefficients (embedScalar n) μ) N u) := by
  unfold jetExp expCoefficients
  exact hasMomentum_sum _ _ _ (fun p _ => (hasMomentum_scalar k _).mul (h.pow p))

theorem HasMomentum.picard_closed {z : ℂˣ} {a : ℂ} {k : Fin n → ℤ}
    {u : Modes (Jet ℂ n)} (h : HasMomentum k u) :
    HasMomentum k (picard z a k u) := by
  unfold picard forceCompose compose
  apply HasMomentum.embed_multiplier
  exact hasMomentum_sum _ _ _ (fun i _ => (hasMomentum_wave k i).mul (h.exp_embed _ _))

/-- The actual labelled response is a finite Picard iterate at zero. -/
theorem FormalSolution.eq_picard_iterate {z : ℂˣ} {a : ℂ} {k : Fin n → ℤ}
    (hr : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1)
    (u : FormalSolution z a n k) :
    u.u = (picard z a k)^[n+1] 0 := by
  let φ : ℂ →+* Jet ℂ n := embedScalar n
  let I := offZeroInverse (fun i : ℤ =>
    φ ((((z^i : ℂˣ) : ℂ)-1)⁻¹) * φ ((1-((z^(-i) : ℂˣ) : ℂ))⁻¹))
  let v := fun j : ℕ => (picard z a k)^[j] 0
  let A := fun j (i : Fin n) => I.comp (multiplication
    (AddMonoidAlgebra.single (k i) 1 *
      jetExpQuotient (expCoefficients φ (a*(k i : ℂ))) (n+1) u.u (v j)))
  have hv (j : ℕ) : u.u-v (j+1) = ∑ i, label n i • A j i (u.u-v j) := by
    have hstep : v (j+1)=picard z a k (v j) := Function.iterate_succ_apply' _ _ _
    calc
      _ = picard z a k u.u-picard z a k (v j) := by rw [hstep,u.picard_fixed hr]
      _ = _ := by
        rw [picard_inverse_form,picard_inverse_form, ← map_sub]
        unfold forceCompose compose
        rw [← Finset.sum_sub_distrib, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub, jetExp_sub_factor]
        have hw : wave n k i = label n i • AddMonoidAlgebra.single (k i) 1 := by
          rw [Algebra.smul_def, scalar_single, AddMonoidAlgebra.single_mul_single,
            zero_add,mul_one]
          rfl
        rw [hw, smul_mul_assoc, ← mul_assoc, map_smul]
        rfl
  have hz := squarezero_labels_iterated_zero (label n) A (label_sq n)
    (fun j => u.u-v j) hv
  simpa only [Fintype.card_fin,sub_eq_zero] using hz

theorem FormalSolution.hasMomentum {z : ℂˣ} {a : ℂ} {k : Fin n → ℤ}
    (hr : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1)
    (u : FormalSolution z a n k) : HasMomentum k u.u := by
  rw [u.eq_picard_iterate hr]
  have h (j : ℕ) : HasMomentum k ((picard z a k)^[j] 0) := by
    induction j with
    | zero => exact hasMomentum_zero k
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.picard_closed
  exact h _

end KAM.I.Coeff.Laurent
