import KAM.I.FormalMomentumClosure
import KAM.I.FormalExistence
import KAM.I.FormalNilpotentLinear

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

def powerQuotient (u v : K) : ℕ → K
  | 0 => 0
  | n+1 => u*powerQuotient u v n + v^n

theorem power_sub_factor (u v : K) (n : ℕ) :
    u^n-v^n = (u-v)*powerQuotient u v n := by
  induction n with
  | zero => simp [powerQuotient]
  | succ n ih =>
    calc
      _ = u*(u^n-v^n)+(u-v)*v^n := by rw [pow_succ,pow_succ]; ring
      _ = _ := by rw [ih,powerQuotient]; ring

noncomputable def jetExpQuotient (c : ℕ → K) (N : ℕ) (u v : Modes K) : Modes K :=
  ∑ n ∈ Finset.range N, algebraMap K (Modes K) (c n)*powerQuotient u v n

theorem jetExp_sub_factor (c : ℕ → K) (N : ℕ) (u v : Modes K) :
    jetExp c N u-jetExp c N v = jetExpQuotient c N u v*(u-v) := by
  rw [jetExp, jetExp, jetExpQuotient, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_sub, power_sub_factor]
  ring

theorem multiplier_comp (s a : ℤ → K) (f : Modes K) :
    multiplier s (multiplier a f) = multiplier (fun i => s i*a i) f := by
  apply AddMonoidAlgebra.coeff_injective
  ext i
  simp only [multiplier_coeff, mul_assoc]

theorem Character.delta_mul_symbol (z : Character K) (f : Modes K) :
    z.delta f = multiplier (fun k => (1-z.phase (-k))*(z.phase k-1)) f := by
  rw [Character.delta, LinearMap.comp_apply, z.plus_mul_symbol, z.minus_mul_symbol,
    multiplier_comp]

theorem Character.inverse_delta (z : Character K) (a b : ℤ → K)
    (hP : ∀ k ≠ 0, (z.phase k-1)*a k=1)
    (hM : ∀ k ≠ 0, (1-z.phase (-k))*b k=1)
    (f : Modes K) :
    offZeroInverse (fun k => a k*b k) (z.delta f) = project mean f := by
  rw [z.delta_mul_symbol]
  have hp (k : ℤ) (hk : k ≠ 0) :
      ((1-z.phase (-k))*(z.phase k-1))*(a k*b k)=1 := by
    calc
      _ = ((z.phase k-1)*a k)*((1-z.phase (-k))*b k) := by ring
      _ = _ := by rw [hP k hk,hM k hk,one_mul]
  rw [← multiplier_inv_project _ _ hp f]
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [offZeroInverse, multiplier_coeff]
  ring


/-- The zero-mean condition fixes the formal response uniquely, by
nilpotence of the independent labels. -/
theorem FormalSolution.unique {z : ℂˣ} {a : ℂ} {n : ℕ} {k : Fin n → ℤ}
    (hrot : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1)
    (u v : FormalSolution z a n k) : u.u=v.u := by
  let zₙ := scalarCharacter z n
  let φ : ℂ →+* Jet ℂ n := embedScalar n
  let inv := offZeroInverse (fun i : ℤ =>
    φ ((((z^i : ℂˣ) : ℂ)-1)⁻¹) * φ ((1-((z^(-i) : ℂˣ) : ℂ))⁻¹))
  let w := u.u-v.u
  have hm : mean w=0 := by
    change mean (u.u-v.u)=0
    rw [map_sub,u.mean_zero,v.mean_zero,sub_zero]
  have he : zₙ.delta w =
      forceCompose n k a (n+1) u.u - forceCompose n k a (n+1) v.u := by
    change zₙ.delta (u.u-v.u) = _
    rw [map_sub,u.exact_equation,v.exact_equation]
  have hinv : inv (zₙ.delta w)=w := by
    rw [show inv (zₙ.delta w) = project mean w from
      zₙ.inverse_delta _ _ (unit_forward_inverse φ z hrot) (unit_backward_inverse φ z hrot) w]
    simp [project, hm]
  let aOp := fun i : Fin n => inv.comp (multiplication
    (AddMonoidAlgebra.single (k i) 1 *
      jetExpQuotient (expCoefficients φ (a*(k i : ℂ))) (n+1) u.u v.u))
  have hW : w = ∑ i, label n i • aOp i w := by
    calc
      w = inv (zₙ.delta w) := hinv.symm
      _ = _ := by
        rw [he]
        unfold forceCompose compose
        rw [← Finset.sum_sub_distrib, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub, jetExp_sub_factor]
        have hWave : wave n k i = label n i • AddMonoidAlgebra.single (k i) 1 := by
          rw [Algebra.smul_def, scalar_single, AddMonoidAlgebra.single_mul_single,
            zero_add, mul_one]
          rfl
        rw [hWave, smul_mul_assoc, ← mul_assoc, map_smul]
        rfl
  exact sub_eq_zero.mp (squarezero_labels_fixed_zero _ aOp (label_sq n) w hW)

end KAM.I.Coeff.Laurent

