import KAM.I.CoeffLaurent
import KAM.I.CoeffSolve

namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

/-- A character of the integer Fourier lattice. The inverse character is
obtained by replacing the index by its negative. -/
structure Character (K : Type*) [CommRing K] where
  phase : ℤ → K
  zero : phase 0 = 1
  add : ∀ k l, phase (k+l) = phase k * phase l

noncomputable def Character.shift (z : Character K) : Modes K →ₗ[K] Modes K :=
  multiplier z.phase

def Character.backward (z : Character K) : Character K where
  phase k := z.phase (-k)
  zero := by simpa using z.zero
  add k l := by rw [neg_add, z.add]

theorem Character.shift_mul (z : Character K) (f g : Modes K) :
    z.shift (f*g) = z.shift f * z.shift g := by
  induction f using mode_induction with
  | zero => simp
  | add f1 f2 h1 h2 => simp only [add_mul, map_add, h1, h2]
  | single k a =>
    induction g using mode_induction with
    | zero => simp
    | add g1 g2 h1 h2 => simp only [mul_add, map_add, h1, h2]
    | single l b =>
      simp only [Character.shift, multiplier_single, AddMonoidAlgebra.single_mul_single, z.add]
      congr 1
      ring

theorem Character.shift_one (z : Character K) : z.shift (1 : Modes K) = 1 := by
  change multiplier z.phase (AddMonoidAlgebra.single 0 1) =
    AddMonoidAlgebra.single 0 1
  rw [multiplier_single, z.zero, one_mul]

theorem Character.shift_backward (z : Character K) (f : Modes K) :
    z.shift (z.backward.shift f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [Character.shift, Character.backward, multiplier_coeff, ← mul_assoc]
  rw [← z.add, add_neg_cancel, z.zero, one_mul]

theorem Character.backward_shift (z : Character K) (f : Modes K) :
    z.backward.shift (z.shift f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [Character.shift, Character.backward, multiplier_coeff, ← mul_assoc]
  rw [← z.add, neg_add_cancel, z.zero, one_mul]

theorem scalar_single (a : K) : algebraMap K (Modes K) a = AddMonoidAlgebra.single 0 a := rfl

noncomputable def offZeroInverse (a : ℤ → K) : Modes K →ₗ[K] Modes K :=
  multiplier (fun k => if k = 0 then 0 else a k)

theorem multiplier_inv_project (s a : ℤ → K) (ha : ∀ k ≠ 0, s k*a k=1) (f : Modes K) :
    multiplier s (offZeroInverse a f) = project mean f := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  by_cases hk : k = 0
  · subst k
    simp [offZeroInverse, project, scalar_single]
  · simp only [offZeroInverse, multiplier_coeff, if_neg hk, ← mul_assoc, ha k hk, one_mul,
      project, scalar_single, mean_apply, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_single, Finsupp.sub_apply, Finsupp.single_eq_of_ne hk, sub_zero]

theorem multiplier_constant (s : ℤ → K) (hs : s 0 = 0) (c : K) :
    multiplier s (algebraMap K (Modes K) c) = 0 := by
  rw [scalar_single, multiplier_single, hs, zero_mul, AddMonoidAlgebra.single_zero]

theorem multiplier_mean (s : ℤ → K) (hs : s 0 = 0) (f : Modes K) :
    mean (multiplier s f) = 0 := by simp [hs]

theorem multiplier_kernel (s a : ℤ → K) (ha : ∀ k ≠ 0, s k*a k=1)
    (f : Modes K) (hf : multiplier s f = 0) :
    f = algebraMap K (Modes K) (mean f) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  by_cases hk : k = 0
  · subst k
    simp [scalar_single]
  · have he : s k*f.coeff k = 0 := by
      simpa using congrArg (fun h : Modes K => h.coeff k) hf
    have h := congrArg (fun y => a k*y) he
    rw [← mul_assoc, mul_comm (a k), ha k hk, one_mul, mul_zero] at h
    rw [scalar_single,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hk]
    exact h

end KAM.I.Coeff.Laurent

