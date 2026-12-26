import KAM.I.ShellRowsJetTime
/-! Substitution of the common nilpotent scalar into time coefficients. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff.Laurent
open Strip (spike conv mode)
open KAM.I.Jet

variable {n : ℕ} {a b : Coeffs}

theorem finite.sum {ι : Type*} (s : Finset ι) (a : ι → Coeffs) (ha : ∀ i, finite (a i)) :
    finite (∑ i ∈ s, a i) := by
  intro j
  rw [Finset.sum_apply]
  exact FiniteModes.sum _ _ (fun i => ha i j)

theorem sub_sum {ι : Type*} (T : RingAt n) (d : ℕ)
    (s : Finset ι) (a : ι → Coeffs) (ha : ∀ i, finite (a i)) :
    sub T d (∑ i ∈ s, a i) = ∑ i ∈ s, sub T d (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,sub_series];simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,
      sub_add _ _ (ha i) (finite.sum s a ha),ih]

def polynomial (F : Finset ℤ) (f : Strip.Seq) (U : RingAt n) : RingAt n :=
  ∑ q ∈ F, AddMonoidAlgebra.single q (clock n * embedScalar n (f q)) *
    Coeff.jetExp (expCoefficients (embedScalar n) (mode q)) (n+1) U

theorem sub_composition (F : Finset ℤ) (f : Strip.Seq) (ha : finite a) (h₀ : a 0 = 0) :
    time n * sub (time n) n (composition F f a n) =
      polynomial F f (sub (time n) (n+1) a) := by
  have hx : time n * time n ^ n = 0 := by rw [← pow_succ',time_nil]
  have hw : ∀ q, finite (waveCoeff f a n q) := by
    intro q j
    exact (FiniteModes.spike_finite _ _).mul
      (FiniteModes.exp (a := mode q • a) (fun i => (ha i).scale _) _ _ _)
  rw [composition,sub_sum _ _ _ _ hw,Finset.mul_sum,polynomial]
  apply Finset.sum_congr rfl
  intro q _
  rw [sub_wave _ _ _ n hx ha h₀ (sub_trunc (time n) (time n) n hx a).symm]
  have hm : time n * AddMonoidAlgebra.single q (embedScalar n (f q)) =
      AddMonoidAlgebra.single q (clock n * embedScalar n (f q)) := by
    rw [time,scalar_single,AddMonoidAlgebra.single_mul_single,zero_add]
  rw [← hm,← mul_assoc]
  have hz : time n * sub (time n) (n+1) a ^ n = 0 := by
    rw [sub_step,h₀,atom_zero,zero_add,mul_pow,← mul_assoc,hx,zero_mul]
  rw [Coeff.jetExp, Coeff.jetExp, Finset.sum_range_succ, mul_add]
  symm
  rw [add_eq_left]
  rw [mul_left_comm,mul_assoc (time n),mul_left_comm (time n),hz,mul_zero,mul_zero]

end KAM.I.Shell.Temporal
