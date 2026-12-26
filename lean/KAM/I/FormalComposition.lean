import KAM.I.FormalJacobi
import KAM.I.FormalExp

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

theorem derivative_multiplier_comm (a : K) (m : ℤ → K) (f : Modes K) :
    derivative a (multiplier m f) = multiplier m (derivative a f) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [derivative, multiplier_coeff]
  ring

theorem Character.delta_comm_derivative (z : Character K) (a : K) (f : Modes K) :
    z.delta (derivative a f) = derivative a (z.delta f) := by
  simp only [Character.delta_apply, map_sub, map_add, Character.shift]
  rw [derivative_multiplier_comm, derivative_multiplier_comm]
  have hu : derivative a (2*f) = 2 * derivative a f := by
    simpa only [two_mul] using map_add (derivative a) f f
  rw [hu]

theorem Character.delta_one (z : Character K) : z.delta (1 : Modes K) = 0 := by
  rw [z.delta_apply, z.shift_one, z.backward.shift_one]
  ring

/-- Formal force composition of a finite family of Fourier waves. -/
noncomputable def compose (J : Type*) [Fintype J] (e : J → Modes K) (c : J → ℕ → K)
    (N : ℕ) (u : Modes K) : Modes K :=
  ∑ i, e i * jetExp (c i) N u

/-- Composed derivative of the force, measured in the Fourier variable. -/
noncomputable def potential (J : Type*) [Fintype J] (e : J → Modes K) (c : J → ℕ → K)
    (μ : J → K) (N : ℕ) (u : Modes K) : Modes K :=
  ∑ i, algebraMap K (Modes K) (μ i) * e i * jetExp (c i) N u

theorem composition_derivative {J : Type*} [Fintype J]
    (a : K) (e : J → Modes K) (c : J → ℕ → K) (μ : J → K)
    (he : ∀ i, derivative a (e i) = algebraMap K (Modes K) (μ i) * e i)
    (hc : ∀ i n, c i (n+1)*(n+1 : K)=μ i*c i n)
    (N : ℕ) (u : Modes K) (hn : u^N=0) :
    derivative a (compose J e c N u) = potential J e c μ N u * (1+derivative a u) := by
  unfold compose potential
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← jetExp_stable (c i) N u hn]
  rw [derivative_product, he, jetExp_derivative _ (derivative_one a)
    (derivative_product a) (c i) (μ i) (hc i), jetExp_stable (c i) N u hn]
  ring

/-- The differentiated exact force equation supplies the kernel element
needed by the concrete Jacobi factorization. -/
theorem slope_kernel {J : Type*} [Fintype J] (z : Character K)
    (a : K) (e : J → Modes K) (c : J → ℕ → K) (μ : J → K)
    (he : ∀ i, derivative a (e i) = algebraMap K (Modes K) (μ i) * e i)
    (hc : ∀ i n, c i (n+1)*(n+1 : K)=μ i*c i n)
    (N : ℕ) (u : Modes K) (hn : u^N=0)
    (sol : z.delta u = compose J e c N u) :
    z.delta (1+derivative a u) = potential J e c μ N u * (1+derivative a u) := by
  rw [map_add, z.delta_one, zero_add, z.delta_comm_derivative, sol,
    composition_derivative a e c μ he hc N u hn]

end KAM.I.Coeff.Laurent

