import KAM.I.FormalMarked
import KAM.I.CoeffLabels

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

theorem jetExp_marked_shift (c : ℕ → K) (μ : K) (hc : ∀ n, c (n+1)*(n+1 : K)=μ*c n)
    (N : ℕ) (u v t : Modes K) (ht : t*t=0) :
    jetExp c (N+1) (u+t*v) =
      jetExp c (N+1) u + t*v*(algebraMap K (Modes K) μ*jetExp c N u) := by
  change truncatedEval (fun n => algebraMap K (Modes K) (c n)) (N+1) (u+t*v) =
    _ + t*v*_
  rw [marked_eval _ _ _ _ _ ht]
  congr 2
  unfold truncatedDerivative jetExp
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  have hh := congrArg (algebraMap K (Modes K)) (hc n)
  simp only [map_mul, map_add, map_natCast, map_one] at hh
  simp only [Nat.succ_sub_one, Nat.cast_succ, hh, mul_assoc]

theorem compose_marked_shift {J : Type*} [Fintype J] (e : J → Modes K)
    (c : J → ℕ → K) (μ : J → K)
    (hc : ∀ i n, c i (n+1)*(n+1 : K)=μ i*c i n)
    (N : ℕ) (u v t : Modes K) (ht : t*t=0) :
    compose J e c (N+1) (u+t*v) =
      compose J e c (N+1) u + t*(potential J e c μ N u*v) := by
  unfold compose potential
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [jetExp_marked_shift _ _ (hc i) N u v t ht]
  ring

/-- Exact nonlinear extension by one independent square-zero force label.
The old force is represented by an exact Laurent solution through order
N. The Jacobi equation supplied here is solved by markedSolution_spec. -/
theorem extend_exact {J : Type*} [Fintype J] (z : Character K)
    (e : J → Modes K) (c : J → ℕ → K) (μ : J → K)
    (hc : ∀ i n, c i (n+1)*(n+1 : K)=μ i*c i n)
    (g : Modes K) (cnew : ℕ → K) (μnew t : K)
    (hcnew : ∀ n, cnew (n+1)*(n+1 : K)=μnew*cnew n)
    (ht : t*t=0) (N : ℕ) (u v : Modes K) (hn : u^N=0)
    (old : z.delta u = compose J e c (N+1) u)
    (new : z.jacobi (potential J e c μ N u) v = g*jetExp cnew N u) :
    z.delta (u+t • v) =
      compose J e c (N+1) (u+t • v) + t • (g*jetExp cnew (N+1) (u+t • v)) := by
  have ht' : algebraMap K (Modes K) t * algebraMap K (Modes K) t = 0 := by
    rw [← map_mul, ht, map_zero]
  have hδ : z.delta v = potential J e c μ N u*v + g*jetExp cnew N u := by
    change z.delta v - potential J e c μ N u*v = g*jetExp cnew N u at new
    simpa [add_comm] using (sub_eq_iff_eq_add.mp new)
  rw [map_add, map_smul, old, hδ]
  simp only [Algebra.smul_def]
  rw [compose_marked_shift e c μ hc N u v _ ht',
    jetExp_marked_shift cnew μnew hcnew N u v _ ht',
    jetExp_stable cnew N u hn]
  have hzero : algebraMap K (Modes K) t *
      (g*(algebraMap K (Modes K) t*v*(algebraMap K (Modes K) μnew*jetExp cnew N u))) = 0 := by
    calc
      _ = (algebraMap K (Modes K) t*algebraMap K (Modes K) t) *
            (g*(v*(algebraMap K (Modes K) μnew*jetExp cnew N u))) := by ring
      _ = 0 := by rw [ht', zero_mul]
  rw [mul_add g]
  simp only [mul_add, hzero, add_zero]
  ring

end KAM.I.Coeff.Laurent

