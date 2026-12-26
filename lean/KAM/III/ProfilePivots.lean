import KAM.III.Profile

/-! Soundness of symmetric elimination for the real signed-edge form. -/
noncomputable section
namespace KAM.III.Profile

def quadratic (n : ℕ) (a : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i j * x i * x j

def schur (a : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  a (i+1) (j+1) - a (i+1) 0 * a 0 (j+1) / a 0 0

theorem schur_symmetric {a : ℕ → ℕ → ℝ} (ha : ∀ i j, a i j = a j i) (i j : ℕ) :
    schur a i j = schur a j i := by
  unfold schur
  rw [ha (i+1) (j+1),ha (i+1) 0,ha 0 (j+1),mul_comm (a 0 (i+1)) (a (j+1) 0)]

theorem quadratic_schur {n : ℕ} {a : ℕ → ℕ → ℝ} (ha : ∀ i j, a i j = a j i)
    (h0 : a 0 0 ≠ 0) (x : ℕ → ℝ) :
    quadratic (n+1) a x =
      a 0 0*(x 0 + (∑ i ∈ Finset.range n, a 0 (i+1)*x (i+1))/a 0 0)^2 +
        quadratic n (schur a) (fun i => x (i+1)) := by
  let S := Finset.range n
  let r := fun i => a 0 (i+1)*x (i+1)
  let R := ∑ i ∈ S, r i
  let E := ∑ i ∈ S, ∑ j ∈ S, a (i+1) (j+1)*x (i+1)*x (j+1)
  have hu : (∑ j ∈ S, a 0 (j+1)*x 0*x (j+1)) = x 0*R := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold r; ring
  have hv : (∑ i ∈ S, a (i+1) 0*x (i+1)*x 0) = x 0*R := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ha (i+1) 0]; unfold r; ring
  have hsplit : quadratic (n+1) a x = a 0 0*x 0*x 0 + (x 0*R) + x 0*R + E := by
    unfold quadratic
    simp only [Finset.sum_range_succ', Finset.sum_add_distrib]
    change E + (∑ j ∈ S, a 0 (j+1)*x 0*x (j+1)) +
      ((∑ i ∈ S, a (i+1) 0*x (i+1)*x 0) + a 0 0*x 0*x 0) = _
    rw [hu,hv]
    ring
  have hprod : (∑ i ∈ S, ∑ j ∈ S, r i*r j/a 0 0) = R^2 / a 0 0 := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    exact congrArg (fun t : ℝ => t/a 0 0) (by change R*R = R^2; ring)
  have hquad : quadratic n (schur a) (fun i => x (i+1)) = E-R^2/a 0 0 := by
    unfold quadratic
    have h (i j : ℕ) :
        schur a i j*x (i+1)*x (j+1) =
          a (i+1) (j+1)*x (i+1)*x (j+1)-r i*r j/a 0 0 := by
      rw [schur,ha (i+1) 0]
      unfold r
      ring
    simp_rw [h,Finset.sum_sub_distrib]
    change E-(∑ i ∈ S, ∑ j ∈ S, r i*r j/a 0 0) = _
    rw [hprod]
  rw [hsplit,hquad]
  field_simp [h0]
  ring

inductive PositivePivots : ℕ → (ℕ → ℕ → ℝ) → Prop
  | zero (a) : PositivePivots 0 a
  | succ {n a} : 0 < a 0 0 → PositivePivots n (schur a) → PositivePivots (n+1) a

theorem quadratic_nonneg {n : ℕ} {a : ℕ → ℕ → ℝ} (hp : PositivePivots n a)
    (ha : ∀ i j, a i j = a j i) (x : ℕ → ℝ) : 0 ≤ quadratic n a x := by
  induction hp generalizing x with
  | zero a => simp [quadratic]
  | succ h0 _ ih =>
    rw [quadratic_schur ha h0.ne']
    exact add_nonneg (mul_nonneg h0.le (sq_nonneg _)) (ih (schur_symmetric ha) _)

end KAM.III.Profile
