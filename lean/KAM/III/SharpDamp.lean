import KAM.III.SharpApprox
import KAM.II.TransferDamp

/-! Weighted coefficient tests against a damped inverse-square prefix. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def decayFactor := 2^r * decayCost r (1/1024)

theorem decayFactor_pos : 0 < decayFactor := by
  have := decayCost_pos (by norm_num [r] : 0 ≤ r) (by norm_num : (0:ℝ) < 1/1024)
  unfold decayFactor
  positivity

theorem flat_damp (ω : ℝ) (L : ℕ) (F : Strip.Seq) (i : ℤ) :
    ‖flat ω F i‖ = (damp ω (tiny L) i)^2 * mass (2*tiny L) F i := by
  have he : weight (-(tiny L)) i ^ 2 * weight (2*tiny L) i = 1 := by
    rw [sq,← weight_split,← weight_split,show -(tiny L) + -(tiny L) + 2*tiny L = 0 by ring,
      weight_real]
  rw [flat_norm,damp,mul_pow,mass,mul_assoc,← mul_assoc (weight _ i ^ 2),he,one_mul]

theorem damped_sum (hl : 0 < L) (hp : PrefixMajorant ω L M r)
    (s : Finset ℤ) {a : ℤ → ℝ} (hA : 0 ≤ A)
    (hb : ∀ i ∈ s, a i * mass (2*tiny L) F i ≤ A) :
    ∑ i ∈ s, a i * ‖flat ω F i‖ ≤ M^2 * decayFactor * A := by
  have hr : 0 ≤ r := by norm_num [r]
  have ht := (prefix_block hr hl hp).damped hr (by norm_num : (0:ℝ) < 1/1024)
    (by positivity) (by positivity) le_rfl s (fun _ _ => trivial)
  rw [decayFactor,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hA)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [flat_damp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)

theorem damped_mass (hl : 0 < L) (hp : PrefixMajorant ω L M r)
    (s : Finset ℤ) (hA : 0 ≤ A) (hb : ∀ i ∈ s, mass (2*tiny L) F i ≤ A) :
    ∑ i ∈ s, ‖flat ω F i‖ ≤ M^2 * decayFactor * A := by
  simpa only [one_mul] using damped_sum hl hp s (a:=fun _ => 1) hA
    (fun i hi => (one_mul _).le.trans (hb i hi))

theorem geometric_mass {i : ℤ} (hc : mass (wide L) F i ≤ ceiling)
    {X : ℝ} (hX : 0 ≤ X) (hb : ‖F i‖ ≤ X^2) :
    mass (2*tiny L) F i ≤ Real.sqrt ceiling * X := by
  have ht : 2*tiny L+2*tiny L ≤ wide L := by
    unfold tiny wide
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ceiling_pos.le,mass,mul_pow,sq (weight _ _),← weight_split,sq,
    ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (weight_mono ht _) (norm_nonneg _)).trans hc)
    hb (norm_nonneg _) ceiling_pos.le

end KAM.III.Sharp
