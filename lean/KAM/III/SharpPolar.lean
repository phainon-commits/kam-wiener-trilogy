import KAM.III.SharpTest
import KAM.II.TransferPolar

/-! The two signs are averaged at a fixed real intermediate lift. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem polar_bound {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (he : ∀ i, a (-i) = a i)
    {V U : Strip.Seq} (p : Polar ω r 0 f L V U) (hm : Bound a V M)
    (z : ℂ) (hz : ‖z‖ = 1) :
    Bound a (Jet.unpack 0 (column ω r 0 f (cosine L z hz))) ((L:ℝ)^(-r)*M) := by
  intro S
  let x := column ω r 0 f (cosine L z hz)
  let m := fun i => a i*‖V i‖
  have hh (i : ℤ) : a i * ‖Jet.unpack 0 x i‖ ≤
      ((L:ℝ)^(-r)/2) * (m i + m (-i)) := by
    have hi := (congrArg norm (p z hz i)).trans_le (norm_add_le _ _)
    simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ (L:ℝ)^(-r) by positivity),Complex.norm_conj,hz,mul_one,
      show ‖(2:ℂ)‖ = 2 by norm_num] at hi
    apply (mul_le_mul_of_nonneg_left hi (ha i)).trans_eq
    unfold m
    rw [he]
    linear_combination (a i / 2) * p.neg_norm i
  have hr := hm (S.image (fun i => -i))
  rw [Finset.sum_image (by intro i _ k _ hi; exact neg_injective hi)] at hr
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hm S) hr) (by positivity :
    0 ≤ (L:ℝ)^(-r)/2)).trans_eq (by ring)

theorem unpack_bound {x : X} (h : Bound (fun _ => 1) (Jet.unpack 0 x) M) : ‖x‖ ≤ M := by
  rw [Jet.unpack_norm 0 x,Wiener.size]
  simpa only [size,mass,weight_real,Wiener.weight,Real.rpow_zero] using h.unit.2

end KAM.III.Sharp
