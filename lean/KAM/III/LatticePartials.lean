import KAM.III.LatticeAngles

/-! Termwise angular derivatives with the very same frequency assignment. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

open scoped ComplexConjugate
open Filter

def angularD (r : ℤ → ℤ) (f : Strip.Seq) (k : ℤ) := mode (r k) * f k

theorem angular_series {A : ℤ → ℝ → ℂ} (hA : ∀ k x, ‖A k x‖ = 1)
    (hf : Mem 0 f) (x : ℝ) : Summable (fun k => f k * A k x) :=
  Summable.of_norm (by simpa only [norm_mul,hA,mul_one] using hf.abs_summable le_rfl)

theorem angular_deriv {A : ℤ → ℝ → ℂ} (hA : ∀ k x, ‖A k x‖ = 1)
    (hf : Mem 0 f) (hg : Mem 0 g)
    (hD : ∀ k x, HasDerivAt (fun y => f k * A k y) (g k * A k x) x) (x : ℝ) :
    HasDerivAt (fun y => (∑' k, f k * A k y).re) (∑' k, g k * A k x).re x := by
  have hu := tendstoUniformlyOn_tsum (f := fun k y => g k * A k y) (s:=Set.univ)
    (hg.abs_summable le_rfl) (fun k y _ => by rw [norm_mul,hA,mul_one])
  have hd := hasDerivAt_of_tendstoUniformlyOn
    (f:=fun S : Finset ℤ => fun y : ℝ => ∑ k ∈ S, f k * A k y)
    isOpen_univ hu
    (Eventually.of_forall fun S y _ => HasDerivAt.fun_sum fun k _ => hD k y)
    (fun y _ => (angular_series hA hf y).hasSum) (Set.mem_univ x)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

theorem partial_x (hf : Mem 0 f) (hg : Mem 0 (angularD (slow U) f)) (x z : ℝ) :
    HasDerivAt (fun y => torus U f y z) (torus U (angularD (slow U) f) x z) x := by
  refine angular_deriv (A:=fun k y => angle U k y z) (fun k y => angle_norm ..) hf hg ?_ x
  intro k y
  have H := ((deriv_term (fun _ => f k) (slow U k) (y:ℂ)).comp_ofReal).mul_const (wave (fast U k) z)
  simpa only [angle,angularD,Coeff.diagonal_apply,mul_assoc] using H

theorem partial_z (hf : Mem 0 f) (hg : Mem 0 (angularD (fast U) f)) (x z : ℝ) :
    HasDerivAt (torus U f x) (torus U (angularD (fast U) f) x z) z := by
  refine angular_deriv (A:=fun k y => angle U k x y) (fun k y => angle_norm ..) hf hg ?_ z
  intro k y
  have H := (deriv_term (fun _ => f k * wave (slow U k) x) (fast U k) (y:ℂ)).comp_ofReal
  simpa only [angle,angularD,Coeff.diagonal_apply,mul_assoc] using H

theorem torus_bound (hf : Bound (weight 0) f a) (U : ℕ) (x z : ℝ) : |torus U f x z| ≤ a := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hs : Summable (fun k => ‖f k * angle U k x z‖) := by
    simpa only [norm_mul,angle_norm,mul_one] using (unstrip hf).1.abs_summable le_rfl
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simpa only [norm_mul,angle_norm,mul_one,weight_real,one_mul] using hf.le

end KAM.III.Lattice
