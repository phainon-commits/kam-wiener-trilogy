import KAM.III.FlowThreshold
import KAM.III.MomentJets
import KAM.III.LatticeAngleCost

/-! Actual partial derivatives, absolute torus coefficient sums and diagonal jets. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

variable {U : ℕ} {ρ : ℝ} {J : Strip.Seq}

structure Transmission (U : ℕ) (p : ℝ) (J : Strip.Seq) : Prop where
  real : RealSeq J
  real_torus : ∀ x z, (torus U J x z:ℂ) = surface U J x z
  periodicX : ∀ z, Function.Periodic (fun x => torus U J x z) 1
  periodicZ : ∀ x, Function.Periodic (torus U J x) 1
  diag : ∀ x, torus U J x (U*x) = value J x
  injective : Function.Injective (fun k => (slow U k,fast U k))
  total : Bound (weight 0) J (p^(-1.336:ℝ))
  slow_mem : Bound (weight 0) (angularD (slow U) J) (p^(-1.28:ℝ))
  fast_mem : Bound (weight 0) (angularD (fast U) J) (p^(-1.30:ℝ))
  dx : ∀ x z, HasDerivAt (fun y => torus U J y z) (torus U (angularD (slow U) J) x z) x
  dz : ∀ x z, HasDerivAt (torus U J x) (torus U (angularD (fast U) J) x z) z
  first : ∀ x, |iteratedDeriv 1 (value J) x| ≤ p^(-0.8:ℝ)
  second : ∀ x, |iteratedDeriv 2 (value J) x| ≤ 1

theorem Threshold.twopi (b : Threshold p) : Under p (2*Real.pi) slack :=
  b.fee (by positivity) (by linarith [Real.pi_lt_four])

theorem transmission (b : Threshold p) (hu : 0 < U) (hv : Under p U 0.5) (hr : 0 < ρ)
    (hf : Bound (hybrid 5 U (slowScale p) ρ) J (p^(-1.336:ℝ))) (hj : RealSeq J) :
    Transmission U p J := by
  have hq : 0 < slowScale p := Real.rpow_pos_of_pos b.pos _
  have h₀ : (0:ℝ) < U := Nat.cast_pos.mpr hu
  have hh := forget_residue hu hq hf
  have hm := (hh.to_strip h₀).restrict_strip hr.le
  have ha := Under.power b.one (-1.336)
  have hs := (((x_cost hu hq hf).to_strip h₀).restrict_strip hr.le).weaken
    ((((b.twopi.mul (Under.power b.one 0.05)).mul ha).relax
      (by norm_num [slack] : slack+0.05 + -1.336 ≤ -1.28)).le)
  have ht := (((z_cost (d:=4) hu hq hf).to_strip h₀).restrict_strip hr.le).weaken
    (((b.twopi.mul ha).relax (by norm_num [slack] : slack + -1.336 ≤ -1.30)).le)
  refine ⟨hj,surface_real U hj,periodic_x U J,periodic_z U J,torus_diag U J,unique_pair U,
    hm,hs,ht,partial_x (unstrip hm).1 (unstrip hs).1,partial_z (unstrip hm).1 (unstrip ht).1,?_,?_⟩
  · intro x
    exact (hh.physical_iter h₀ hr (by decide : 1 ≤ 5) x).trans
      ((((b.twopi.mul hv).pow 1).mul ha).relax (by norm_num [slack])).le
  · intro x
    exact (hh.physical_iter h₀ hr (by decide : 2 ≤ 5) x).trans
      ((((b.twopi.mul hv).pow 2).mul ha).small (by norm_num [slack]))

theorem Transmission.shiftX (h : Transmission U p J) (x y z : ℝ) :
    |torus U J y z - torus U J x z| ≤ p^(-1.28:ℝ)*|y-x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => torus U J t z) (f':=fun t => torus U (angularD (slow U) J) t z)
    (C:=p^(-1.28:ℝ)) (fun t _ => (h.dx t z).hasDerivWithinAt)
    (fun t _ => by simpa using torus_bound h.slow_mem U t z)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)

end KAM.III.Flow
