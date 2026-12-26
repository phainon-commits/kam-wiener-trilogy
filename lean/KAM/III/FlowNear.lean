import KAM.III.FlowSavings
import KAM.III.FlowTorus

/-! Uniform slack for every bounded multiple of the short-orbit window. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

structure Near (U : ℕ) (ω p θ : ℝ) : Prop where
  cells : ∃ i : ℤ, θ = i/(U:ℝ)
  local_shift : |θ| ≤ p^(-0.1204:ℝ)
  approx : ∃ k i : ℤ, |(k:ℝ)| ≤ p^(0.2601:ℝ) ∧
    |θ-((k:ℝ)*ω+(i:ℝ))| ≤ p^(-1.2399:ℝ)

theorem near_scaled {U : ℕ} {θ B : ℝ} (b : Under p B slack)
    (hc : ∃ i : ℤ, θ = i/(U:ℝ)) (ht : |θ| ≤ B*p^(-0.1205:ℝ)) {k : ℤ}
    (hk : |(k:ℝ)| ≤ B*p^(0.26:ℝ))
    (he : |θ-k*ω-round (θ-k*ω)| ≤ B*p^(0.26-1.5:ℝ)) : Near U ω p θ := by
  have h₁ (a : ℝ) := b.mul (Under.power b.one a)
  refine ⟨hc,ht.trans (((h₁ _).relax (by norm_num [slack])).le),k,round (θ-k*ω),
    hk.trans (((h₁ _).relax (by norm_num [slack])).le),?_⟩
  rw [← sub_sub]
  exact he.trans (((h₁ _).relax (by norm_num [slack])).le)

theorem Threshold.orbit (b : Threshold p) (hV : Under p V 0.5)
    (hz : Under p z (-2.0049)) (hx : Under p x 0.2601) (hy : Under p y (-1.2399))
    (he : Under p e (-0.1204)) :
    Under p (lStar p*(2*(x*(4*z)+2*Real.pi*V*directBound V z*y)+
      firstRate p*e*directBound V z)) (-0.06) := by
  have hd := b.direct hV hz
  have h₁ := hx.mul (b.four.mul hz)
  have h₂ := (((b.twopi.mul hV).mul hd).mul hy)
  have h₃ := (b.curvature.mul he).mul hd
  have hl := (Under.power b.one alpha).mul (Under.power b.one 0.0008)
  exact (hl.mul ((b.two.mul (h₁.plus h₂ b.two)).plus h₃ b.two)).relax
    (by norm_num [slack,alpha])

end KAM.III.Flow
