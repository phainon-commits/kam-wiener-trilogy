import KAM.III.FlowParts
import KAM.III.FlowEquation

/-! A uniform transfer estimate on the remaining complex strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

variable {F v η A B E : Strip.Seq} {M N R : ℝ} {w : ℂ}

theorem Box.take (r : Box ρ R ξ) (S : Set ℤ) : Box ρ R (S.indicator ξ) := by
  have hm := unstrip ((strip r.mem r.bound).project (weight_pos _) S)
  exact ⟨r.nn,r.le,hm.1,hm.2⟩

theorem Box.down (r : Box ρ R ξ) (ht : 0 ≤ τ) (ht' : τ ≤ ρ) : Box τ R ξ :=
  ⟨ht,ht'.trans r.le,(r.mem.restrict ht').1,(r.mem.restrict ht').2.trans r.bound⟩

theorem Anchor.transfer (r : Anchor ω F u R M N) (hc : Relative.IsChart u v ξ)
    (hb : Box ρ R ξ) (U : ℕ) (hA : Mem ρ A) (hB : Mem ρ B)
    (hE : Bound (weight ρ) E a) (he : Bound (weight ρ) (Lattice.drop U ξ) e)
    (hi : Lattice.drop U ξ = A+B+E) (hw' : w ∈ tube ρ) :
    ‖Newton.lift v w - Newton.lift u (Newton.lift (keep U ξ) w) -
      eval (conv (slope u (keep U ξ)) A) w - eval (conv (slope u (keep U ξ)) B) w‖ ≤
        M*e^2 + 2*a := by
  have hk : Box ρ R (keep U ξ) := hb.take (multiples U)
  have hd : Box ρ R (Lattice.drop U ξ) := hb.take (off U)
  have hg := r.slope_bound hk
  have h₁ : Newton.lift v w = Newton.lift u (Newton.lift ξ w) :=
    hc.eval hw' (r.mem.restrict hb.gap).1 hb.mem hb.bound
  have h₂ : Newton.lift ξ w = Newton.lift (keep U ξ) w + eval (Lattice.drop U ξ) w := by
    unfold Newton.lift
    rw [add_assoc,← hk.mem.eval_add hd.mem hw',Lattice.split]
  have h₃ : eval (Lattice.drop U ξ) w = eval A w + eval B w + eval E w := by
    rw [hi,(hA.add hB).1.eval_add (unstrip hE).1 hw',hA.eval_add hB hw']
  have hr := r.smooth.rem_bound (hk.lift hw')
    ((hd.mem.eval_bound hw').trans (hd.bound.trans (by linarith [r.pos])))
    ((hd.mem.eval_bound hw').trans (unstrip he).2)
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add hr
    (show ‖eval (slope u (keep U ξ)) w * eval E w‖ ≤ 2*a from ?_)))
  · congr 1
    rw [h₁,h₂,hg.1.eval_conv hA hw',hg.1.eval_conv hB hw',r.slope_eval hk hw',rem]
    simp only [Newton.lift,h₃]
    ring
  · rw [norm_mul]
    exact mul_le_mul ((hg.1.eval_bound hw').trans hg.2.1)
      (((unstrip hE).1.eval_bound hw').trans (unstrip hE).2) (norm_nonneg _) (by norm_num)

end KAM.III.Flow
