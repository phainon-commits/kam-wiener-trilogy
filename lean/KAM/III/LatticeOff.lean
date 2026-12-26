import KAM.III.LatticeDamp
import KAM.III.MomentScale
import KAM.I.NewtonReal

/-! Projection of the forward inverse away from U times the integers. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
open scoped ComplexConjugate

def keep (U : ℕ) (f : Strip.Seq) := (multiples U).indicator f
def drop (U : ℕ) (f : Strip.Seq) := (off U).indicator f
def inverseOff (U : ℕ) (ω : ℝ) (f : Strip.Seq) := drop U (solvePlus ω f)

variable {f g : Strip.Seq} {a ρ σ c : ℝ} {d : ℕ} {hw : Irrational ω}

theorem split (U : ℕ) (f : Strip.Seq) : keep U f + drop U f = f := by
  funext i
  by_cases hi : (U:ℤ) ∣ i <;> simp [keep,drop,off,multiples,Set.indicator,hi]

theorem keep_real (U : ℕ) (hf : RealSeq f) : RealSeq (keep U f) := by
  intro k
  by_cases hi : (U:ℤ) ∣ k <;> simp [keep,multiples,Set.indicator,hi,hf k]

theorem drop_real (U : ℕ) (hf : RealSeq f) : RealSeq (drop U f) := by
  intro k
  by_cases hi : (U:ℤ) ∣ k <;> simp [drop,off,Set.indicator,hi,hf k]

theorem inverse_real (U : ℕ) (ω : ℝ) (hf : RealSeq f) : RealSeq (inverseOff U ω f) :=
  drop_real U (hf.solved_plus ω)

theorem inverse_add (U : ℕ) (ω : ℝ) (f g : Strip.Seq) :
    inverseOff U ω (f+g) = inverseOff U ω f + inverseOff U ω g := by
  rw [inverseOff,solvePlus,map_add,drop,Set.indicator_add']
  rfl

theorem inverse_sub (U : ℕ) (ω : ℝ) (f g : Strip.Seq) :
    inverseOff U ω (f-g) = inverseOff U ω f - inverseOff U ω g := by
  rw [inverseOff,solvePlus,map_sub,drop,Set.indicator_sub']
  rfl

theorem edge_mul (ω : ℝ) (f : Strip.Seq) (k : ℤ) :
    Flow.edge ω f k = symbol ω k * f k := by
  rw [Flow.edge,Pi.sub_apply,translate,symbol,sub_mul,one_mul]

theorem sym_ne (hw : Irrational ω) (hk : k ∈ off U) : symbol ω k ≠ 0 :=
  norm_pos_iff.mp (chord_pos hw (off_ne hk))

theorem inv_apply (ω : ℝ) (f : Strip.Seq) (hk : k ∈ off U) :
    inverseOff U ω f k = (symbol ω k)⁻¹ * f k := by
  rw [inverseOff,drop,Set.indicator_of_mem hk,solvePlus,Coeff.invertOffZero,
    Coeff.diagonal_apply,if_neg (off_ne hk)]

theorem inv_edge (hw : Irrational ω) (U : ℕ) (f : Strip.Seq) :
    inverseOff U ω (Flow.edge ω f) = drop U f := by
  funext k
  by_cases hk : k ∈ off U
  · rw [inv_apply ω _ hk,edge_mul,inv_mul_cancel_left₀ (sym_ne hw hk),drop,Set.indicator_of_mem hk]
  rw [inverseOff,drop,drop,Set.indicator_of_notMem hk,Set.indicator_of_notMem hk]

theorem edge_inv (hw : Irrational ω) (U : ℕ) (f : Strip.Seq) :
    Flow.edge ω (inverseOff U ω f) = drop U f := by
  funext k
  rw [edge_mul]
  by_cases hk : k ∈ off U
  · rw [inv_apply ω _ hk,mul_inv_cancel_left₀ (sym_ne hw hk),drop,Set.indicator_of_mem hk]
  rw [inverseOff,drop,drop,Set.indicator_of_notMem hk,Set.indicator_of_notMem hk,mul_zero]

theorem inv_mass (ω : ℝ) (ρ σ : ℝ) (f : Strip.Seq) (hk : k ∈ off U) :
    scaled d U (ρ-σ) k * ‖inverseOff U ω f k‖ = damp ω σ k * (scaled d U ρ k * ‖f k‖) := by
  rw [inv_apply ω f hk,norm_mul,norm_inv,damp,chord,scaled,scaled,sub_eq_add_neg,weight_split]
  ring

theorem inverse_control (h : SparsePairs hw) (hw' : 8*(w.P:ℝ) ≤ w.Q)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M w.Q) (hc : 0 < c) (hs : c/L ≤ σ)
    (hf : Control d w.P ρ f a) :
    Control d w.P (ρ-σ) (inverseOff w.P ω f) (single c*w.P*a) := by
  have hu := w.Ppos
  have ht := single_pos c
  refine hf.compare (scaled_pos hu) (by positivity) ?_
  intro k
  by_cases hk : k ∈ off w.P
  · rw [inv_mass ω ρ σ f hk]
    exact mul_le_mul_of_nonneg_right (single_damp h hw' hl hm hc hs hk)
      (mul_nonneg (scaled_pos hu _).le (norm_nonneg _))
  rw [inverseOff,drop,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (scaled_pos hu _).le (norm_nonneg _))

end KAM.III.Lattice
