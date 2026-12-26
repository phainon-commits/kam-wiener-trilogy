import KAM.III.CellClass
import KAM.III.CentralLow

/-! The quarter-band as an injectively indexed finite set of rows. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}


open KAM.III.Positive

def target (P L : ℕ) := (central P L).image fun k : ℤ => k/(P:ℤ)

theorem target_identity {i : ℤ} (hi : i ∈ central P L) :
    (P:ℤ)*(i/P) = i := Int.mul_ediv_cancel' (central_mem.mp hi).2

theorem target_spec (P L : ℕ) (m : ℤ) (hm : m ∈ target P L) :
    |(P:ℝ)*m-L| ≤ (L:ℝ)/4 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  have he : (P:ℝ)*((k/P:ℤ):ℝ) = k := by exact_mod_cast target_identity hk
  rw [he]
  exact (central_mem.mp hk).1

theorem target_sum (a : Strip.Seq) (P L : ℕ) :
    centralMass P L a = ∑ m ∈ target P L, ‖a (row P 0 m)‖ := by
  have hi : Set.InjOn (fun k : ℤ => k/(P:ℤ)) (central P L) := by
    intro k hk j hj he
    exact (target_identity hk).symm.trans
      ((congrArg (fun i => (P:ℤ)*i) he).trans (target_identity hj))
  rw [target,sum_image hi]
  exact sum_congr rfl fun i hi => by rw [row,zero_add,target_identity hi]

end KAM.III.Cells
