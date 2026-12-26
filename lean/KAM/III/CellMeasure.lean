import KAM.III.CellModel
import KAM.III.CellWave
import KAM.III.BrightTrace

/-! Expanding one high-layer Fourier coefficient into the physical arc traces. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}


open KAM.III.Positive

def whole (U : ℕ) : Arc U := ⟨0,step U,le_rfl,inv_nonneg.mpr (by positivity),le_rfl⟩

theorem cells_eq (U : ℕ) : cells U = (range U).image fun q : ℕ => (q:ℤ) := by
  ext i
  simp only [cells,mem_Ico,mem_image,mem_range]
  constructor
  · intro h
    exact ⟨i.toNat,by omega,by omega⟩
  rintro ⟨n,hn,rfl⟩
  omega

theorem integrand_field {H : ℝ → ℝ} (h : Continuous H) (ha : Weight A M) (L : ℕ) (k : ℤ) :
    Field (integrand H A L k) := by
  refine Field.product ?_ (Field.char (-k))
  refine ⟨?_,1,fun x => ?_⟩
  · exact ((Complex.continuous_ofReal.comp ha.cont).mul
      ((wave_continuous 1).comp (continuous_const.mul h))).measurable
  rw [norm_mul,waveR_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact ha.bound _

theorem expand_cells {H : ℝ → ℝ} (hU : 0 < U) (h : Continuous H) (ha : Weight A M)
    (hper : ∀ n : ℤ, Function.Periodic A (node U n)) (L : ℕ) (k : ℤ) :
    coefficient H A L k = ∑ n ∈ cells U, moment ((whole U).trace A (column L H) n) k := by
  let F := integrand H A L k
  have hf : Field F := integrand_field h ha L k
  rw [coefficient,← pack_integral hU hf,cells_eq,sum_image (by
    intro i _ j _ he
    exact Int.ofNat_inj.mp he : Set.InjOn (fun n : ℕ => (n:ℤ)) ↑(range U))]
  unfold pack
  rw [intervalIntegral.integral_finsetSum (s:=range U)
    (fun i _ => (hf.shift (node U i)).integrate 0 (step U))]
  refine sum_congr rfl fun i hi => ?_
  rw [(whole U).row_moment hU (by
    have := mem_range.mp hi
    exact mem_Ico.mpr (by omega))]
  refine intervalIntegral.integral_congr ?_
  intro x _
  dsimp only [F,integrand]
  rw [hper i x,mul_assoc,wave_phase]
  rfl

theorem arc_measures {H : ℝ → ℝ} (hU : 0 < U) (h : Continuous H)
    (layer : Bright.Layer p U t (liftJet v 2) A M K)
    (hper : ∀ n : ℤ, Function.Periodic A (node U n)) (L : ℕ) (k : ℤ) :
    coefficient H A L k =
      ∑ I ∈ layer.arcs, ∑ n ∈ cells U, moment (I.trace A (column L H) n) k := by
  have hc : Continuous (column L H) := continuous_const.mul h
  rw [expand_cells hU h layer.regular hper,sum_comm (s:=layer.arcs)]
  refine sum_congr rfl fun n _ => ?_
  have he : (whole U).trace A (column L H) n =
      fun x => ∑ I ∈ layer.arcs, I.trace A (column L H) n x := by
    funext x
    rw [layer.sum_trace]
    simp only [whole,Arc.trace,zero_add]
  rw [he]
  unfold moment
  simp_rw [sum_mul]
  exact intervalIntegral.integral_finsetSum
    (s:=layer.arcs) (fun I _ => ((I.field A _ n layer.regular.cont hc layer.regular.bound).product
      (Field.char (-k))).integrate _ _)

end KAM.III.Cells
