import KAM.III.FlowParts
import KAM.III.MomentJets
import KAM.III.PairQuietDisplacement
import KAM.III.PairQuietLattice

/-! Keeping the mean and moving along an integer number of lattice cells. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

def prefactor (u : Strip.Seq) (x : ℝ) := 1+value (D u) x

theorem keep_period (hu : 0 < U) (hξ : Mem ρ ξ) (hr : 0 ≤ ρ) (i : ℤ) :
    Function.Periodic (value (keep U ξ)) ((i:ℝ)/U) := by
  have hv := (History.lattice_eval_periodic hu hξ hr).int_mul i
  intro x
  have ht := hv x
  rw [mul_one_div] at ht
  exact congrArg Complex.re ht

theorem edge_value (hr : 0 ≤ ρ) (hξ : Mem ρ ξ) (ω x : ℝ) :
    History.Flux.edge ω (value ξ) x = value (edge ω ξ) x := by
  have hz : |(x:ℂ).im| ≤ ρ := by simpa
  simp only [History.Flux.edge,value,edge,(hξ.translate_bound ω).1.eval_sub hξ hz,
    eval_translate, Complex.sub_re, Complex.ofReal_add]

variable (s : Entry u ξ Z U ρ σ q p x y z m n)
include s
namespace Entry

theorem prefactor_deriv (hr : 0 < ρ) (w : ℝ) :
    HasDerivAt (prefactor u) (value (D (D u)) w) w := by
  have ht := s.chart.nn (scaled_pos s.scale)
  have hs : 0 < σ := by linarith only [s.room',ht,hr]
  exact ((unstrip s.slow).1.value_deriv hs w).const_add 1

theorem prefactor_two (w : ℝ) : |prefactor u w| ≤ 2 := by
  have ht := s.chart.nn (scaled_pos s.scale)
  have hs : 0 ≤ σ := by linarith only [s.room',ht,s.start]
  exact (abs_add_le _ _).trans ((add_le_add (le_refl |(1:ℝ)|)
    (s.slow.value_le hs w)).trans (by norm_num))

theorem factor_eval (hξ : RealSeq ξ) (w : ℝ) :
    value (slope u (keep U ξ)) w = prefactor u (w+value (keep U ξ) w) := by
  have hv := unstrip (s.short s.start le_rfl).2
  have he := (unstrip (s.slow.restrict_strip
    ((add_le_add_right hv.2 ρ).trans s.room'))).1
  have hr : |(w:ℂ).im| ≤ ρ := by simpa using s.start
  rw [value,slope,(unit_mem _).eval_add (unstrip s.strip_b).1 hr,eval_unit,
    eval_compose hv.1 he hr,prefactor,value,value,Complex.ofReal_add,
    (keep_real U hξ).eval_real,Complex.add_re,Complex.one_re]

theorem product_eval (hu : RealSeq u) (hξ : RealSeq ξ)
    (ht : τ ≤ ρ) (ha : 0 ≤ τ) (hf : Mem τ ζ) (w : ℝ) :
    value (conv (slope u (keep U ξ)) ζ) w =
      prefactor u (w+value (keep U ξ) w)*value ζ w := by
  have h₁ : Mem ρ (slope u (keep U ξ)) := ((unit_mem ρ).add (unstrip s.strip_b).1).1
  have hr : RealSeq (slope u (keep U ξ)) := unit_real.plus (s.composed_real hu hξ).2
  have hz : |(w:ℂ).im| ≤ τ := by simpa
  rw [← s.factor_eval hξ, value,(h₁.restrict ht).1.eval_conv hf hz]
  rw [← show (value (slope u (keep U ξ)) w : ℂ) = _ from hr.eval_real w]
  simp [Complex.mul_re,value]

end Entry
end KAM.III.Flow
