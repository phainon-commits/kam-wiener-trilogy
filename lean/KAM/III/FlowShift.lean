import KAM.III.FlowOrbit

/-! The direct correction along an approximate orbit on the lattice. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

variable (s : Entry u ξ Z U ρ σ q p x y z m n)
include s
namespace Entry

theorem direct_edge (hw : Irrational ω) (hf : Mem τ (direct U ω u ξ Z)) (ht : 0 ≤ τ) (w : ℝ) :
    |History.Flux.edge ω (value (direct U ω u ξ Z)) w| ≤ 4*z := by
  have hh := (s.direct_input ω).to_strip s.scale
  have hb := hh.project (weight_pos _) (off U)
  have he : Bound (weight ρ) (edge ω (direct U ω u ξ Z)) (4*z) := by
    rw [direct,edge_inv hw]; exact hb
  rw [edge_value ht hf]
  exact he.value_le s.start w

theorem orbit_est (hw : Irrational ω) (hu : RealSeq u) (hξ : RealSeq ξ)
    (hr : 0 < τ) (ht : τ ≤ ρ) (hd : Control 4 U τ (direct U ω u ξ Z) a)
    {θ : ℝ} (hθ : ∃ i : ℤ, θ = i/(U:ℝ)) (k i : ℤ) (w : ℝ) :
    |value (idirect U ω u ξ Z) (w+θ) - value (idirect U ω u ξ Z) w| ≤
      2*(|(k:ℝ)| *(4*z) + 2*Real.pi*U*a*|θ-((k:ℝ)*ω+(i:ℝ))|)+m*|θ| *a := by
  have hs := hr.trans_le ht
  have hi := s.chart.nn (scaled_pos s.scale)
  have hσ : 0 ≤ σ := by linarith [s.room']
  have hm := hd.to_strip s.scale
  have hF := (unstrip hm).1
  have hp : Function.Periodic (value (keep U ξ)) θ := by
    obtain ⟨j,rfl⟩ := hθ
    exact keep_period s.pos (s.chart.plain s.scale).1 s.start j
  rw [idirect,s.product_eval hu hξ ht hr.le hF,s.product_eval hu hξ ht hr.le hF]
  exact History.Flux.prefactor_nearOrbit_shift (n:=k) (m:=i) (value_periodic _)
    (hF.value_deriv hr) (((hd.first s.scale).to_strip s.scale).value_le hr.le)
    (s.direct_edge hw hF hr.le) (s.prefactor_deriv hs) (s.first.value_le hσ)
    s.prefactor_two (hm.value_le hr.le) hp w

end Entry
end KAM.III.Flow
