import KAM.III.FlowEntry

/-! The argument is changed only by the off-lattice part at each endpoint. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a b e x y z m n : ℝ} {hw : Irrational ω} {h : SparsePairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

variable (s : Entry u ξ Z U ρ σ q p x y z m n)
include s
namespace Entry

theorem short (ha : 0 ≤ τ) (ht : τ ≤ ρ) :
    Bound (weight τ) ξ x ∧ Bound (weight τ) (keep U ξ) x := by
  have hξ := s.chart.plain s.scale
  have hh := (strip hξ.1 hξ.2).restrict_strip ht
  exact ⟨hh,hh.project (strip_reg ha).pos (multiples U)⟩

theorem init : Bound (weight ρ) (Lattice.drop U ξ) x :=
  (s.short s.start le_rfl).1.project (weight_pos _) (off U)

theorem gap (ha : 0 ≤ τ) (ht : τ ≤ ρ) (he : Bound (weight τ) (Lattice.drop U ξ) e) :
    Bound (weight τ) (compose (D u) ξ - compose (D u) (keep U ξ)) (m*e) := by
  have hf := unstrip (s.short ha ht).1
  have hg := unstrip (s.short ha ht).2
  have hR : τ+x ≤ σ := (add_le_add_left ht _).trans s.room'
  have hd := unstrip (s.first.restrict_strip hR)
  have h₁ := compose_diff hf.1 hg.1 ha hf.2 hg.2 (unstrip (s.slow.restrict_strip hR)).1 hd.1
  have h₂ : ξ - keep U ξ = Lattice.drop U ξ := sub_eq_of_eq_add (by rw [add_comm,Lattice.split])
  rw [h₂] at h₁
  refine strip (unstrip ((s.strip_a.restrict_strip ht).sub (s.strip_b.restrict_strip ht)
    (weight_pos _))).1 ?_
  exact h₁.trans (mul_le_mul hd.2 (unstrip he).2 (size_nonneg ..) (s.first.nn (weight_pos _)))

theorem difference (ω : ℝ) (ha : 0 ≤ τ) (ht : τ ≤ ρ)
    (he : Bound (weight τ) (Lattice.drop U ξ) e) :
    Bound (weight τ) (mismatch U ω u ξ Z) (16*(m*e)*y) := by
  have hc := Bound.diff_dual ha ω (s.strip_a.restrict_strip ht) (s.strip_b.restrict_strip ht)
    (s.gap ha ht he)
  have hz := s.all.plain s.scale
  exact hc.mul (((strip hz.1 hz.2).restrict_strip ht).project (weight_pos _) (multiples U))
    (strip_reg ha)

theorem composed_real (hu : RealSeq u) (hξ : RealSeq ξ) :
    RealSeq (compose (D u) ξ) ∧ RealSeq (compose (D u) (keep U ξ)) := by
  have hh := s.short s.start le_rfl
  have step (v) (hv : RealSeq v) (hb : Bound (weight ρ) v x) : RealSeq (compose (D u) v) :=
    hu.differentiated.composed hv s.start (unstrip hb).1
      (unstrip (s.slow.restrict_strip ((add_le_add_right (unstrip hb).2 _).trans s.room'))).1
  exact ⟨step _ hξ hh.1,step _ (keep_real U hξ) hh.2⟩

theorem reals (ω : ℝ) (hu : RealSeq u) (hξ : RealSeq ξ) (hZ : RealSeq Z) :
    RealSeq (it U ω u ξ Z) ∧ RealSeq (idirect U ω u ξ Z) := by
  obtain ⟨h₁,h₂⟩ := s.composed_real hu hξ
  have r₁ := recip_real s.strip_a s.start h₁
  have r₂ := recip_real s.strip_b s.start h₂
  have H := unit_real.plus h₂
  exact ⟨H.times (inverse_real U ω ((r₂.times (r₂.translated ω)).times (keep_real U hZ))),
    H.times (inverse_real U ω ((r₁.times (r₁.translated ω)).times (drop_real U hZ)))⟩

end Entry
end KAM.III.Flow
