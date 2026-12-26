import KAM.I.FormalMasks
import Mathlib.Analysis.Complex.Basic

namespace KAM.I.Coeff.Mask

set_option maxHeartbeats 20000 in
theorem splitProduct_zero {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (a b : Jet R n)
    (h : ∀ T V, (T,V) ∈ S.splits → T.coefficient a*V.coefficient b=0) :
    S.splitProduct a b=0 := by
  induction S with
  | empty => exact h .empty .empty (by simp [splits])
  | @snoc n S q ih =>
    let x : TrivSqZeroExt (Jet R n) (Jet R n) := a
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := b
    cases q with
    | false =>
      change S.splitProduct x.fst y.fst = 0
      apply ih
      intro T V hv
      exact h (.snoc T false) (.snoc V false) (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)
    | true =>
      change S.splitProduct x.fst y.snd + S.splitProduct x.snd y.fst = 0
      have h₁ : S.splitProduct x.fst y.snd=0 := by
        apply ih
        intro T V hv
        exact h (.snoc T false) (.snoc V true)
          (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)))
      have h₂ : S.splitProduct x.snd y.fst=0 := by
        apply ih
        intro T V hv
        exact h (.snoc T true) (.snoc V false)
          (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)))
      rw [h₁,h₂,add_zero]

end KAM.I.Coeff.Mask

