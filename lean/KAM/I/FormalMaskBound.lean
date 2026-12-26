import KAM.I.FormalMasks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace KAM.I.Coeff.Mask

theorem splits_length {n : ℕ} (S : Mask n) : S.splits.length=2^S.weight := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b with
    | false => simp [splits, weight, ih]
    | true =>
      simp only [splits, weight, if_true, List.length_append, List.length_map, ih,
        pow_succ, mul_two]

set_option maxHeartbeats 30000 in
theorem norm_splitProduct_le {n : ℕ} (S : Mask n) (a b : Jet ℂ n) (B : ℝ)
    (h : ∀ T V, (T,V) ∈ S.splits → ‖T.coefficient a*V.coefficient b‖≤B) :
    ‖S.splitProduct a b‖ ≤ (2 : ℝ)^S.weight*B := by
  induction S with
  | empty =>
    have he := h .empty .empty (by simp only [splits,List.mem_singleton])
    let x : ℂ := a
    let y : ℂ := b
    change ‖x*y‖ ≤ (2 : ℝ)^0*B
    rw [pow_zero,one_mul]
    exact he
  | @snoc n S q ih =>
    let x : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n) := a
    let y : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n) := b
    cases q with
    | false =>
      change ‖S.splitProduct x.fst y.fst‖ ≤ (2 : ℝ)^(S.weight+0)*B
      rw [add_zero]
      apply ih
      intro T V hv
      exact h (.snoc T false) (.snoc V false)
        (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)
    | true =>
      change ‖S.splitProduct x.fst y.snd + S.splitProduct x.snd y.fst‖ ≤
        (2 : ℝ)^(S.weight+1)*B
      have h₁ : ‖S.splitProduct x.fst y.snd‖ ≤ (2 : ℝ)^S.weight*B := by
        apply ih
        intro T V hv
        exact h (.snoc T false) (.snoc V true)
          (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)))
      have h₂ : ‖S.splitProduct x.snd y.fst‖ ≤ (2 : ℝ)^S.weight*B := by
        apply ih
        intro T V hv
        exact h (.snoc T true) (.snoc V false)
          (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(T,V),hv,rfl⟩)))
      apply (norm_add_le _ _).trans
      rw [pow_succ]
      linarith

end KAM.I.Coeff.Mask

