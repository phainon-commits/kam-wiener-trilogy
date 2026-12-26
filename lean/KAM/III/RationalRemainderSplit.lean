import KAM.III.RationalAtomChoice
import KAM.III.RationalPlanLarge
import KAM.III.RationalArcSelect

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Finset Set

theorem rational_final_remainder_split {P U ν : ℕ} (S : Cells.Chunk U)
    {a : ℝ → ℝ} {u v Jd : Seq} {L C w T ell : ℝ} (i : Fin 8) (z : ℝ)
    (hValid : ∀ j∈Cells.nearby P U ν C w, ∀ n∈Cells.pairs S.members ν,
      ¬rationalShortLag P ell w i ν →
      ((rationalLabel ν j).den:ℝ) ≤ (P:ℝ)^(w+0.00012) →
      rationalFinalAtom (P:=P) (ν:=ν) S.arc a u v Jd L w T ell i z j n ≠ 0 →
      rationalFinalChoice P U T ell w i ν j) :
    let f := rationalFinalAtom (P:=P) (ν:=ν) S.arc a u v Jd L w T ell i z
    rationalFinalRemainder S a u v Jd P ν L C w T ell i z =
      if rationalShortLag P ell w i ν then
        ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs S.members ν, f j n
      else ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs S.members ν,
        if (P:ℝ)^(w+0.00012) < ((rationalLabel ν j).den:ℝ) then f j n else 0 := by
  let J := Cells.nearby P U ν C w
  let N := Cells.pairs S.members ν
  let f := rationalFinalAtom (P:=P) (ν:=ν) S.arc a u v Jd L w T ell i z
  dsimp only
  by_cases hν : rationalShortLag P ell w i ν
  · rw [if_pos hν]
    unfold rationalFinalRemainder
    rw [show J.filter (fun j => ¬rationalFinalChoice P U T ell w i ν j)=J from by
      ext j
      simp only [mem_filter,and_iff_left_iff_imp]
      exact fun _ h => h.1 hν]
    rfl
  · rw [if_neg hν]
    unfold rationalFinalRemainder
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hden : ((rationalLabel ν j).den:ℝ) ≤ (P:ℝ)^(w+0.00012)
    · simp only [if_neg (not_lt_of_ge hden),sum_const_zero]
      by_cases hm : rationalFinalChoice P U T ell w i ν j
      · simp [hm]
      · rw [if_pos hm]
        exact sum_eq_zero (fun n hn => by
          change f j n=0
          by_contra hh
          exact hm (hValid j hj n hn hν hden hh))
    · have hc : ¬rationalFinalChoice P U T ell w i ν j := fun H => hden H.2.1
      rw [if_pos hc]
      simp only [if_pos (lt_of_not_ge hden)]
      rfl

end KAM.III
