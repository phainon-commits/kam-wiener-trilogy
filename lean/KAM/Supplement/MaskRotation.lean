import KAM.Supplement.MaskSchedule
import KAM.Supplement.MaskScale
import KAM.Supplement.WideBase

/-! Realization of the first-hit delay on a single irrational rotation. -/
noncomputable section
namespace KAM.Supplement.Mask
open KAM.I KAM.III Filter

/-- Each next pair starts strictly after the preceding second jump and at the
first denominator at or above the shortened delay threshold. -/
theorem mask_rotation_first_hit :
    ∃ ω : ℝ, ∃ hw : Irrational ω, ∃ h : WidePairs hw, ∀ j : ℕ,
      h.index j+2 < h.index (j+1) ∧
      (h.Q j:ℝ)^(301/101:ℝ)/32 ≤ h.U (j+1) ∧
      (h.U (j+1):ℝ) < (h.Q j:ℝ)^(301/101:ℝ)/16 ∧
      ∀ i : ℕ, h.index j+2 ≤ i → i < h.index (j+1) →
        (CF.den hw i:ℝ) < (h.Q j:ℝ)^(301/101:ℝ)/32 := by
  obtain ⟨ω,hw,hReal⟩ := realized
  let n : ℕ → ℕ := fun j => selected j+1
  have hrec (i : ℕ) : CF.den hw (i+2) =
      digit (maskStates i)*CF.den hw (i+1)+CF.den hw i := by
    rw [(hReal (i+1)).2,(hReal i).2,(hReal i).1]
    rfl
  have hU (j : ℕ) : CF.den hw (n j) = (maskStates (selected j)).curr :=
    (hReal (selected j)).2
  have hQ (j : ℕ) : CF.den hw (n j+2) = (maskStates (selected j+2)).curr := by
    change CF.den hw (selected j+1+2) = _
    rw [show selected j+1+2=selected j+2+1 by omega]
    exact (hReal (selected j+2)).2
  let h : WidePairs hw := {
    index := n
    first := by dsimp [n]; omega
    separated := fun j => by dsimp [n]; have := selected_sep j; omega
    firstJump := fun j => by
      dsimp [n]
      rw [show selected j+1+1=selected j+2 by omega,hrec,
        digit_first _ (selected_ready j),← (hReal (selected j)).2,pow_two]
    secondJump := fun j => by
      dsimp [n]
      rw [hrec,digit_second _ ((second_iff _).2 (selected_ready j)),← (hReal (selected j+1)).2]
    ordinary := by
      intro i hi hs
      have hi₁ : i ≠ 0 := by
        change n 0 ≤ i at hi
        dsimp [n] at hi
        omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₁
      have hnot : ¬Ready (maskStates i) := by
        intro he
        obtain ⟨j,hj⟩ := selected_complete i he
        exact (hs j).1 (by simp [n,hj,Nat.succ_eq_add_one])
      have hfalse : (maskStates i).second = false := by
        cases i with
        | zero => rfl
        | succ i =>
          cases hb : (maskStates (i+1)).second
          · rfl
          · obtain ⟨j,hj⟩ := selected_complete i ((second_iff _).1 hb)
            exact ((hs j).2 (by simp [n,hj,Nat.succ_eq_add_one])).elim
      simpa [digit_ordinary i hnot hfalse,Nat.succ_eq_add_one] using hrec i
    delay := by
      refine ⟨(32:ℝ)^(101/100:ℝ),fun j => ?_⟩
      rw [hU (j+1),hQ j]
      exact KAM.Supplement.mask_delay_upper
        (Nat.cast_pos.mpr ((by decide : 0 < 32).trans_le (states_large (selected j+2))))
        (first_hit j).1 }
  refine ⟨ω,hw,h,?_⟩
  intro j
  change n j+2 < n (j+1) ∧
    threshold (CF.den hw (n j+2)) ≤ (CF.den hw (n (j+1)):ℝ) ∧
    (CF.den hw (n (j+1)):ℝ) < (CF.den hw (n j+2):ℝ)^(301/101:ℝ)/16 ∧
    ∀ i : ℕ, n j+2 ≤ i → i < n (j+1) →
      (CF.den hw i:ℝ) < threshold (CF.den hw (n j+2))
  rw [hU (j+1),hQ j]
  refine ⟨by dsimp [n]; have := selected_sep_strict j; omega,(first_hit j).1,?_,?_⟩
  · refine (first_hit_upper j).trans_eq ?_
    unfold threshold
    ring
  · intro i hl hu
    have hi : i ≠ 0 := by dsimp [n] at hl; omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [(hReal i).2]
    apply (first_hit j).2 i
    · dsimp [n] at hl
      omega
    · dsimp [n] at hu
      omega

theorem mask_rotation :
    ∃ ω : ℝ, ∃ hw : Irrational ω, ∃ h : WidePairs hw, ∀ᶠ j in atTop,
      (h.Q j:ℝ)^(301/101:ℝ)/32 ≤ h.U (j+1) ∧
      (h.U (j+1):ℝ) < (h.Q j:ℝ)^(301/101:ℝ)/16 := by
  obtain ⟨ω,hw,h,hh⟩ := mask_rotation_first_hit
  exact ⟨ω,hw,h,Eventually.of_forall fun j => ⟨(hh j).2.1,(hh j).2.2.1⟩⟩

end KAM.Supplement.Mask
