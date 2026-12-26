import KAM.III.PairSchedule

noncomputable section
namespace KAM.III.Pairs
open KAM.I Classical

def selected : ℕ → ℕ
  | 0 => Nat.find (ready_unbounded 0)
  | j+1 => Nat.find (ready_unbounded (selected j+2))

theorem selected_ready (j : ℕ) : Ready (states (selected j)) := by
  cases j with
  | zero => exact (Nat.find_spec (ready_unbounded 0)).2
  | succ j => exact (Nat.find_spec (ready_unbounded (selected j+2))).2

theorem selected_sep (j : ℕ) : selected j+2 ≤ selected (j+1) :=
  (Nat.find_spec (ready_unbounded (selected j+2))).1

theorem selected_lower (j : ℕ) : j ≤ selected j := by
  induction j with
  | zero => omega
  | succ j ih => have := selected_sep j; omega

theorem selected_complete (i : ℕ) (hi : Ready (states i)) :
    ∃ j : ℕ, i = selected j := by
  have aux (k : ℕ) : i < selected k → ∃ j : ℕ, i = selected j := by
    induction k with
    | zero =>
      intro hk
      exact (Nat.find_min (ready_unbounded 0) hk ⟨Nat.zero_le _,hi⟩).elim
    | succ k ih =>
      intro hk
      by_cases hlt : i < selected k
      · exact ih hlt
      by_cases he : i = selected k
      · exact ⟨k,he⟩
      have hne : i ≠ selected k+1 := by
        intro h
        subst i
        exact not_ready_second ((second_iff _).2 (selected_ready k)) hi
      have hl : selected k+2 ≤ i := by omega
      exact (Nat.find_min (ready_unbounded (selected k+2)) hk ⟨hl,hi⟩).elim
  exact aux (i+1) (Nat.lt_of_succ_le (selected_lower (i+1)))

theorem digit_first (i : ℕ) (h : Ready (states i)) : digit (states i) = (states i).curr := by
  simp [digit,h.1,h]

theorem digit_second (i : ℕ) (h : (states i).second = true) :
    digit (states i) = ⌊((states i).curr:ℝ)^(18/25:ℝ)⌋₊ := by
  have hp : (1:ℝ) ≤ (states i).curr := Nat.one_le_cast.mpr
    ((Nat.succ_pos i).trans_le (states_lower i))
  have hf : (1:ℝ) ≤ ((states i).curr:ℝ)^(18/25:ℝ) := Real.one_le_rpow hp (by norm_num)
  simp [digit,h,hf]

theorem digit_ordinary (i : ℕ) (h : ¬Ready (states i)) (hs : (states i).second = false) :
    digit (states i) = 1 := by simp [digit,h,hs]

theorem sparse_pairs_exist : ∃ ω : ℝ, ∃ hw : Irrational ω, Nonempty (SparsePairs hw) := by
  obtain ⟨ω,hw,h₁,h⟩ := realized
  let n : ℕ → ℕ := fun j => selected j+1
  have hrec (i : ℕ) : CF.den hw (i+2) =
      digit (states i)*CF.den hw (i+1)+CF.den hw i := by
    rw [(h (i+1)).2,(h i).2,(h i).1]
    rfl
  refine ⟨ω,hw,⟨⟨n,by unfold n; omega,fun j => by unfold n; have := selected_sep j; omega,
    h₁,?_,?_,?_,?_⟩⟩⟩
  · intro j
    dsimp [n]
    rw [show selected j+1+1=selected j+2 by omega, hrec,
      digit_first _ (selected_ready j),← (h (selected j)).2,pow_two]
  · intro j
    dsimp [n]
    rw [hrec,digit_second _ ((second_iff _).2 (selected_ready j)),← (h (selected j+1)).2]
  · intro i hi hs
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hnot : ¬Ready (states i) := by
      intro he
      obtain ⟨j,hj⟩ := selected_complete i he
      exact (hs j).1 (by simp [n,hj,Nat.succ_eq_add_one])
    have hfalse : (states i).second = false := by
      cases i with
      | zero => rfl
      | succ i =>
        cases hb : (states (i+1)).second
        · rfl
        · obtain ⟨j,hj⟩ := selected_complete i ((second_iff _).1 hb)
          exact ((hs j).2 (by simp [n,hj,Nat.succ_eq_add_one])).elim
    simpa [digit_ordinary i hnot hfalse, Nat.succ_eq_add_one] using hrec i
  · intro j
    change ((CF.den hw (selected (j+1)+1):ℕ):ℝ)^(4-r) ≤
      ((CF.den hw (selected j+1+2):ℕ):ℝ)^(2-r)
    rw [(h (selected (j+1))).2,(h (selected j+2)).2]
    have he := (selected_ready (j+1)).2
    have hq : (states (selected j+2)).curr ≤ (states (selected (j+1))).floorQ := by
      rw [← after_pair (selected_ready j)]
      exact floorQ_mono (selected_sep j)
    exact he.trans (Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr ((states_order (selected j+2)).1.trans_le (states_order _).2.1))
      (Nat.cast_le.mpr hq) (by norm_num [r]))

end KAM.III.Pairs

