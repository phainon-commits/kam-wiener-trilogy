import KAM.II.JumpRealize

/-! A positive digit schedule using the first hit of the shortened delay. -/
noncomputable section
namespace KAM.Supplement.Mask
open KAM.I Classical

structure State where
  prev : ℕ
  curr : ℕ
  floorQ : ℕ
  second : Bool

def threshold (q : ℕ) : ℝ := (q:ℝ)^(301/101:ℝ)/32

def Ready (u : State) : Prop :=
  u.second = false ∧ threshold u.floorQ ≤ (u.curr:ℝ)

def digit (u : State) : ℕ :=
  if u.second then max 1 ⌊(u.curr:ℝ)^(18/25:ℝ)⌋₊
  else if Ready u then u.curr else 1

def step (u : State) : State :=
  let v := digit u * u.curr + u.prev
  ⟨u.curr,v,if u.second then v else u.floorQ,decide (Ready u)⟩

def maskStates : ℕ → State :=
  Nat.rec (motive := fun _ => State) ⟨1,32,32,false⟩ (fun _ u => step u)

def digits (i : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) i 32 (fun n => digit (maskStates n))

private theorem digit_pos {u : State} (hu : 0 < u.curr) : 0 < digit u := by
  unfold digit
  split
  · exact Nat.zero_lt_one.trans_le (le_max_left _ _)
  · split
    · exact hu
    · decide

theorem states_order (i : ℕ) :
    0 < (maskStates i).prev ∧ (maskStates i).prev ≤ (maskStates i).curr ∧
    0 < (maskStates i).floorQ ∧ (maskStates i).floorQ ≤ (maskStates i).curr := by
  induction i with
  | zero => decide
  | succ i ih =>
    let u := maskStates i
    obtain ⟨hp,hpc,hl,hlc⟩ := ih
    have hu : 0 < u.curr := hp.trans_le hpc
    have hmul : u.curr ≤ digit u*u.curr := Nat.le_mul_of_pos_left _ (digit_pos hu)
    have hlt : u.curr < digit u*u.curr+u.prev := by
      have h : 0 < u.prev := hp
      omega
    change 0 < u.curr ∧ u.curr ≤ digit u*u.curr+u.prev ∧
      0 < (step u).floorQ ∧ (step u).floorQ ≤ digit u*u.curr+u.prev
    refine ⟨hp.trans_le hpc,hlt.le,?_,?_⟩
    · unfold step
      split
      · exact (hp.trans_le hpc).trans hlt
      · exact hl
    · unfold step
      split
      · rfl
      · exact hlc.trans hlt.le

theorem digits_pos (i : ℕ) : 0 < digits i := by
  cases i with
  | zero => decide
  | succ i => exact digit_pos ((states_order i).1.trans_le (states_order i).2.1)

theorem states_strict (i : ℕ) : (maskStates i).curr < (maskStates (i+1)).curr := by
  have hmul := Nat.le_mul_of_pos_left (maskStates i).curr (digits_pos (i+1))
  have hp := (states_order i).1
  change (maskStates i).curr < digit (maskStates i)*(maskStates i).curr+(maskStates i).prev
  change (maskStates i).curr ≤ digit (maskStates i)*(maskStates i).curr at hmul
  omega

theorem states_lower (i : ℕ) : i+1 ≤ (maskStates i).curr := by
  induction i with
  | zero => decide
  | succ i ih => have := states_strict i; omega

theorem states_large (i : ℕ) : 32 ≤ (maskStates i).curr := by
  induction i with
  | zero => decide
  | succ i ih => exact ih.trans (states_strict i).le

theorem second_iff (i : ℕ) : (maskStates (i+1)).second = true ↔ Ready (maskStates i) := by
  change (step (maskStates i)).second = true ↔ Ready (maskStates i)
  simp [step]

theorem second_false_iff (i : ℕ) :
    (maskStates (i+1)).second = false ↔ ¬Ready (maskStates i) := by
  change (step (maskStates i)).second = false ↔ ¬Ready (maskStates i)
  simp [step]

theorem not_ready_second {u : State} (h : u.second = true) : ¬Ready u := by
  intro hr
  have he := hr.1
  rw [h] at he
  cases he

theorem after_pair {i : ℕ} (hi : Ready (maskStates i)) :
    (maskStates (i+2)).second = false ∧
    (maskStates (i+2)).floorQ = (maskStates (i+2)).curr := by
  have hs := (second_iff i).2 hi
  refine ⟨(second_false_iff (i+1)).2 (not_ready_second hs),?_⟩
  change (step (maskStates (i+1))).floorQ = (step (maskStates (i+1))).curr
  simp [step,hs]

theorem ready_unbounded (N : ℕ) : ∃ i ≥ N, Ready (maskStates i) := by
  by_contra! h
  have hf (i : ℕ) : (maskStates (N+i+1)).second = false :=
    (second_false_iff _).2 (h (N+i) (Nat.le_add_right _ _))
  have hQ (i : ℕ) : (maskStates (N+1+i)).floorQ = (maskStates (N+1)).floorQ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hb : (maskStates (N+1+i)).second = false := by
        simpa only [Nat.add_right_comm N 1 i] using hf i
      change (step (maskStates (N+1+i))).floorQ = _
      simp [step,hb,ih]
  obtain ⟨i,hi⟩ := exists_nat_gt (threshold (maskStates (N+1)).floorQ)
  apply h (N+1+i) (by omega)
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_right_comm N 1 i] using hf i
  · rw [hQ]
    exact hi.le.trans (Nat.cast_le.mpr (by have := states_lower (N+1+i); omega))

theorem realized :
    ∃ ω : ℝ, ∃ hw : Irrational ω,
      ∀ i, CF.den hw i=(maskStates i).prev ∧ CF.den hw (i+1)=(maskStates i).curr := by
  obtain ⟨ω,hw,_,_,_,_,h₁,hR⟩ := KAM.II.Jump.realizes_digits digits digits_pos
  refine ⟨ω,hw,?_⟩
  intro i
  induction i with
  | zero => exact ⟨CF.den_zero hw,h₁⟩
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    rw [show i+1+1=i+2 by omega,hR,ih.1,ih.2]
    rfl

def selected : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.find (ready_unbounded 0))
    (fun _ n => Nat.find (ready_unbounded (n+2)))

theorem selected_ready (j : ℕ) : Ready (maskStates (selected j)) := by
  cases j with
  | zero => exact (Nat.find_spec (ready_unbounded 0)).2
  | succ j => exact (Nat.find_spec (ready_unbounded (selected j+2))).2

theorem selected_sep (j : ℕ) : selected j+2 ≤ selected (j+1) :=
  (Nat.find_spec (ready_unbounded (selected j+2))).1

theorem selected_lower (j : ℕ) : j ≤ selected j := by
  induction j with
  | zero => omega
  | succ j ih => have := selected_sep j; omega

theorem selected_complete (i : ℕ) (hi : Ready (maskStates i)) :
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

theorem digit_first (i : ℕ) (h : Ready (maskStates i)) : digit (maskStates i) = (maskStates i).curr := by
  simp [digit,h.1,h]

theorem digit_second (i : ℕ) (h : (maskStates i).second = true) :
    digit (maskStates i) = ⌊((maskStates i).curr:ℝ)^(18/25:ℝ)⌋₊ := by
  have hp : (1:ℝ) ≤ (maskStates i).curr := Nat.one_le_cast.mpr
    ((Nat.succ_pos i).trans_le (states_lower i))
  have hf : (1:ℝ) ≤ ((maskStates i).curr:ℝ)^(18/25:ℝ) := Real.one_le_rpow hp (by norm_num)
  simp [digit,h,hf]

theorem digit_ordinary (i : ℕ) (h : ¬Ready (maskStates i)) (hs : (maskStates i).second = false) :
    digit (maskStates i) = 1 := by simp [digit,h,hs]

private theorem next_not_ready (j i : ℕ) (hl : selected j+2 ≤ i)
    (hu : i < selected (j+1)) : ¬Ready (maskStates i) :=
  fun h => Nat.find_min (ready_unbounded (selected j+2)) hu ⟨hl,h⟩

/-- The second-jump denominator stays fixed in the waiting state up to the first hit. -/
theorem states_between (j i : ℕ) (hl : selected j+2 ≤ i) (hu : i ≤ selected (j+1)) :
    (maskStates i).second = false ∧ (maskStates i).floorQ = (maskStates (selected j+2)).curr := by
  induction i, hl using Nat.le_induction with
  | base => exact after_pair (selected_ready j)
  | succ i hl ih =>
    have hi : i < selected (j+1) := Nat.lt_of_succ_le hu
    obtain ⟨hfalse,hfloor⟩ := ih hi.le
    refine ⟨(second_false_iff i).2 (next_not_ready j i hl hi),?_⟩
    change (step (maskStates i)).floorQ = _
    simp [step,hfalse,hfloor]

theorem first_hit (j : ℕ) :
    threshold (maskStates (selected j+2)).curr ≤ ((maskStates (selected (j+1))).curr:ℝ) ∧
    ∀ i, selected j+2 ≤ i → i < selected (j+1) →
      ((maskStates i).curr:ℝ) < threshold (maskStates (selected j+2)).curr := by
  have hf := (states_between j (selected (j+1)) (selected_sep j) le_rfl).2
  have hr := (selected_ready (j+1)).2
  rw [hf] at hr
  refine ⟨hr,?_⟩
  intro i hl hu
  obtain ⟨hs,hf⟩ := states_between j i hl hu.le
  apply lt_of_not_ge
  intro h
  apply next_not_ready j i hl hu
  refine ⟨hs,?_⟩
  rwa [hf]

private theorem threshold_gt {q : ℕ} (hq : 32 ≤ q) : (q:ℝ) < threshold q := by
  have hq' : (32:ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (q:ℝ)^(2:ℝ) < (q:ℝ)^(301/101:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hq']) (by norm_num)
  rw [Real.rpow_two,pow_two] at hpow
  unfold threshold
  exact (lt_div_iff₀ (by norm_num)).2
    ((mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg q)).trans_lt hpow)

theorem selected_sep_strict (j : ℕ) : selected j+2 < selected (j+1) := by
  by_contra! h
  have he := le_antisymm h (selected_sep j)
  have hh := (first_hit j).1
  rw [he] at hh
  exact (not_le_of_gt (threshold_gt (states_large (selected j+2)))) hh

theorem first_hit_upper (j : ℕ) :
    ((maskStates (selected (j+1))).curr:ℝ) < 2*threshold (maskStates (selected j+2)).curr := by
  let i := selected (j+1)-1
  have hs := selected_sep_strict j
  have hl : selected j+2 ≤ i := by dsimp [i]; omega
  have hu : i < selected (j+1) := by dsimp [i]; omega
  have hp := (first_hit j).2 i hl hu
  have he : selected (j+1) = i+1 := by dsimp [i]; omega
  have hstep : (maskStates (selected (j+1))).curr ≤ 2*(maskStates i).curr := by
    have hord := digit_ordinary i (next_not_ready j i hl hu) (states_between j i hl hu.le).1
    rw [he]
    change digit (maskStates i)*(maskStates i).curr+(maskStates i).prev ≤ 2*(maskStates i).curr
    rw [hord,one_mul]
    have := (states_order i).2.1
    omega
  have hstep' : ((maskStates (selected (j+1))).curr:ℝ) ≤ 2*(maskStates i).curr := by
    exact_mod_cast hstep
  exact hstep'.trans_lt (mul_lt_mul_of_pos_left hp (by norm_num))

end KAM.Supplement.Mask
