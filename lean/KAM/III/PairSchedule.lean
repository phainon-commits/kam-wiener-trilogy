import KAM.III.PairBase
import KAM.II.JumpRealize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace KAM.III.Pairs
open KAM.I Filter Topology

structure State where
  prev : ℕ
  curr : ℕ
  floorQ : ℕ
  second : Bool

def Ready (u : State) : Prop :=
  u.second = false ∧ (u.curr:ℝ)^(4-r) ≤ (u.floorQ:ℝ)^(2-r)

open Classical in
def digit (u : State) : ℕ :=
  if u.second then max 1 ⌊(u.curr:ℝ)^(18/25:ℝ)⌋₊
  else if Ready u then u.curr else 1

open Classical in
def step (u : State) : State :=
  let v := digit u * u.curr + u.prev
  ⟨u.curr,v,if u.second then v else u.floorQ,decide (Ready u)⟩

def states : ℕ → State
  | 0 => ⟨1,1,1,false⟩
  | i+1 => step (states i)

def digits : ℕ → ℕ
  | 0 => 1
  | i+1 => digit (states i)

theorem states_order (i : ℕ) :
    0 < (states i).prev ∧ (states i).prev ≤ (states i).curr ∧
    0 < (states i).floorQ ∧ (states i).floorQ ≤ (states i).curr := by
  induction i with
  | zero => norm_num [states]
  | succ i ih =>
    let u := states i
    obtain ⟨hp,hpc,hl,hlc⟩ := ih
    have hd : 0 < digit u := by
      unfold digit
      split
      · exact Nat.zero_lt_one.trans_le (le_max_left _ _)
      · split
        · exact hp.trans_le hpc
        · decide
    have hmul := Nat.le_mul_of_pos_left u.curr hd
    have hlt : u.curr < digit u*u.curr+u.prev := by
      have H : 0 < u.prev := hp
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
  | succ i =>
    change 0 < digit (states i)
    unfold digit
    split
    · exact Nat.zero_lt_one.trans_le (le_max_left _ _)
    · split
      · exact (states_order i).1.trans_le (states_order i).2.1
      · decide

theorem states_strict (i : ℕ) : (states i).curr < (states (i+1)).curr := by
  have hmul := Nat.le_mul_of_pos_left (states i).curr (digits_pos (i+1))
  have hp := (states_order i).1
  change (states i).curr < digit (states i)*(states i).curr+(states i).prev
  change (states i).curr ≤ digit (states i)*(states i).curr at hmul
  omega

theorem states_lower (i : ℕ) : i+1 ≤ (states i).curr := by
  induction i with
  | zero => norm_num [states]
  | succ i ih => have := states_strict i; omega

theorem second_iff (i : ℕ) : (states (i+1)).second = true ↔ Ready (states i) := by
  classical
  simp [states,step]

theorem not_ready_second {u : State} (h : u.second = true) : ¬Ready u := by
  intro hr
  have he := hr.1
  rw [h] at he
  cases he

theorem after_pair {i : ℕ} (hi : Ready (states i)) :
    (states (i+2)).floorQ = (states (i+2)).curr := by
  have hs := (second_iff i).2 hi
  change (step (states (i+1))).floorQ = (step (states (i+1))).curr
  simp [step,hs]

theorem floorQ_mono : Monotone (fun i => (states i).floorQ) := by
  apply monotone_nat_of_le_succ
  intro i
  change (states i).floorQ ≤ (step (states i)).floorQ
  unfold step
  split
  · exact (states_order i).2.2.2.trans (states_strict i).le
  · rfl

theorem ready_unbounded (N : ℕ) : ∃ i ≥ N, Ready (states i) := by
  by_contra! h
  have hs (i : ℕ) : (states (N+i+1)).second = false := by
    have hn := h (N+i) (Nat.le_add_right _ _)
    have he : (states (N+i+1)).second ≠ true := fun hh => hn ((second_iff _).1 hh)
    cases hb : (states (N+i+1)).second
    · rfl
    · exact (he hb).elim
  have hQ (i : ℕ) : (states (N+1+i)).floorQ = (states (N+1)).floorQ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hb : (states (N+1+i)).second = false := by
        simpa only [Nat.add_right_comm N 1 i] using hs i
      change (step (states (N+1+i))).floorQ = _
      simp [step,hb,ih]
  have hr : 0 < r-4 := by norm_num [r]
  have hlim : Tendsto (fun x : ℝ => x^(4-r)) atTop (𝓝 0) := by
    simpa only [show -(r-4)=4-r by ring] using tendsto_rpow_neg_atTop hr
  have hp : 0 < ((states (N+1)).floorQ:ℝ)^(2-r) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (states_order (N+1)).2.2.1) _
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hp))
  obtain ⟨i,hi⟩ := exists_nat_gt R
  have hx : R ≤ ((states (N+1+i)).curr:ℝ) := hi.le.trans
    (Nat.cast_le.mpr (by have := states_lower (N+1+i); omega))
  apply h (N+1+i) (by omega)
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_right_comm N 1 i] using hs i
  · rw [hQ]
    exact (hR _ hx).le

theorem realized :
    ∃ ω : ℝ, ∃ hw : Irrational ω, CF.den hw 1 = 1 ∧
      ∀ i, CF.den hw i=(states i).prev ∧ CF.den hw (i+1)=(states i).curr := by
  obtain ⟨ω,hw,_,_,_,_,h₁,hR⟩ := KAM.II.Jump.realizes_digits digits digits_pos
  refine ⟨ω,hw,h₁,?_⟩
  intro i
  induction i with
  | zero => exact ⟨CF.den_zero hw,h₁⟩
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    rw [show i+1+1=i+2 by omega,hR,ih.1,ih.2]
    rfl

end KAM.III.Pairs

