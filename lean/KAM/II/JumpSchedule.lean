import KAM.II.JumpRealize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace KAM.II.Jump
open Filter

structure JumpState where
  prev : ℕ
  curr : ℕ
  last : ℕ
  blocked : Bool

def Ready (β A : ℝ) (u : JumpState) : Prop :=
  u.blocked = false ∧ (u.curr:ℝ)^(2*β-A) ≤ (u.last:ℝ)^(2-A)

open Classical in
def jumpDigit (β A : ℝ) (u : JumpState) : ℕ :=
  if Ready β A u then max 1 ⌊(u.curr:ℝ)^(β-1)⌋₊ else 1

open Classical in
def jumpStep (β A : ℝ) (u : JumpState) : JumpState :=
  let q := jumpDigit β A u*u.curr+u.prev
  ⟨u.curr,q,if Ready β A u then q else u.last,decide (Ready β A u)⟩

def trajectory (β A : ℝ) : ℕ → JumpState
  | 0 => ⟨1,2,1,false⟩
  | n+1 => jumpStep β A (trajectory β A n)

def jumpDigits (β A : ℝ) : ℕ → ℕ
  | 0 => 2
  | n+1 => jumpDigit β A (trajectory β A n)

theorem jumpDigit_pos (β A : ℝ) (u : JumpState) : 0 < jumpDigit β A u := by
  unfold jumpDigit
  split
  · exact Nat.zero_lt_one.trans_le (le_max_left _ _)
  · decide

theorem jumpDigits_pos (β A : ℝ) (n : ℕ) : 0 < jumpDigits β A n := by
  cases n with
  | zero => norm_num [trajectory,jumpDigits]
  | succ n => exact jumpDigit_pos β A _

theorem jumpStep_prev (β A : ℝ) (u : JumpState) : (jumpStep β A u).prev = u.curr := rfl
theorem jumpStep_curr (β A : ℝ) (u : JumpState) :
    (jumpStep β A u).curr = jumpDigit β A u*u.curr+u.prev := rfl

theorem trajectory_order (β A : ℝ) (n : ℕ) :
    0 < (trajectory β A n).last ∧ (trajectory β A n).last ≤ (trajectory β A n).curr ∧
      0 < (trajectory β A n).prev ∧ (trajectory β A n).prev < (trajectory β A n).curr := by
  induction n with
  | zero => norm_num [trajectory,jumpDigits]
  | succ n ih =>
    let u := trajectory β A n
    obtain ⟨hl,hl',hp,hpc⟩ := ih
    have hc : u.curr < (jumpStep β A u).curr := by
      have hs := Nat.le_mul_of_pos_left u.curr (jumpDigit_pos β A u)
      have hpU : 0 < u.prev := hp
      rw [jumpStep_curr]
      omega
    show 0 < (jumpStep β A u).last ∧ (jumpStep β A u).last ≤ (jumpStep β A u).curr ∧
      0 < (jumpStep β A u).prev ∧ (jumpStep β A u).prev < (jumpStep β A u).curr
    refine ⟨?_,?_,hp.trans hpc,hc⟩
    · unfold jumpStep
      split
      · exact (hp.trans hpc).trans hc
      · exact hl
    · unfold jumpStep
      split
      · rfl
      · exact hl'.trans hc.le

theorem trajectory_strict (β A : ℝ) :
    StrictMono (fun n => (trajectory β A n).curr) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (trajectory_order β A (n+1)).2.2.2
  exact h

theorem trajectory_lower (β A : ℝ) (n : ℕ) : n+2 ≤ (trajectory β A n).curr := by
  induction n with
  | zero => norm_num [trajectory,jumpDigits]
  | succ n ih =>
    have h : (trajectory β A n).curr < (trajectory β A (n+1)).curr :=
      trajectory_strict β A (Nat.lt_succ_self n)
    omega

theorem trajectory_last (β A : ℝ) (n : ℕ) :
    (trajectory β A n).last ≤ (trajectory β A (n+1)).last := by
  change (trajectory β A n).last ≤ (jumpStep β A (trajectory β A n)).last
  unfold jumpStep
  split
  · exact ((trajectory_order β A n).2.1).trans
      (trajectory_strict β A (Nat.lt_succ_self n)).le
  · rfl

theorem trajectory_last_eq (β A : ℝ) (n : ℕ) (h : Ready β A (trajectory β A n)) :
    (trajectory β A (n+1)).last = (trajectory β A (n+1)).curr := by
  simp [trajectory, jumpStep,h]

theorem trajectory_not_ready (β A : ℝ) (n : ℕ)
    (hn : ¬Ready β A (trajectory β A n)) :
    (trajectory β A (n+1)).last = (trajectory β A n).last ∧
      (trajectory β A (n+1)).blocked = false := by
  simp [trajectory,jumpStep,hn]

theorem ready_separated (β A : ℝ) (n : ℕ) (h : Ready β A (trajectory β A n)) :
    ¬Ready β A (trajectory β A (n+1)) := by
  intro hn
  have hh := hn.1
  simp [trajectory,jumpStep,h] at hh

theorem jumps_unbounded (β A : ℝ) (hA : 2*β < A) (N : ℕ) :
    ∃ n ≥ N, Ready β A (trajectory β A n) := by
  by_contra! h
  have hlast (n : ℕ) : (trajectory β A (N+n)).last = (trajectory β A N).last := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, (trajectory_not_ready β A (N+n) (h _ (Nat.le_add_right _ _))).1, ih]
  have hlim : Tendsto (fun x : ℝ => x^(2*β-A)) atTop (nhds 0) := by
    simpa only [show -(A-2*β) = 2*β-A by ring] using
      tendsto_rpow_neg_atTop (show 0 < A-2*β by linarith)
  have hPos : 0 < ((trajectory β A N).last:ℝ)^(2-A) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((trajectory_order β A N).1)) _
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hPos))
  obtain ⟨j,hj⟩ := exists_nat_gt R
  let n := N+j+1
  have hn : N ≤ n := by unfold n; omega
  have hb : (trajectory β A n).blocked = false := by
    exact (trajectory_not_ready β A (N+j) (h _ (Nat.le_add_right _ _))).2
  have hl : (trajectory β A n).last = (trajectory β A N).last := by
    simpa only [n,Nat.add_assoc] using hlast (j+1)
  have hc : R ≤ ((trajectory β A n).curr:ℝ) := hj.le.trans
    (Nat.cast_le.mpr (by have := trajectory_lower β A n; unfold n at *; omega))
  exact h n hn ⟨hb,by rw [hl]; exact (hR _ hc).le⟩

end KAM.II.Jump

