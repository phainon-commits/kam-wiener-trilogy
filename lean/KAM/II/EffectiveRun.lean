import KAM.II.EffectiveRunScalar
import KAM.II.EffectiveFinal

/-! First-hit search followed by dispatch to the finite table program. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic.Run

inductive Search (cutoff : ℕ) : State → ℕ → State → Prop
  | stop {u} : guard cutoff u = true → Search cutoff u guardInst.spend u
  | step {u v k} : guard cutoff u = false →
      Search cutoff (nextProgram u) k v →
      Search cutoff u (guardInst.spend + nextSpend + k) v

/-- A path cannot skip an eligible denominator, even if a later one
would produce another valid width. -/
theorem Search.stop_of_hit {cutoff k : ℕ} {u v : State}
    (hit : cutoff < u.Q) (h : Search cutoff u k v) :
    k = guardInst.spend ∧ v = u := by
  cases h with
  | stop _ => exact ⟨rfl,rfl⟩
  | step rejected _ => exact (not_lt_of_ge (guard_false.mp rejected) hit).elim

theorem search_of_path {cutoff n : ℕ} (path : ℕ → State)
    (next : ∀ j, nextProgram (path j) = path (j+1))
    (below : ∀ j < n, (path j).Q ≤ cutoff)
    (above : cutoff < (path n).Q) :
    Search cutoff (path 0) (guardInst.spend + n*(guardInst.spend + nextSpend)) (path n) := by
  induction n generalizing path with
  | zero =>
    simpa using Search.stop (guard_true.mpr above)
  | succ n ih =>
    have tail := ih (fun j => path (j+1)) (fun j => next (j+1))
      (fun j hj => below (j+1) (Nat.succ_lt_succ hj)) above
    have tail' : Search cutoff (nextProgram (path 0))
        (guardInst.spend + n*(guardInst.spend + nextSpend)) (path (n+1)) := by
      rw [next 0]
      exact tail
    have step := Search.step (guard_false.mpr (below 0 (Nat.zero_lt_succ n))) tail'
    convert step using 1
    rw [Nat.succ_mul]
    omega

def preludeSpend (k : ℕ) := cutoffInst.spend + firstSpend + k + sizeInst.spend + capInst.spend

theorem prelude_le {N i : ℕ} (hi : i ≤ 8*(N+1)) :
    preludeSpend (guardInst.spend + i*(guardInst.spend + nextSpend)) ≤ searchCost N := by
  change 13 + 10 + (1 + i*(1+8)) + 10 + 1 ≤ 32*(8*(N+1)+3)
  omega

theorem first_search {ω : ℝ} (h : Irrational ω) (N : ℕ) :
    ∃ v k, Search (cutoffProgram N) (firstProgram ω) k v ∧
      v.Q = (chosen h N).Q ∧ preludeSpend k ≤ searchCost N := by
  obtain ⟨hi,hbelow,habove,hQ⟩ := found h N
  refine ⟨walk ω (index h N), guardInst.spend + index h N*(guardInst.spend + nextSpend),
    ?_,hQ,prelude_le hi⟩
  rw [cutoffProgram_eq,firstProgram_eq]
  exact search_of_path (walk ω) (fun j => nextProgram_eq _) hbelow habove

/-- The discrete cutoffs and support sizes parameterize the machine family.
The width index is selected by the computed result of the prelude. -/
inductive Execution (τ r s : ℝ) (N m : ℕ) (p : Data) : ℕ → ℝ → ℕ → Prop
  | dispatch {u searchCost tableCost} :
      Search (cutoffProgram N) (firstProgram p.ω) searchCost u →
      Cost (exponents r s) (inputs τ r s) tableCost
        (fun p' => (answer p'.ω τ r s N (capProgram N m) (sizeProgram u p.t) p'.t p'.R : ℂ)) →
      Execution τ r s N m p (sizeProgram u p.t)
        (answer p.ω τ r s N (capProgram N m) (sizeProgram u p.t) p.t p.R)
        (preludeSpend searchCost + 32*tableCost)

theorem execute (τ r s : ℝ) {N m W B : ℕ} (p : Data) (h : Irrational p.ω)
    (hW : W = (chosen h N).W p.t) (hc : Computed τ r s N (min N m) W B) :
    ∃ k, Execution τ r s N m p W (answer p.ω τ r s N (min N m) W p.t p.R) k ∧
      k ≤ W^(B*(min N m+1)) := by
  obtain ⟨v,k,hk,hQ,hk'⟩ := first_search h N
  obtain ⟨j,hj,hj'⟩ := hc
  have hv : sizeProgram v p.t = W := by
    rw [sizeProgram_eq,hW,Window.W,hQ]
  refine ⟨preludeSpend k + 32*j, ?_, (Nat.add_le_add_right hk' _).trans hj'⟩
  rw [← hv, ← capProgram_eq] at hj ⊢
  exact Execution.dispatch hk hj

/-- The strict-gap output is independent of the unused endpoint slot. -/
theorem answer_independent {τ r s : ℝ} (h : 2*τ < r-s)
    (ω t R R' : ℝ) (N m W : ℕ) :
    answer ω τ r s N m W t R = answer ω τ r s N m W t R' := by
  simp [answer,output,baseline,h]

end KAM.II.Effective.Arithmetic.Run

namespace KAM.II
open Effective Effective.Arithmetic

/-- Both evaluations execute the first-hit search. At equality the exact
baseline is an input; in the strict regime the table scans it. -/
theorem th_effective_run {τ γ s : ℝ} (htau : 1 ≤ τ) (hg : 0 < γ) (hs : 0 ≤ s) (r : ℝ) :
    ∃ (B : ℕ) (E T : ℝ), 0 < E ∧ 0 < T ∧
      ∀ {ω : ℝ} (a : Assumptions ω τ γ r s) (N m : ℕ) {t R : ℝ}, 0 < t → t ≤ T →
      (r-s = 2*τ → R = rho ω (r-s) N) →
      let W := (chosen a.irr N).W t
      let p : Data := ⟨ω,t,R⟩
      (∃ Λ k, Run.Execution τ r s N N p W Λ k ∧
        k ≤ W^(B*(N+1)) ∧ Precision ω r s N (fun _ => True) t Λ E) ∧
      (∃ Λ k, Run.Execution τ r s N m p W Λ k ∧
        k ≤ W^(B*(min N m+1)) ∧ k ≤ W^(B*(m+1)) ∧
        Precision ω r s N (Sparse m) t Λ E) := by
  obtain ⟨B,E,T,he,hT,h⟩ := th_effective htau hg hs r
  refine ⟨B,E,T,he,hT,?_⟩
  intro ω a N m t R ht ht' hR
  let W := (chosen a.irr N).W t
  let p : Data := ⟨ω,t,R⟩
  obtain ⟨hu,hpu,hv,hpv⟩ := h a N m ht ht' hR
  have uncapped : Computed τ r s N (min N N) W B := by simpa only [min_self] using hu
  obtain ⟨ku,htu,hku⟩ := Run.execute τ r s p (N:=N) (m:=N) (W:=W) a.irr rfl uncapped
  rw [min_self] at htu hku
  obtain ⟨kv,htv,hkv⟩ := Run.execute τ r s p (N:=N) (m:=m) (W:=W) a.irr rfl hv
  have hm : B*(min N m+1) ≤ B*(m+1) :=
    Nat.mul_le_mul_left B (Nat.succ_le_succ (min_le_right N m))
  have hw : 0 < W := (by decide : 0 < 2).trans_le ((chosen a.irr N).W_ge t)
  exact ⟨⟨_,ku,htu,hku,hpu⟩, ⟨_,kv,htv,hkv,hkv.trans (Nat.pow_le_pow_right hw hm),hpv⟩⟩

end KAM.II
