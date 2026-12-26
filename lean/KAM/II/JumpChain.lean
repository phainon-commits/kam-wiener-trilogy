import KAM.I.ConvergentPair
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace KAM.II.Jump
open Set

/-- A chain of fractional parts with prescribed positive integer digits. -/
structure Chain (a : ℕ → ℕ) where
  x : ℕ → ℝ
  pos : ∀ n, 0 < x n
  lt_one : ∀ n, x n < 1
  eqn : ∀ n, ((a n:ℝ)+x (n+1))*x n = 1

theorem Chain.reciprocal {a : ℕ → ℕ} (X : Chain a) (n : ℕ) :
    1 / X.x n = (a n:ℝ) + X.x (n+1) :=
  (div_eq_iff (X.pos n).ne').2 (X.eqn n).symm

private def finiteTail (a : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, n => 1/((a n:ℝ)+finiteTail a k (n+1))

private theorem finiteTail_bounds {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    ∀ n, finiteTail a k n ∈ Icc (0:ℝ) 1 := by
  induction k with
  | zero => intro n; simp [finiteTail]
  | succ k ih =>
    intro n
    have han : (1:ℝ) ≤ a n := Nat.one_le_cast.mpr (ha n)
    have hT := (ih (n+1)).1
    have hS : 0 < (a n:ℝ)+finiteTail a k (n+1) := by linarith
    exact ⟨(one_div_pos.mpr hS).le,(div_le_one₀ hS).2 (by linarith)⟩

private def cube : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ => Icc (0:ℝ) 1)

private def condition (a : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℝ) :=
  {x | ((a n:ℝ)+x (n+1))*x n = 1}

private def prefixes (a : ℕ → ℕ) (m : ℕ) : Set (ℕ → ℝ) :=
  cube ∩ ⋂ n : Fin m, condition a n

private theorem cube_compact : IsCompact cube :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem cube_closed : IsClosed cube := cube_compact.isClosed

private theorem condition_closed (a : ℕ → ℕ) (n : ℕ) : IsClosed (condition a n) :=
  isClosed_eq ((continuous_const.add (continuous_apply (n+1))).mul (continuous_apply n))
    continuous_const

private theorem prefixes_closed (a : ℕ → ℕ) (m : ℕ) : IsClosed (prefixes a m) :=
  cube_closed.inter (isClosed_iInter (fun n : Fin m => condition_closed a n))

private theorem prefixes_nonempty {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (m : ℕ) :
    (prefixes a m).Nonempty := by
  let x : ℕ → ℝ := fun n => finiteTail a (m-n) n
  refine ⟨x,?_,mem_iInter.mpr ?_⟩
  · intro n _
    exact finiteTail_bounds ha _ _
  · intro n
    have hd : m-n.val = (m-(n.val+1))+1 := by omega
    change ((a n.val:ℝ)+finiteTail a (m-(n.val+1)) (n.val+1))*finiteTail a (m-n.val) n.val=1
    rw [hd, finiteTail]
    have hD : 0 < (a n.val:ℝ)+finiteTail a (m-(n.val+1)) (n.val+1) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (ha _)) (finiteTail_bounds ha _ _).1
    field_simp [hD.ne']

theorem chain_exists (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) : Nonempty (Chain a) := by
  have hmono (m : ℕ) : prefixes a (m+1) ⊆ prefixes a m := by
    intro x hx
    refine ⟨hx.1,mem_iInter.mpr ?_⟩
    intro j
    exact mem_iInter.mp hx.2 ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩
  have h0 : IsCompact (prefixes a 0) :=
    cube_compact.of_isClosed_subset (prefixes_closed a 0) (fun _ hx => hx.1)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (prefixes a) hmono (prefixes_nonempty ha) h0 (prefixes_closed a)
  have hCube : x ∈ cube := (mem_iInter.mp hx 0).1
  have hx0 (n : ℕ) : 0 ≤ x n := (hCube n (mem_univ _)).1
  have he (n : ℕ) : ((a n:ℝ)+x (n+1))*x n=1 :=
    mem_iInter.mp (mem_iInter.mp hx (n+1)).2 ⟨n,Nat.lt_succ_self n⟩
  have hp (n : ℕ) : 0 < x n := by
    apply lt_of_le_of_ne (hx0 n)
    intro h
    have hh := he n
    rw [← h,mul_zero] at hh
    norm_num at hh
  refine ⟨⟨x,hp,?_,he⟩⟩
  intro n
  have ha₁ : (1:ℝ) ≤ a n := Nat.one_le_cast.mpr (ha n)
  have ha₂ : 1 < (a n:ℝ)+x (n+1) := by linarith [hp (n+1)]
  have hh := (eq_div_iff (zero_lt_one.trans ha₂).ne').2 ((mul_comm _ _).trans (he n))
  rw [hh]
  exact (div_lt_one₀ (zero_lt_one.trans ha₂)).2 ha₂

end KAM.II.Jump


