import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Paper I, §5. The exact relation between the two arithmetic envelopes.
The natural number in H and D is the derivative loss, one less than the
Taylor order. Index zero carries no mass. -/

noncomputable section
namespace KAM.I.Envelope

structure Weight (K : ℕ → ℝ) : Prop where
  zero : K 0 = 0
  nonneg : ∀ q, 0 ≤ K q

def H (n : ℕ) (K : ℕ → ℝ) (q : ℕ) : ℝ := (q:ℝ)^n * K q

def cut (t : ℝ) (q : ℕ) : ℝ := min 1 (t * q)

def D (n : ℕ) (K : ℕ → ℝ) (t : ℝ) : ℝ := ⨆ q, H n K q * cut t q

def M (m : ℕ) (K : ℕ → ℝ) (t : ℝ) : ℝ := ⨆ q, K q * cut t q ^ m

/-- The high tail is zero-padded at the omitted indices. -/
def tail (n : ℕ) (K : ℕ → ℝ) (t : ℝ) : ℝ :=
  ⨆ q : ℕ, if 1 < t * q then H n K q else 0

variable {n m : ℕ} {K : ℕ → ℝ} {t B : ℝ}

theorem cut_nonneg (ht : 0 ≤ t) (q : ℕ) : 0 ≤ cut t q :=
  le_min zero_le_one (by positivity)

theorem cut_le_one (t : ℝ) (q : ℕ) : cut t q ≤ 1 := min_le_left _ _

theorem cut_le_mul (t : ℝ) (q : ℕ) : cut t q ≤ t * q := min_le_right _ _

theorem Weight.derived (h : Weight K) (n : ℕ) : Weight (H n K) := by
  refine ⟨by simp [H, h.zero], fun q => ?_⟩
  exact mul_nonneg (by positivity) (h.nonneg q)

theorem Weight.mono (h : Weight K) (hkn : m ≤ n) (q : ℕ) : H m K q ≤ H n K q := by
  rcases q with _ | q
  · simp [H, h.zero]
  · apply mul_le_mul_of_nonneg_right _ (h.nonneg _)
    exact pow_le_pow_right₀ (by simp) hkn

theorem Weight.bdd (h : Weight K) (hb : BddAbove (Set.range (H n K))) :
    BddAbove (Set.range K) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, ?_⟩
  rintro _ ⟨q,rfl⟩
  have hq := h.mono (Nat.zero_le n) q
  simp only [H, pow_zero, one_mul] at hq
  exact hq.trans (hb (Set.mem_range_self q))

theorem Weight.bddD (h : Weight K) (hb : BddAbove (Set.range (H n K))) (t : ℝ) :
    BddAbove (Set.range fun q => H n K q * cut t q) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, ?_⟩
  rintro _ ⟨q,rfl⟩
  exact (mul_le_of_le_one_right ((h.derived n).nonneg q) (cut_le_one t q)).trans
    (hb (Set.mem_range_self q))

theorem Weight.bddM (h : Weight K) (hb : BddAbove (Set.range K)) (ht : 0 ≤ t) (m : ℕ) :
    BddAbove (Set.range fun q => K q * cut t q ^ m) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, ?_⟩
  rintro _ ⟨q,rfl⟩
  exact (mul_le_of_le_one_right (h.nonneg q)
    (pow_le_one₀ (cut_nonneg ht _) (cut_le_one t _))).trans (hb (Set.mem_range_self q))

theorem Weight.bddTail (h : Weight K) (hb : BddAbove (Set.range (H n K))) (t : ℝ) :
    BddAbove (Set.range fun q : ℕ => if 1 < t * q then H n K q else (0:ℝ)) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, ?_⟩
  rintro _ ⟨q,rfl⟩
  have hq : H n K q ≤ b := hb (Set.mem_range_self q)
  change (if 1 < t * q then H n K q else 0) ≤ b
  split_ifs
  · exact hq
  · exact ((h.derived n).nonneg q).trans hq

theorem Weight.le_D (h : Weight K) (hb : BddAbove (Set.range (H n K))) (q : ℕ) :
    H n K q * cut t q ≤ D n K t := le_ciSup (h.bddD hb t) q

theorem Weight.le_M (h : Weight K) (hb : BddAbove (Set.range K)) (ht : 0 ≤ t) (q : ℕ) :
    K q * cut t q ^ m ≤ M m K t := le_ciSup (h.bddM hb ht m) q

theorem Weight.le_tail (h : Weight K) (hb : BddAbove (Set.range (H n K))) {q : ℕ}
    (hq : 1 < t * q) : H n K q ≤ tail n K t := by
  have hj := le_ciSup (h.bddTail hb t) q
  simpa [tail, hq] using hj

theorem Weight.D_nonneg (h : Weight K) (hb : BddAbove (Set.range (H n K))) (t : ℝ) :
    0 ≤ D n K t := by
  simpa [cut] using h.le_D (t := t) hb 0

theorem Weight.tail_le (h : Weight K) (hb : BddAbove (Set.range (H n K))) (t : ℝ) :
    tail n K t ≤ D n K t := by
  apply ciSup_le
  intro q
  split_ifs with hq
  · simpa [cut, min_eq_left hq.le] using h.le_D (t := t) hb q
  · exact h.D_nonneg hb t

theorem scaled_sup_le {f : ℕ → ℝ} (ht : 0 < t) (h : ∀ q, t * f q ≤ B) :
    t * (⨆ q, f q) ≤ B := by
  rw [← le_div_iff₀' ht]
  exact ciSup_le fun q => (le_div_iff₀' ht).2 (h q)

theorem scale_mode (n : ℕ) (K : ℕ → ℝ) (t : ℝ) (q : ℕ) :
    t^(n+1) * (H n K q * cut t q) = t * (K q * ((t*q)^n * cut t q)) := by
  rw [H, pow_succ, mul_pow]
  ring

theorem Weight.M_le_D (h : Weight K) (hb : BddAbove (Set.range (H n K))) (ht : 0 < t) :
    t * M (n+1) K t ≤ t^(n+1) * D n K t := by
  refine scaled_sup_le ht fun q => ?_
  calc
    _ ≤ t * (K q * ((t*q)^n * cut t q)) := by
      rw [pow_succ]
      have hc := cut_nonneg ht.le q
      have hk := h.nonneg q
      gcongr
      exact cut_le_mul t q
    _ = _ := (scale_mode n K t q).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.le_D hb q) (by positivity)

/-- Paper I, exact arithmetic split. No Diophantine hypothesis is required. -/
theorem Weight.split (h : Weight K) (hb : BddAbove (Set.range (H n K))) (ht : 0 < t) :
    t^(n+1) * D n K t = max (t * M (n+1) K t) (t^(n+1) * tail n K t) := by
  apply le_antisymm
  · refine scaled_sup_le (by positivity) fun q => ?_
    rcases le_or_gt (t * q) 1 with hq | hq
    · apply le_max_of_le_left
      rw [scale_mode, show cut t q = t*q from min_eq_right hq, ← pow_succ]
      have hq' := h.le_M (m := n+1) (h.bdd hb) ht.le q
      rw [show cut t q = t*q from min_eq_right hq] at hq'
      exact mul_le_mul_of_nonneg_left hq' ht.le
    · apply le_max_of_le_right
      rw [show cut t q = 1 from min_eq_left hq.le, mul_one]
      exact mul_le_mul_of_nonneg_left (h.le_tail hb hq) (by positivity)
  · exact max_le (h.M_le_D hb ht) (mul_le_mul_of_nonneg_left (h.tail_le hb t) (by positivity))

end KAM.I.Envelope
