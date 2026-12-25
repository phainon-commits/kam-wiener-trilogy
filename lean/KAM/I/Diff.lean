import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Paper I, §5.2. Differences of real-parameter maps, with vector-valued output. -/
namespace KAM.I.Grid

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Iterated forward difference, step h and base point x. -/
def diff (h : ℝ) : ℕ → (ℝ → Y) → ℝ → Y
  | 0, f, x => f x
  | n+1, f, x => diff h n f (x+h) - diff h n f x

theorem diff_sub (h : ℝ) (n : ℕ) (f g : ℝ → Y) (x : ℝ) :
    diff h n (fun z => f z - g z) x = diff h n f x - diff h n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [diff, ih]
    exact sub_sub_sub_comm _ _ _ _

theorem diff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → Y) (h : ℝ) (n : ℕ) (x : ℝ) :
    diff h n (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, diff h n (f i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff, ih, Finset.sum_sub_distrib]

theorem diff_smul [NormedSpace ℝ Y] (h : ℝ) (n : ℕ) (f : ℝ → ℝ) (v : Y) (x : ℝ) :
    diff h n (fun z => f z • v) x = diff h n f x • v := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff, ih, sub_smul]

theorem diff_const (h : ℝ) (n : ℕ) (v : Y) (x : ℝ) :
    diff h (n+1) (fun _ => v) x = 0 := by
  induction n generalizing x with
  | zero => simp [diff]
  | succ n ih => rw [diff, ih, ih, sub_self]

theorem diff_mul_id (h : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diff h (n+1) (fun z => z * f z) x =
      x * diff h (n+1) f x + (n+1 : ℝ) * h * diff h n f (x+h) := by
  induction n generalizing x with
  | zero => simp only [diff, Nat.cast_zero]; ring
  | succ n ih =>
    rw [diff, ih, ih, Nat.cast_succ]
    simp only [diff]
    ring

theorem diff_pow_lt (h : ℝ) {i n : ℕ} (hi : i < n) (x : ℝ) :
    diff h n (fun z => z^i) x = 0 := by
  induction i generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [pow_zero, diff_const]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp_rw [pow_succ']
      rw [diff_mul_id h n (fun z => z^i), ih (by omega), ih (by omega)]
      ring

theorem diff_pow_eq (h : ℝ) (n : ℕ) (x : ℝ) :
    diff h n (fun z => z^n) x = n.factorial * h^n := by
  induction n generalizing x with
  | zero => simp [diff]
  | succ n ih =>
    simp_rw [pow_succ']
    rw [diff_mul_id h n (fun z => z^n), diff_pow_lt h (Nat.lt_succ_self n), ih,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem diff_norm (h : ℝ) (n : ℕ) (f : ℝ → Y) (x M : ℝ)
    (hf : ∀ j : ℕ, j ≤ n → ‖f (x+j*h)‖ ≤ M) :
    ‖diff h n f x‖ ≤ 2^n * M := by
  induction n generalizing x with
  | zero => simpa [diff] using hf 0 le_rfl
  | succ n ih =>
    rw [diff]
    have hx := ih x (fun j hj => hf j (by omega))
    have hy := ih (x+h) (by
      intro j hj
      convert hf (j+1) (by omega) using 3
      push_cast
      ring)
    exact (norm_sub_le _ _).trans (by rw [pow_succ]; linarith)
end KAM.I.Grid
