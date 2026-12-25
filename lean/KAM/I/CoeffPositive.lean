import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace KAM.I.Coeff

/-- Ordered trees grouped in forests, for the Taylor expansion of composition. -/
inductive Packet where
  | empty
  | cons (head tail : Packet)
  | node (k : ℕ) (children : Packet)

namespace Packet

/-- True denotes one tree and false denotes a forest. -/
inductive Valid : Packet → Bool → Prop where
  | empty : Valid .empty false
  | cons {a b} : Valid a true → Valid b false → Valid (.cons a b) false
  | node {k t} : 0 < k → Valid t false → Valid (.node k t) true

def width : Packet → ℕ
  | .empty => 0
  | .cons a b => a.width + b.width
  | .node _ _ => 1

def degree : Packet → ℕ
  | .empty => 0
  | .cons a b => a.degree + b.degree
  | .node _ t => t.degree + 1

def derivatives : Packet → ℕ
  | .empty => 0
  | .cons a b => a.derivatives + b.derivatives
  | .node _ t => t.derivatives + t.width

def output : Packet → ℕ
  | .empty => 0
  | .cons a b => a.output + b.output
  | .node k t => k + t.output

theorem derivative_count (t : Packet) : t.degree = t.derivatives + t.width := by
  induction t with
  | empty => rfl
  | cons a b ia ib => simp only [degree, derivatives, width]; omega
  | node k t ih => simp only [degree, derivatives, width]; omega

theorem tree_width {t : Packet} (h : Valid t true) : t.width = 1 := by
  cases h
  rfl

/-- Magnitude after rescaling all derivatives by 2π. -/
noncomputable def magnitude (A c : ℕ → ℝ) : Packet → ℝ
  | .empty => 1
  | .cons a b => a.magnitude A c * b.magnitude A c
  | .node k t =>
      A (k+t.output) * c k * (k : ℝ)^t.width / (t.width.factorial : ℝ) *
        t.magnitude A c

theorem magnitude_nonneg (A c : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hc : ∀ n, 0 ≤ c n)
    (t : Packet) : 0 ≤ t.magnitude A c := by
  induction t with
  | empty => simp [magnitude]
  | cons a b ia ib => exact mul_nonneg ia ib
  | node k t ih =>
    simp only [magnitude]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (hA _) (hc _)) (by positivity))
        (by positivity)) ih

/-- Recursive weight retaining the complex differentiation factor and the
negative inverse multiplier. -/
noncomputable def weight (A c : ℕ → ℝ) : Packet → ℂ
  | .empty => 1
  | .cons a b => a.weight A c * b.weight A c
  | .node k t =>
      -(A (k+t.output) : ℂ) * c k * (Complex.I * k)^t.width /
        (t.width.factorial : ℂ) * t.weight A c

theorem common_phase (A c : ℕ → ℝ) (t : Packet) :
    t.weight A c =
      (-1 : ℂ)^t.degree * Complex.I^t.derivatives * t.magnitude A c := by
  induction t with
  | empty => simp [weight, degree, derivatives, magnitude]
  | cons a b ia ib =>
    simp only [weight, ia, ib, degree, derivatives, magnitude, Complex.ofReal_mul, pow_add]
    ring
  | node k t ih =>
    simp only [weight, ih, degree, derivatives, magnitude, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, pow_add,
      pow_one, mul_pow]
    ring


/-- Forest of b repeated leaf labels. -/
def leaves (k : ℕ) : ℕ → Packet
  | 0 => .empty
  | b+1 => .cons (.node k .empty) (leaves k b)

theorem leaves_valid (k b : ℕ) (hk : 0 < k) : Valid (leaves k b) false := by
  induction b with
  | zero => exact .empty
  | succ b ih => exact .cons (.node hk .empty) ih

@[simp] theorem leaves_width (k b : ℕ) : (leaves k b).width = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [leaves, width, ih, Nat.add_comm]

@[simp] theorem leaves_degree (k b : ℕ) : (leaves k b).degree = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [leaves, degree, ih, Nat.add_comm]

@[simp] theorem leaves_output (k b : ℕ) : (leaves k b).output = b*k := by
  induction b with
  | zero => simp [leaves, output]
  | succ b ih => simp [leaves, output, ih, Nat.add_comm, Nat.succ_mul]

@[simp] theorem leaves_magnitude (A c : ℕ → ℝ) (k b : ℕ) :
    (leaves k b).magnitude A c = (A k*c k)^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [leaves, magnitude, output, width, ih, pow_succ, mul_comm]

/-- The star term at q=p+b, with one high-frequency root and b low leaves. -/
theorem star_magnitude (A c : ℕ → ℝ) (p b : ℕ) :
    (.node p (leaves 1 b) : Packet).magnitude A c =
      A (p+b) * c p * (p : ℝ)^b / (b.factorial : ℝ) * (A 1*c 1)^b := by
  simp [magnitude]

/-- Any finite expansion by valid trees of the same degree has a common
complex phase and the displayed star gives a lower bound for its real
magnitude sum, provided it occurs among those terms. -/
theorem sum_phase_and_star {ι : Type*} (s : Finset ι) (term : ι → Packet)
    (A c : ℕ → ℝ) (p b : ℕ) (hv : ∀ i ∈ s, Valid (term i) true)
    (hd : ∀ i ∈ s, (term i).degree = b+1)
    (hA : ∀ n, 0 ≤ A n) (hc : ∀ n, 0 ≤ c n)
    (istar : ι) (hs : istar ∈ s) (hstar : term istar = .node p (leaves 1 b)) :
    (∑ i ∈ s, (term i).weight A c) =
      (-1 : ℂ)^(b+1) * Complex.I^b * ((∑ i ∈ s, (term i).magnitude A c : ℝ) : ℂ)
    ∧ A (p+b) * c p * (p : ℝ)^b / (b.factorial : ℝ) * (A 1*c 1)^b ≤
      ∑ i ∈ s, (term i).magnitude A c := by
  constructor
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have count := derivative_count (term i)
    rw [tree_width (hv i hi), hd i hi] at count
    have edges : (term i).derivatives = b := by omega
    rw [common_phase, hd i hi, edges]
  · have h := Finset.single_le_sum
      (f := fun i => (term i).magnitude A c)
      (fun i _ => magnitude_nonneg A c hA hc (term i)) hs
    rwa [hstar, star_magnitude] at h


/-- The same lower bound stated in the absolute complex Fourier coefficient. -/
theorem norm_sum_ge_star {ι : Type*} (s : Finset ι) (term : ι → Packet)
    (A c : ℕ → ℝ) (p b : ℕ) (hv : ∀ i ∈ s, Valid (term i) true)
    (hd : ∀ i ∈ s, (term i).degree = b+1)
    (hA : ∀ n, 0 ≤ A n) (hc : ∀ n, 0 ≤ c n)
    (istar : ι) (hs : istar ∈ s) (hstar : term istar = .node p (leaves 1 b)) :
    A (p+b) * c p * (p : ℝ)^b / (b.factorial : ℝ) * (A 1*c 1)^b ≤
      ‖∑ i ∈ s, (term i).weight A c‖ := by
  obtain ⟨he, hb⟩ := sum_phase_and_star s term A c p b hv hd hA hc istar hs hstar
  have hw : 0 ≤ ∑ i ∈ s, (term i).magnitude A c :=
    Finset.sum_nonneg (fun i _ => magnitude_nonneg A c hA hc (term i))
  rw [he]
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_I,
    one_mul, Complex.norm_of_nonneg hw] using hb

end Packet

/-- Every low input lies at +1 or -1. The maximal possible momentum is the
length, and equality forces every input to take the positive sign. -/
theorem low_sign_rigidity (ks : List ℤ)
    (h : ∀ k ∈ ks, k = 1 ∨ k = -1) :
    ks.sum ≤ (ks.length : ℤ) ∧
      (ks.sum = (ks.length : ℤ) → ∀ k ∈ ks, k = 1) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht : ∀ v ∈ ks, v = 1 ∨ v = -1 := by
      intro v hv
      exact h v (by simp [hv])
    obtain ⟨hb, he⟩ := ih ht
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    constructor
    · rcases hk with hk | hk <;> omega
    · intro eq v hm
      have kpos : k = 1 := by rcases hk with hk | hk <;> omega
      have eqt : ks.sum = (ks.length : ℤ) := by omega
      rcases List.mem_cons.mp hm with rfl | hv
      · exact kpos
      · exact he eqt v hv

/-- For a signed high carrier and b signed low waves, attaining the row
p+b forces the high carrier and every low mode to be positive. -/
theorem target_forces_positive (p k : ℤ) (ks : List ℤ) (hp : 0 < p)
    (hk : k = p ∨ k = -p) (hks : ∀ j ∈ ks, j = 1 ∨ j = -1)
    (ht : k + ks.sum = p + (ks.length : ℤ)) :
    k = p ∧ ∀ j ∈ ks, j = 1 := by
  obtain ⟨hb, he⟩ := low_sign_rigidity ks hks
  have hkp : k = p := by rcases hk with hk | hk <;> omega
  exact ⟨hkp, he (by omega)⟩

end KAM.I.Coeff
