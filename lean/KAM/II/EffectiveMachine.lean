import KAM.II.EffectiveCount

/-! Straight-line arithmetic with finite tables. A scalar register is complex,
represented by two reals. A charged operation below costs at most 32 elementary
real operations. Division tests the denominator and returns zero at zero.
A conditional zeroes its first operand when the second has negative real part.
The finite table rule keeps the old store and makes every entry available for
the continuation. All data-dependent values are functions of the same input,
so program choices cannot depend on an uncharged test of the input. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
open scoped ComplexConjugate

structure Data where
  ω : ℝ
  t : ℝ
  R : ℝ

abbrev Signal := Data → ℂ
abbrev Store := Set Signal

def initial (equality : Prop) : Store :=
  {(fun p : Data => (p.t : ℂ)), (fun p : Data => wave 1 p.ω)} ∪
    {x | equality ∧ x = (fun p : Data => (p.R : ℂ))}

inductive Binary : (ℂ → ℂ → ℂ) → Prop
  | add : Binary (· + ·)
  | sub : Binary (· - ·)
  | mul : Binary (· * ·)
  | div : Binary (· / ·)
  | conjLeft : Binary (fun x _ => conj x)
  | norm : Binary (fun x _ => (‖x‖ : ℂ))
  | gate : Binary (fun x y => if 0 ≤ y.re then x else 0)
  | greater : Binary (fun x y => (max x.re y.re : ℝ))

/-- A derivation with a budget of n charged operations, the fixed exponents
in A and store M. Integer literals can be made by repeated increments.
The reductions use at most one addition/comparison per entry. -/
inductive Cost (A : Set ℝ) : Store → ℕ → Signal → Prop
  | read {M x} : x ∈ M → Cost A M 0 x
  | zero {M} : Cost A M 0 (fun _ => 0)
  | one {M} : Cost A M 0 (fun _ => 1)
  | pi {M} : Cost A M 0 (fun _ => Real.pi)
  | imag {M} : Cost A M 0 (fun _ => Complex.I)
  | integer {M} (k : ℤ) : Cost A M (k.natAbs+1) (fun _ => (k:ℂ))
  | fixed {M} (n : ℕ) {a : ℝ} : 0 < n → a ∈ A →
      Cost A M (n+1) (fun _ => ((n:ℝ)^a : ℝ))
  | binary {M n m x y f} : Binary f → Cost A M n x → Cost A M m y →
      Cost A M (n+m+1) (fun p => f (x p) (y p))
  | power {M n x} (k : ℕ) : Cost A M n x → Cost A M (n+k) (fun p => x p ^ k)
  | factorial {M} (k : ℕ) : Cost A M (2*k) (fun _ => (k.factorial : ℂ))
  | sum {ι : Type} {M n} (s : Finset ι) (x : ι → Signal) :
      (∀ i ∈ s, Cost A M n (x i)) →
      Cost A M (s.card * (n+1)) (fun p => ∑ i ∈ s, x i p)
  | maximum {ι : Type} {M n} (s : Finset ι) (hs : s.Nonempty) (x : ι → Data → ℝ) :
      (∀ i ∈ s, Cost A M n (fun p => (x i p : ℂ))) →
      Cost A M (s.card * (n+1)) (fun p => (s.sup' hs (fun i => x i p) : ℝ))
  | table {M n m y} (s : Finset ℤ) (x : ℤ → Signal) :
      (∀ i ∈ s, Cost A M n (x i)) →
      Cost A (M ∪ x '' (s : Set ℤ)) m y →
      Cost A M (s.card*n + m) y
  | relax {M M' n n' x} : M ⊆ M' → n ≤ n' → Cost A M n x → Cost A M' n' x

def Fast (W : ℕ) (A : Set ℝ) (M : Store) (d : ℕ) (x : Signal) := Cost A M (W^d) x

variable {W d e b : ℕ} {A : Set ℝ} {M M' : Store} {x y : Signal}

theorem combine (hw : 2 ≤ W) (d e : ℕ) : W^d + W^e ≤ W^(max d e + 1) := by
  rw [pow_succ]
  have h : W^d ≤ W^(max d e) := Nat.pow_le_pow_right (by omega) (le_max_left d e)
  have h' : W^e ≤ W^(max d e) := Nat.pow_le_pow_right (by omega) (le_max_right d e)
  have := Nat.mul_le_mul_left (W^(max d e)) hw
  omega

theorem Fast.raise (h : Fast W A M d x) (hw : 2 ≤ W) (he : d ≤ e) : Fast W A M e x :=
  Cost.relax (Set.Subset.rfl) (Nat.pow_le_pow_right (by omega) he) h

theorem Fast.lift (h : Fast W A M d x) (hM : M ⊆ M') : Fast W A M' d x :=
  Cost.relax hM le_rfl h

theorem cheap (W d : ℕ) {x : Signal} (h : Cost A M 0 x) :
    Fast W A M d x := Cost.relax Set.Subset.rfl (Nat.zero_le _) h

theorem Fast.op {f : ℂ → ℂ → ℂ} (h : Fast W A M d x) (k : Fast W A M e y)
    (hw : 2 ≤ W) (hf : Binary f) :
    Fast W A M (max d e + 2) (fun p => f (x p) (y p)) := by
  have h₁ := combine hw d e
  have h₂ := combine hw (max d e + 1) 0
  simp only [max_eq_left (Nat.zero_le _),pow_zero] at h₂
  exact Cost.relax Set.Subset.rfl ((Nat.add_le_add h₁ (le_refl 1)).trans h₂) (Cost.binary hf h k)

theorem Fast.sum {ι : Type} {s : Finset ι} {f : ι → Signal} (hw : 2 ≤ W)
    (hs : s.card ≤ W^b) (hf : ∀ i ∈ s, Fast W A M d (f i)) :
    Fast W A M (b+(d+1)) (fun p => ∑ i ∈ s, f i p) := by
  unfold Fast
  rw [pow_add]
  have h₁ := combine hw d 0
  simp only [max_eq_left (Nat.zero_le _),pow_zero] at h₁
  exact Cost.relax Set.Subset.rfl (Nat.mul_le_mul hs h₁) (Cost.sum s f hf)

theorem Fast.maximum {ι : Type} {s : Finset ι} {f : ι → Data → ℝ} (hw : 2 ≤ W)
    (hs : s.card ≤ W^b) (hn : s.Nonempty)
    (hf : ∀ i ∈ s, Fast W A M d (fun p => (f i p:ℂ))) :
    Fast W A M (b+(d+1)) (fun p => (s.sup' hn (fun i => f i p) : ℝ)) := by
  unfold Fast
  rw [pow_add]
  have h₁ := combine hw d 0
  simp only [max_eq_left (Nat.zero_le _),pow_zero] at h₁
  exact Cost.relax Set.Subset.rfl (Nat.mul_le_mul hs h₁) (Cost.maximum s hn f hf)

end KAM.II.Effective.Arithmetic
