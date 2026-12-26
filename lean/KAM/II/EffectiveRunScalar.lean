import KAM.II.EffectiveSearch

/-! Scalar instructions and the prelude of the finite evaluation program.
A natural or integer register carries an exact integral real value. Its
inclusion in a real register requires no arithmetic. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic.Run

inductive Register : Type → Type
  | omega : Register ℝ
  | time : Register ℝ
  | x : Register ℝ
  | y : Register ℝ
  | digit : Register ℕ
  | q : Register ℕ
  | Q : Register ℕ
  | cutoff : Register ℕ

structure Bank where
  omega : ℝ := 0
  time : ℝ := 0
  x : ℝ := 0
  y : ℝ := 0
  digit : ℕ := 0
  q : ℕ := 0
  Q : ℕ := 0
  cutoff : ℕ := 0

def Bank.read (b : Bank) : {α : Type} → Register α → α
  | _, .omega => b.omega
  | _, .time => b.time
  | _, .x => b.x
  | _, .y => b.y
  | _, .digit => b.digit
  | _, .q => b.q
  | _, .Q => b.Q
  | _, .cutoff => b.cutoff

inductive Scalar : Type → Type 1
  | reg {α : Type} : Register α → Scalar α
  | one : Scalar ℝ
  | nat : ℕ → Scalar ℕ
  | natReal : Scalar ℕ → Scalar ℝ
  | intReal : Scalar ℤ → Scalar ℝ
  | floor : Scalar ℝ → Scalar ℤ
  | floorNat : Scalar ℝ → Scalar ℕ
  | ceilNat : Scalar ℝ → Scalar ℕ
  | addNat : Scalar ℕ → Scalar ℕ → Scalar ℕ
  | mulNat : Scalar ℕ → Scalar ℕ → Scalar ℕ
  | minNat : Scalar ℕ → Scalar ℕ → Scalar ℕ
  | sub : Scalar ℝ → Scalar ℝ → Scalar ℝ
  | mul : Scalar ℝ → Scalar ℝ → Scalar ℝ
  | div : Scalar ℝ → Scalar ℝ → Scalar ℝ
  | lt : Scalar ℕ → Scalar ℕ → Scalar Bool

def Scalar.eval (b : Bank) : {α : Type} → Scalar α → α
  | _, .reg r => b.read r
  | _, .one => 1
  | _, .nat k => k
  | _, .natReal x => (x.eval b : ℝ)
  | _, .intReal x => (x.eval b : ℝ)
  | _, .floor x => ⌊x.eval b⌋
  | _, .floorNat x => ⌊x.eval b⌋₊
  | _, .ceilNat x => ⌈x.eval b⌉₊
  | _, .addNat x y => x.eval b + y.eval b
  | _, .mulNat x y => x.eval b * y.eval b
  | _, .minNat x y => min (x.eval b) (y.eval b)
  | _, .sub x y => x.eval b - y.eval b
  | _, .mul x y => x.eval b * y.eval b
  | _, .div x y => x.eval b / y.eval b
  | _, .lt x y => decide (x.eval b < y.eval b)

/-- Natural floor costs a floor and truncation at zero. Natural ceiling
uses negation, floor, negation and truncation. A division can also test
for zero, matching the totalized division of the straight-line model.
The only natural literals used below are 1, 2 and 8. -/
def Scalar.spend : {α : Type} → Scalar α → ℕ
  | _, .reg _ => 0
  | _, .one => 0
  | _, .nat k => k + 1
  | _, .natReal x => x.spend
  | _, .intReal x => x.spend
  | _, .floor x => x.spend + 1
  | _, .floorNat x => x.spend + 2
  | _, .ceilNat x => x.spend + 4
  | _, .addNat x y => x.spend + y.spend + 1
  | _, .mulNat x y => x.spend + y.spend + 1
  | _, .minNat x y => x.spend + y.spend + 1
  | _, .sub x y => x.spend + y.spend + 1
  | _, .mul x y => x.spend + y.spend + 1
  | _, .div x y => x.spend + y.spend + 2
  | _, .lt x y => x.spend + y.spend + 1

def firstX : Scalar ℝ := .sub (.reg .omega) (.intReal (.floor (.reg .omega)))
def firstDigit : Scalar ℕ := .floorNat (.div .one (.reg .x))
def firstY : Scalar ℝ := .sub .one (.mul (.natReal (.reg .digit)) (.reg .x))

def firstProgram (ω : ℝ) : State :=
  let x := firstX.eval {omega := ω}
  let a := firstDigit.eval {x := x}
  ⟨(.nat 1 : Scalar ℕ).eval {}, a, x, firstY.eval {x := x, digit := a}⟩

def firstSpend := firstX.spend + firstDigit.spend + firstY.spend + (.nat 1 : Scalar ℕ).spend

theorem firstProgram_eq (ω : ℝ) : firstProgram ω = first ω := rfl

def nextDigit : Scalar ℕ := .floorNat (.div (.reg .x) (.reg .y))
def nextQ : Scalar ℕ := .addNat (.mulNat (.reg .digit) (.reg .Q)) (.reg .q)
def nextY : Scalar ℝ := .sub (.reg .x) (.mul (.natReal (.reg .digit)) (.reg .y))

def nextProgram (u : State) : State :=
  let a := nextDigit.eval {x := u.x, y := u.y}
  ⟨u.Q, nextQ.eval {q := u.q, Q := u.Q, digit := a}, u.y,
    nextY.eval {x := u.x, y := u.y, digit := a}⟩

def nextSpend := nextDigit.spend + nextQ.spend + nextY.spend

theorem nextProgram_eq (u : State) : nextProgram u = update u := rfl

def cutoffInst : Scalar ℕ := .mulNat (.nat 8) (.addNat (.reg .q) (.nat 1))
def cutoffProgram (N : ℕ) : ℕ := cutoffInst.eval {q := N}

theorem cutoffProgram_eq (N : ℕ) : cutoffProgram N = 8*(N+1) := rfl

def guardInst : Scalar Bool := .lt (.reg .cutoff) (.reg .Q)
def guard (cutoff : ℕ) (u : State) : Bool := guardInst.eval {cutoff := cutoff, Q := u.Q}

theorem guard_true {cutoff : ℕ} {u : State} : guard cutoff u = true ↔ cutoff < u.Q := by
  change decide (cutoff < u.Q) = true ↔ cutoff < u.Q
  exact decide_eq_true_iff


theorem guard_false {cutoff : ℕ} {u : State} : guard cutoff u = false ↔ u.Q ≤ cutoff := by
  change decide (cutoff < u.Q) = false ↔ u.Q ≤ cutoff
  rw [decide_eq_false_iff_not, not_lt]


def sizeInst : Scalar ℕ :=
  .addNat (.ceilNat (.div (.natReal (.reg .Q)) (.reg .time))) (.nat 2)

def sizeProgram (u : State) (t : ℝ) : ℕ := sizeInst.eval {Q := u.Q, time := t}

theorem sizeProgram_eq (u : State) (t : ℝ) :
    sizeProgram u t = ⌈(u.Q : ℝ)/t⌉₊ + 2 := rfl

def capInst : Scalar ℕ := .minNat (.reg .q) (.reg .cutoff)
def capProgram (N m : ℕ) : ℕ := capInst.eval {q := N, cutoff := m}

theorem capProgram_eq (N m : ℕ) : capProgram N m = min N m := rfl

end KAM.II.Effective.Arithmetic.Run
