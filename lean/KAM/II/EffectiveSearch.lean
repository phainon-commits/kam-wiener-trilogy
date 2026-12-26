import KAM.II.EffectiveBase

/-! A bounded integer-part search for the observation window. The numerator
and sign fields of a continued-fraction pair need never be retained. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I
variable {ω t : ℝ} {N : ℕ}

structure State where
  q : ℕ
  Q : ℕ
  x : ℝ
  y : ℝ

def state (u : CF.Pair ω) : State := ⟨u.q,u.Q,u.x,u.y⟩

def first (ω : ℝ) : State :=
  let x := ω - ⌊ω⌋
  let a := ⌊1/x⌋₊
  ⟨1,a,x,1-a*x⟩

def update (u : State) : State :=
  let a := ⌊u.x/u.y⌋₊
  ⟨u.Q,a*u.Q+u.q,u.y,u.x-a*u.y⟩

def walk (ω : ℝ) := Nat.rec (motive:=fun _ => State) (first ω) (fun _ u => update u)

theorem walk_eq (h : Irrational ω) (n : ℕ) : walk ω n = state (CF.pair h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change update (walk ω n) = _
    rw [ih]
    rfl

theorem hit (h : Irrational ω) (N : ℕ) : ∃ n, 8*(N+1) < CF.den h (n+1) :=
  ⟨8*(N+1),CF.den_gt _ _⟩

def index (h : Irrational ω) (N : ℕ) := Nat.find (hit h N)

theorem index_le (h : Irrational ω) (N : ℕ) : index h N ≤ 8*(N+1) :=
  Nat.find_min' (hit h N) (CF.den_gt _ _)

def chosen (h : Irrational ω) (N : ℕ) : Window ω N := by
  refine ⟨CF.pair h (index h N),?_,Nat.find_spec (hit h N),h,index h N,rfl⟩
  change CF.den h (index h N) ≤ 8*(N+1)
  rcases e : index h N with _|n
  · rw [CF.den_zero]
    omega
  · have h' : n < Nat.find (hit h N) := by change n < index h N;omega
    exact le_of_not_gt (Nat.find_min (hit h N) h')

theorem found (h : Irrational ω) (N : ℕ) :
    index h N ≤ 8*(N+1) ∧
    (∀ i < index h N, (walk ω i).Q ≤ 8*(N+1)) ∧
    8*(N+1) < (walk ω (index h N)).Q ∧
    (walk ω (index h N)).Q = (chosen h N).Q := by
  refine ⟨index_le h N,?_,?_,?_⟩
  · intro i hi
    rw [walk_eq h]
    exact le_of_not_gt (Nat.find_min (hit h N) hi)
  · rw [walk_eq h]
    exact Nat.find_spec (hit h N)
  · rw [walk_eq h]
    rfl

/-- One block covers initialization, one per test (including its update).
A last block covers the quotient, ceiling, sparse cap and endpoint test. -/
def searchCost (N : ℕ) := 32*(8*(N+1)+3)

theorem search_le {W : ℕ} (hw : 2 ≤ W) (hn : N+1 ≤ W) : searchCost N ≤ W^10 := by
  have hk : 2^9 ≤ W^9 := Nat.pow_le_pow_left hw _
  have hi := Nat.mul_le_mul_right W hk
  rw [show (10:ℕ) = 9+1 by decide,pow_succ]
  unfold searchCost
  omega

end KAM.II.Effective.Arithmetic
