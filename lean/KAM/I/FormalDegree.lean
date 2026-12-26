import KAM.I.FormalMaskZero

namespace KAM.I.Coeff.Mask

def none : (n : ℕ) → Mask n
  | 0 => .empty
  | n+1 => .snoc (none n) false

def all : (n : ℕ) → Mask n
  | 0 => .empty
  | n+1 => .snoc (all n) true
theorem weight_le {n : ℕ} (S : Mask n) : S.weight ≤ n := by
  induction S with
  | empty => rfl
  | snoc S b ih => cases b <;> simp [weight] <;> omega

theorem weight_none (n : ℕ) : (none n).weight=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [none, weight, ih]

theorem weight_eq_zero {n : ℕ} (S : Mask n) (h : S.weight=0) : S=none n := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b with
    | false =>
      simp only [weight, Bool.false_eq_true, if_false, add_zero] at h
      rw [ih h]
      rfl
    | true =>
      simp [weight] at h

theorem coefficient_none {R : Type*} (n : ℕ) (x : Jet R n) :
    (none n).coefficient x=constantPart n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ih (TrivSqZeroExt.fst x)

/-- No monomials below the stated total degree. -/
def Vanishing {R : Type*} [Zero R] (j : ℕ) (x : Jet R n) : Prop :=
  ∀ S : Mask n, S.weight < j → S.coefficient x=0

theorem vanishing_one_of_constant_zero {R : Type*} [CommRing R]
    (x : Jet R n) (h : constantPart n x=0) : Vanishing 1 x := by
  intro S hS
  have he : S=none n := weight_eq_zero S (by omega)
  rw [he, coefficient_none, h]

theorem Vanishing.mul {R : Type*} [CommRing R] {p q : ℕ} {a b : Jet R n}
    (ha : Vanishing p a) (hb : Vanishing q b) : Vanishing (p+q) (a*b) := by
  intro S hS
  rw [coefficient_mul]
  apply splitProduct_zero
  intro T V h
  have hW := S.weight_split h
  by_cases hT : T.weight < p
  · rw [ha T hT, zero_mul]
  · have hV : V.weight < q := by omega
    rw [hb V hV, mul_zero]

theorem Vanishing.pow {R : Type*} [CommRing R] {a : Jet R n}
    (ha : Vanishing 1 a) (N : ℕ) : Vanishing N (a^N) := by
  induction N with
  | zero => intro S hS; omega
  | succ N ih =>
    rw [pow_succ]
    exact ih.mul ha

end KAM.I.Coeff.Mask

