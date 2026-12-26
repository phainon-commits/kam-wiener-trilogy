import KAM.III.ProfileCertificateListPolynomial

/-! Signed positional encoding of finite integer polynomials. -/
namespace KAM.III.Profile.Certificate

theorem pack_add (B : ℤ) (u v : List ℤ) :
    packInt B (polynomialAdd u v) = packInt B u+packInt B v := by
  induction u generalizing v with
  | nil => simp [polynomialAdd,packInt]
  | cons a u ih =>
    cases v with
    | nil => simp [polynomialAdd,packInt]
    | cons b v =>
      simp only [polynomialAdd,packInt,ih]
      ring

theorem pack_map_mul (B x : ℤ) (v : List ℤ) :
    packInt B (v.map (fun y => x*y)) = x*packInt B v := by
  induction v with
  | nil => simp [packInt]
  | cons a v ih => simp only [List.map_cons,packInt,ih]; ring

theorem pack_mul (B : ℤ) (u v : List ℤ) :
    packInt B (polynomialMul v u) = packInt B u*packInt B v := by
  induction u with
  | nil => simp [polynomialMul,packInt]
  | cons a u ih =>
    simp only [polynomialMul,pack_add,pack_map_mul,packInt,ih]
    ring

theorem pack_append (B : ℤ) (u v : List ℤ) :
    packInt B (u++v) = packInt B u+B^u.length*packInt B v := by
  induction u with
  | nil => simp [packInt]
  | cons a u ih =>
    simp only [List.cons_append,packInt,ih,List.length_cons,pow_succ]
    ring

theorem pack_flatten (B : ℤ) (xs : List (List ℤ)) :
    packInt B xs.flatten = packBlocks B xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatten_cons,pack_append,packBlocks,ih]

theorem packed_step_unique {B x y p q : ℤ} (hB : 0 < B)
    (hx : 2*|x| < B) (hy : 2*|y| < B) (h : x+B*p = y+B*q) : x = y ∧ p = q := by
  have he : x-y = B*(q-p) := by linear_combination h
  have hu : x-y < B := by linarith only [hx,hy,le_abs_self x,neg_le_abs y]
  have hl : -B < x-y := by linarith only [hx,hy,neg_le_abs x,le_abs_self y]
  have h' : q-p = 0 := by
    rcases lt_trichotomy (q-p) (0:ℤ) with hp|hp|hp
    · have hn : q-p ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hn hB.le
      exfalso
      linarith only [hh,hl,he]
    · exact hp
    · have hn : 1 ≤ q-p := by omega
      have hh := mul_le_mul_of_nonneg_left hn hB.le
      exfalso
      linarith only [hh,hu,he]
  rw [h',mul_zero] at he
  exact ⟨sub_eq_zero.mp he,(sub_eq_zero.mp h').symm⟩

theorem pack_cons_drop (B : ℤ) (u : List ℤ) :
    packInt B u = coefficient u 0+B*packInt B (u.drop 1) := by
  cases u <;> simp [packInt,coefficient_nil,coefficient_cons_zero]

theorem coefficient_drop_one (u : List ℤ) (n : ℕ) :
    coefficient (u.drop 1) n = coefficient u (n+1) := by
  cases u <;> simp [coefficient_cons_succ,coefficient_nil]

theorem packed_coefficients_equal {B : ℤ} (hB : 0 < B)
    {u v : List ℤ} (hu : ∀ n, 2*|coefficient u n| < B)
    (hv : ∀ n, 2*|coefficient v n| < B)
    (h : packInt B u = packInt B v) (n : ℕ) :
    coefficient u n = coefficient v n := by
  induction n generalizing u v with
  | zero =>
    rw [pack_cons_drop B u,pack_cons_drop B v] at h
    exact (packed_step_unique hB (hu 0) (hv 0) h).1
  | succ n ih =>
    rw [pack_cons_drop B u,pack_cons_drop B v] at h
    have hp := (packed_step_unique hB (hu 0) (hv 0) h).2
    have huu (k : ℕ) : 2*|coefficient (u.drop 1) k| < B := by rw [coefficient_drop_one]; exact hu _
    have hvv (k : ℕ) : 2*|coefficient (v.drop 1) k| < B := by rw [coefficient_drop_one]; exact hv _
    simpa only [coefficient_drop_one] using ih huu hvv hp

end KAM.III.Profile.Certificate


