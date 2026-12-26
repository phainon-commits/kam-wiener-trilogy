import KAM.II.JumpChain

noncomputable section
namespace KAM.II.Jump
open I

private theorem Chain.no_fraction {a : ℕ → ℕ} (X : Chain a) (q : ℕ) :
    ∀ n : ℕ, ∀ p : ℤ, 0 < q → X.x n ≠ (p:ℝ)/(q:ℝ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro n p hq hx
    have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
    have hp : 0 < (p:ℝ) := by
      have h := X.pos n
      rw [hx] at h
      simpa only [zero_mul] using (lt_div_iff₀ hq').1 h
    have hpq : (p:ℝ) < q := by
      have h := X.lt_one n
      rw [hx,div_lt_one₀ hq'] at h
      exact h
    have hP : (0:ℤ) < p := by exact_mod_cast hp
    have hP' : p < (q:ℤ) := by exact_mod_cast hpq
    have hpn : (p.toNat:ℤ) = p := Int.toNat_of_nonneg hP.le
    have hpq' : p.toNat < q := by omega
    have hpn' : 0 < p.toNat := by omega
    have hnext : X.x (n+1) = (((q:ℤ)-(a n:ℤ)*p:ℤ):ℝ)/(p.toNat:ℝ) := by
      have hpnR : (p.toNat:ℝ) = (p:ℝ) := by exact_mod_cast hpn
      rw [hpnR]
      push_cast
      apply (eq_div_iff hp.ne').2
      have he := X.eqn n
      rw [hx] at he
      field_simp [hq'.ne'] at he
      linarith
    exact ih p.toNat hpq' (n+1) ((q:ℤ)-(a n:ℤ)*p) hpn' hnext

theorem Chain.irrational {a : ℕ → ℕ} (X : Chain a) (n : ℕ) : Irrational (X.x n) := by
  rintro ⟨r,hr⟩
  apply X.no_fraction r.den n r.num (Rat.den_pos r)
  exact hr.symm.trans (Rat.cast_def r)

theorem Chain.floor_reciprocal {a : ℕ → ℕ} (X : Chain a) (n : ℕ) :
    ⌊1 / X.x n⌋₊ = a n := by
  rw [Nat.floor_eq_iff (one_div_pos.mpr (X.pos n)).le]
  rw [X.reciprocal]
  exact ⟨le_add_of_nonneg_right (X.pos (n+1)).le,add_lt_add_right (X.lt_one (n+1)) _⟩

theorem Chain.tail_eq {a : ℕ → ℕ} (X : Chain a) (n : ℕ) :
    (CF.pair (X.irrational 0) n).tail = 1/X.x (n+1) := by
  let ω := X.x 0
  let hw := X.irrational 0
  have hfloor : ⌊ω⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using (X.pos 0).le,by simpa using X.lt_one 0⟩
  have hFirst : CF.firstTail ω = 1/X.x 0 := by
    unfold CF.firstTail
    rw [hfloor,Int.cast_zero,sub_zero]
  induction n with
  | zero =>
    rw [CF.first_tail_step, hFirst, X.floor_reciprocal 0, X.reciprocal 0]
    congr 1
    ring
  | succ n ih =>
    rw [show (CF.pair hw (n+1)).tail = 1/((CF.pair hw n).tail-⌊(CF.pair hw n).tail⌋₊) from
      ((CF.regular_recurrence hw).2.2 n).1, ih, X.floor_reciprocal (n+1), X.reciprocal (n+1)]
    congr 1
    ring

/-- Realization of any stream of positive partial quotients by an
irrational rotation in the open unit interval, for the project’s CF API. -/
theorem realizes_digits (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) :
    ∃ ω : ℝ, ∃ hω : Irrational ω, 0 < ω ∧ ω < 1 ∧
      ⌊CF.firstTail ω⌋₊ = a 0 ∧
      (∀ n, ⌊(CF.pair hω n).tail⌋₊ = a (n+1)) ∧
      CF.den hω 1 = a 0 ∧
      (∀ n, CF.den hω (n+2) = a (n+1)*CF.den hω (n+1)+CF.den hω n) := by
  obtain ⟨X⟩ := chain_exists a ha
  let ω := X.x 0
  let hw := X.irrational 0
  have hfloor : ⌊ω⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using (X.pos 0).le,by simpa using X.lt_one 0⟩
  have h₀ : ⌊CF.firstTail ω⌋₊ = a 0 := by
    unfold CF.firstTail
    rw [hfloor,Int.cast_zero,sub_zero,X.floor_reciprocal]
  have h₁ (n : ℕ) : ⌊(CF.pair hw n).tail⌋₊ = a (n+1) := by
    rw [X.tail_eq n, X.floor_reciprocal]
  have hR := CF.regular_recurrence hw
  refine ⟨ω,hw,X.pos 0,X.lt_one 0,h₀,h₁,hR.1.trans h₀,?_⟩
  intro n
  rw [← h₁ n]
  exact (hR.2.2 n).2.1

end KAM.II.Jump


