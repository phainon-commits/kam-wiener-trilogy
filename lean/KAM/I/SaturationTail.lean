import KAM.I.ConvergentScale
import KAM.I.PartitionSmall

/-! Two-sided witnesses for the high-frequency supremum. The construction
is valid even when the supremum is infinite. -/
noncomputable section
namespace KAM.I.CF
open KAM.I.Strip

variable {ω A x : ℝ}

abbrev Index (hω : Irrational ω) := {n : ℕ // den hω n < den hω (n+1)}

def cell (hω : Irrational ω) (i : Index hω) := pair hω i.val

theorem valid (hω : Irrational ω) (i : Index hω) : (cell hω i).q < (cell hω i).Q :=
  i.property

def tailTerm (A x : ℝ) (u : Pair ω) : ℝ :=
  u.W A * (min 1 ((u.q:ℝ)/x))^(A+2)

theorem tailTerm_nonneg (A : ℝ) (hx : 0 < x) (u : Pair ω) : 0 ≤ tailTerm A x u :=
  mul_nonneg (u.W_pos _).le (Real.rpow_nonneg (le_min zero_le_one (div_pos u.qpos hx).le) _)

theorem tail_upper (hω : Irrational ω) (hA : 0 ≤ A)
    (hx : 0 < x) {k : ℕ} (hk : x ≤ k) :
    ∃ i : Index hω, K ω A k ≤ 2^A * tailTerm A x (cell hω i) := by
  have hk0 : 0 < (k:ℝ) := hx.trans_le hk
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hk0
  obtain ⟨n,hl,hr⟩ := bracket hω hk1
  let u := pair hω n
  have hp : u.q < u.Q := lt_of_le_of_lt hl hr
  have h₁ : u.q ≤ k := hl
  have h₂ : k < u.Q := hr
  rcases lt_or_ge (2*k) u.Q with h|h
  · refine ⟨⟨n,hp⟩,?_⟩
    change _ ≤ 2^A * tailTerm A x u
    apply le_trans _ (le_mul_of_one_le_left (tailTerm_nonneg A hx u)
      (Real.one_le_rpow (by norm_num) hA))
    apply (u.first_half hp h₁ h A).trans
    apply mul_le_mul_of_nonneg_left _ (u.W_pos A).le
    apply Real.rpow_le_rpow (div_pos u.qpos hk0).le _ (by positivity)
    exact le_min ((div_le_one hk0).mpr (Nat.cast_le.mpr h₁))
      (div_le_div_of_nonneg_left u.qpos.le hx hk)
  · refine ⟨⟨n+1,u.step_strict hω⟩,?_⟩
    change _ ≤ 2^A * tailTerm A x (u.step hω)
    have he : 1 ≤ ((u.step hω).q:ℝ)/x :=
      (one_le_div hx).mpr (hk.trans (Nat.cast_le.mpr h₂.le))
    rw [tailTerm,min_eq_left he,Real.one_rpow,mul_one]
    exact u.last_half hk1 h₂ h hA hω

theorem multiple_K (hω : Irrational ω) (A : ℝ) {l q : ℕ} (hl : 0 < l) (hq : 0 < q) :
    (l:ℝ)^(-(A+2)) * K ω A q ≤ K ω A (l*q) := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hc : 0 < Coeff.divisor (wave 1 ω) (l*q) := by
    rw [← chord_nat]
    exact chord_pos hω (by exact_mod_cast (Nat.mul_pos hl hq).ne')
  rw [K_kernel,show -(A+2) = -A-2 by ring, Real.rpow_sub hp,Real.rpow_two]
  exact Coeff.kernelWeight_multiple _ (wave_real ω 1) _ _ _ hl hc

theorem multiple_weight (hA : 0 ≤ A) (hx : 0 < x) {q : ℕ} (hq : 1 ≤ q) :
    ∃ l : ℕ, 0 < l ∧ x ≤ (↑(l*q):ℝ) ∧
      (min 1 ((q:ℝ)/x))^(A+2) ≤ 2^(A+2)*(l:ℝ)^(-(A+2)) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : 0 ≤ A+2 := by positivity
  rcases le_total x (q:ℝ) with h|h
  · refine ⟨1,one_pos,by simpa using h,?_⟩
    rw [min_eq_left ((one_le_div hx).mpr h), Nat.cast_one, Real.one_rpow, Real.one_rpow, mul_one]
    exact Real.one_le_rpow (by norm_num) he
  obtain ⟨l,hl,hx',hu⟩ := first_multiple hq0 h
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast hl
  refine ⟨l,hl,by rwa [Nat.cast_mul],?_⟩
  rw [Real.rpow_neg hl0.le,← div_eq_mul_inv,← Real.div_rpow (by norm_num) hl0.le]
  apply Real.rpow_le_rpow (by positivity) _ he
  apply (min_le_right _ _).trans
  rw [div_le_div_iff₀ hx hl0,mul_comm (q:ℝ)]
  exact hu

def tailCost (A : ℝ) : ℝ := (2*Real.pi)^2 * 2^(A+2)

theorem tailCost_pos (A : ℝ) : 0 < tailCost A := by unfold tailCost; positivity

theorem tail_lower (hω : Irrational ω) (hA : 0 ≤ A)
    (hx : 0 < x) (i : Index hω) :
    ∃ k : ℕ, x ≤ k ∧ tailTerm A x (cell hω i) ≤ tailCost A * K ω A k := by
  let u := cell hω i
  obtain ⟨l,hl,hx',hu⟩ := multiple_weight hA hx u.hq
  refine ⟨l*u.q,hx',?_⟩
  change u.W A * _ ≤ _
  apply (mul_le_mul (u.W_le_K (valid hω i) A) hu
    (Real.rpow_nonneg (by positivity) _) (mul_nonneg (sq_nonneg _) (K_nonneg _ _ _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (multiple_K hω A hl u.hq) (tailCost_pos A).le)
  exact le_of_eq (by unfold tailCost; ring)

end KAM.I.CF
