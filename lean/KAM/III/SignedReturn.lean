import KAM.III.SignedNearOrbit

/-! Centered winding labels on the actual rational grid. -/
noncomputable section
namespace KAM.III

def NearOrbit.gridLabel {ω S B : ℝ} {N : ℕ} (a : NearOrbit ω S B N)
    (U : ℕ) (pU : ℤ) (i : ℕ) : ℤ :=
  a.lag i*pU-a.winding i*U

theorem NearOrbit.gridLabel_real {ω S B : ℝ} {N : ℕ} (a : NearOrbit ω S B N)
    {U : ℕ} (hU : 0 < U) (pU : ℤ) (i : ℕ) :
    (a.gridLabel U pU i:ℝ)/U=(a.lag i:ℝ)*((pU:ℝ)/U)-a.winding i := by
  unfold gridLabel
  push_cast
  field_simp [show (U:ℝ) ≠ 0 by exact_mod_cast hU.ne']

theorem NearOrbit.gridLabel_mod {ω S B : ℝ} {N : ℕ} (a : NearOrbit ω S B N)
    (U : ℕ) (pU : ℤ) (i : ℕ) :
    a.lag i*pU-a.gridLabel U pU i=a.winding i*U := by
  unfold gridLabel
  ring

theorem NearOrbit.gridLabel_bounds {ω S B E : ℝ} {N U : ℕ}
    (a : NearOrbit ω S B N) (hU : 0 < U) (pU : ℤ) (hS : 0 < S)
    (hω : |(pU:ℝ)/U-ω| ≤ E) (hE : B*E ≤ 1/(8*S)) :
    let θ := fun i => (a.gridLabel U pU i:ℝ)/U
    (∀ i < N, |θ i| ≤ 6*(N:ℝ)/S) ∧
    (∀ i < N, ∀ j < N, i ≠ j →
      (cellDistance i j:ℝ)/(4*S) ≤ |θ i-θ j| ∧
      |θ i-θ j| ≤ 7*(cellDistance i j:ℝ)/S) := by
  let θ := fun i => (a.gridLabel U pU i:ℝ)/U
  let e := fun i => (a.lag i:ℝ)*ω-a.winding i
  have h (i : ℕ) (hi : i < N) : |θ i-e i| ≤ 1/(8*S) := by
    dsimp [θ, e]
    rw [a.gridLabel_real hU]
    rw [show (a.lag i:ℝ)*((pU:ℝ)/U)-a.winding i-
        ((a.lag i:ℝ)*ω-a.winding i)=(a.lag i:ℝ)*((pU:ℝ)/U-ω) by ring,abs_mul]
    exact (mul_le_mul (a.lag_bound i hi) hω (abs_nonneg _) ((abs_nonneg _).trans (a.lag_bound i hi))).trans hE
  have hNu (i : ℕ) (hi : i < N) : 1 ≤ (N:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le i |>.trans_lt hi)
  refine ⟨?_, ?_⟩
  · intro i hi
    have ht := abs_add_le (θ i-e i) (e i)
    rw [sub_add_cancel] at ht
    have hu := h i hi
    have hv := a.size_bound i hi
    apply (le_div_iff₀ hS).2
    rw [le_div_iff₀ (mul_pos (by norm_num) hS)] at hu
    rw [le_div_iff₀ hS] at hv
    nlinarith [mul_le_mul_of_nonneg_right ht hS.le, hNu i hi]
  · intro i hi j hj hij
    have he : |(θ i-θ j)-(e i-e j)| ≤ 1/(4*S) := by
      rw [show (θ i-θ j)-(e i-e j)=(θ i-e i)-(θ j-e j) by ring]
      have hd := abs_add_le (θ i-e i) (-(θ j-e j))
      rw [← sub_eq_add_neg, abs_neg] at hd
      refine hd.trans ((add_le_add (h i hi) (h j hj)).trans_eq ?_)
      ring
    have hl := abs_add_le ((e i-e j)-(θ i-θ j)) (θ i-θ j)
    rw [sub_add_cancel, abs_sub_comm (e i-e j)] at hl
    have hu := abs_add_le ((θ i-θ j)-(e i-e j)) (e i-e j)
    rw [sub_add_cancel] at hu
    have ha := a.separation_lo i hi j hj hij
    have hb := a.separation_hi i hi j hj
    have hd : 1 ≤ (cellDistance i j:ℝ) := by exact_mod_cast cellDistance_ge_one hij
    rw [le_div_iff₀ (mul_pos (by norm_num) hS)] at he
    rw [div_le_iff₀ (mul_pos (by norm_num) hS)] at ha
    rw [le_div_iff₀ hS] at hb
    constructor
    · apply (div_le_iff₀ (mul_pos (by norm_num) hS)).2
      nlinarith [mul_le_mul_of_nonneg_right hl hS.le]
    · apply (le_div_iff₀ hS).2
      nlinarith [mul_le_mul_of_nonneg_right hu hS.le]

end KAM.III
