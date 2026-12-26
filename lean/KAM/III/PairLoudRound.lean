import KAM.III.PairLoudTuning

noncomputable section
namespace KAM.III.History.LoudPhase

/-- Nearest nonnegative grid point, with tie broken upwards. -/
def nearestMultiple (m : ℕ) (x : ℝ) : ℕ := m * ⌊x/(m:ℝ)+1/2⌋₊

theorem nearestMultiple_dvd (m : ℕ) (x : ℝ) : m ∣ nearestMultiple m x :=
  dvd_mul_right _ _

theorem nearestMultiple_error {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    |(nearestMultiple m x:ℝ)-x| ≤ (m:ℝ)/2 := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let y := x/(m:ℝ)+1/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h₁ : (⌊y⌋₊:ℝ) ≤ x/(m:ℝ)+1/2 := Nat.floor_le hy
  have h₂ : x/(m:ℝ)+1/2 ≤ (⌊y⌋₊:ℝ)+1 := (Nat.lt_floor_add_one y).le
  have h₁' := mul_le_mul_of_nonneg_left h₁ hm'.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ hm'.le
  have hprod : (m:ℝ)*(x/(m:ℝ))=x := by field_simp
  rw [mul_add,hprod] at h₁' h₂'
  rw [nearestMultiple,Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith only [h₂'],by linarith only [h₁']⟩

/-- Round the square-root coefficient first and then the physical carrier.
The explicit separation assumptions are supplied by the powers of the block. -/
theorem round_carrier {m P : ℕ} {A k : ℝ}
    (hm : 0 < m) (hP : 0 < P) (hA : 0 < A) (hk : 0 < k)
    (hmA : (10:ℝ)*m ≤ Real.sqrt (2*k/A)) (hPk : (P:ℝ) ≤ k/10) :
    ∃ K₂ L : ℕ, m ∣ K₂ ∧ P ∣ L ∧ 0 < K₂ ∧
      k < (L:ℝ) ∧ (L:ℝ) < 3*k ∧ |A*(K₂:ℝ)^2-L| ≤ (P:ℝ)/2 := by
  let R := Real.sqrt (2*k/A)
  let K₂ := nearestMultiple m R
  let B := A*(K₂:ℝ)^2
  let L := nearestMultiple P B
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos (by positivity) hA)
  have hR₂ : A*R^2=2*k := by
    dsimp [R]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*k/A)]
    field_simp
  have hE := abs_le.mp (nearestMultiple_error hm hR.le)
  change -((m:ℝ)/2) ≤ (K₂:ℝ)-R ∧ (K₂:ℝ)-R ≤ (m:ℝ)/2 at hE
  have hlow : (19:ℝ)/20*R ≤ (K₂:ℝ) := by linarith only [hmA,hE.1]
  have hhigh : (K₂:ℝ) ≤ (21:ℝ)/20*R := by linarith only [hmA,hE.2]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 2) hA.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hhigh 2) hA.le
  have hB₁ : (361:ℝ)/200*k ≤ B := by
    change _ ≤ A*(K₂:ℝ)^2
    nlinarith only [h₁,hR₂]
  have hB₂ : B ≤ (441:ℝ)/200*k := by
    change A*(K₂:ℝ)^2 ≤ _
    nlinarith only [h₂,hR₂]
  have hE' := abs_le.mp (nearestMultiple_error hP (by positivity : 0 ≤ B))
  change -((P:ℝ)/2) ≤ (L:ℝ)-B ∧ (L:ℝ)-B ≤ (P:ℝ)/2 at hE'
  have hK : 0 < (K₂:ℝ) := lt_of_lt_of_le (by positivity) hlow
  refine ⟨K₂,L,nearestMultiple_dvd _ _,nearestMultiple_dvd _ _,Nat.cast_pos.mp hK,?_,?_,?_⟩
  · linarith only [hE'.1,hB₁,hPk,hk]
  · linarith only [hE'.2,hB₂,hPk,hk]
  · change |B-(L:ℝ)| ≤ _
    rw [abs_sub_comm]
    exact abs_le.mpr hE'

end KAM.III.History.LoudPhase
