import KAM.III.RationalCutoffGrid

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set MeasureTheory intervalIntegral

theorem rational_cutoff_uniform_ibp {χ χ' φ : ℝ → ℝ} {A A' : ℝ → ℂ}
    {η Λ M K C₅ a b F : ℝ} (hη : 0 < η) (hΛ : 0 < Λ) (hF : 0 < F) (hab : a ≤ b)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C₅)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (D : ℕ → ℝ → ℝ) (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D 0 x) x)
    (hD : ∀ k ≤ 4, ∀ x, HasDerivAt (D k) (D (k+1) x) x)
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hC₅ : ∀ x ∈ Icc a b, |D 5 x| ≤ C₅)
    (hwidth : C₅/(F^5) ≤ η) :
    ‖∫ x in a..b, ((1-χ (D 0 x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (((b-a)*F+1)*rationalIBPCost M K+2*(∫ x in a..b, ‖A' x‖))/(η*(‖mode 1‖*Λ)) := by
  let n := ⌊(b-a)*F⌋₊+1
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN₀ : (b-a)*F ≤ (n:ℝ) := by
    have H := Nat.lt_floor_add_one ((b-a)*F)
    simpa only [n,Nat.cast_add,Nat.cast_one] using H.le
  have hN₁ : (n:ℝ) ≤ (b-a)*F+1 := by
    dsimp [n]
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hF.le)) le_rfl
  let G := fun k : ℕ => a+(k:ℝ)*((b-a)/n)
  have hg : Monotone G := fun i j hij => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg (sub_nonneg.mpr hab) hN.le))
  have hg₀ : G 0=a := by simp [G]
  have hgₙ : G n=b := by
    dsimp [G]
    field_simp [hN.ne']
    ring
  have hB' : ∀ x ∈ Icc (G 0) (G n), ‖A x‖ ≤ M := by simpa only [hg₀,hgₙ] using hB
  have hC₅' : ∀ x ∈ Icc (G 0) (G n), |D 5 x| ≤ C₅ := by simpa only [hg₀,hgₙ] using hC₅
  have hG (k : ℕ) : G (k+1)-G k=(b-a)/n := by simp only [G,Nat.cast_add,Nat.cast_one]; ring
  have hLength : (b-a)/(n:ℝ) ≤ 1/F := by
    exact (div_le_div_iff₀ hN hF).2 (by simpa only [one_mul] using hN₀)
  have hG' (k : ℕ) : C₅*(G (k+1)-G k)^5 ≤ η := by
    rw [hG]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLength 5) hC).trans ?_
    rw [div_pow,one_pow,mul_one_div]
    exact hwidth
  have H := rational_cutoff_grid_ibp hη hΛ hM hK hC hχ hχc hχB hχD hOne hZero
    D hA hAc hφ hD G hg n hB' hC₅' (fun k _ => hG' k)
  dsimp only at H
  rw [hg₀,hgₙ] at H
  refine H.trans ?_
  have hI : 0 ≤ rationalIBPCost M K := by unfold rationalIBPCost; positivity
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hN₁ hI) le_rfl) (by positivity)

end KAM.III
