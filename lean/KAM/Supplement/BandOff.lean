import KAM.Supplement.Defs
import KAM.III.LatticeOff

/-! Off-lattice divisors throughout the actual observed interval. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III Filter

theorem band_q_wide {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) :
    ∀ᶠ j in atTop, 8*sp.P j < sp.Q j ∧ 8*cut (sp.P j) < sp.Q j := by
  have hPow := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < (1.72:ℝ)-alpha)).comp
    (Flow.p_top sp)).eventually (eventually_ge_atTop (64:ℝ))
  filter_upwards [hPow,Profile.crossover_bracket sp] with j hj hK
  let P : ℝ := sp.P j
  have hP₁ : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hP := zero_lt_one.trans_le hP₁
  have hk₁ : 1 ≤ kStar P := Real.one_le_rpow hP₁ (by norm_num [alpha])
  have hk : 64*kStar P ≤ P^(1.72:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hj (kStar_pos hP).le
    change kStar P*64 ≤ kStar P*P^(1.72-alpha) at h
    unfold kStar at h ⊢
    rw [← Real.rpow_add hP,show alpha+(1.72-alpha)=(1.72:ℝ) by ring] at h
    simpa only [mul_comm (P^alpha) 64] using h
  have hQ : P^(1.72:ℝ)/2 ≤ sp.Q j := (sp.Q_bounds j).1
  have hK' := (abs_le.mp (Profile.crossover_nearest hP)).2
  have h₁ : (8:ℝ)*(Profile.crossoverK P:ℝ) < sp.Q j := by linarith only [hk₁,hk,hQ,hK']
  have h₂ : 8*(sp.P j:ℝ) ≤ 8*(Profile.crossoverK P:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK.1) (by norm_num)
  have h₃ : 8*(cut (sp.P j):ℝ) ≤ 8*(Profile.crossoverK P:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)
  exact ⟨by exact_mod_cast h₂.trans_lt h₁,by exact_mod_cast h₃.trans_lt h₁⟩

def bandWindow {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (j : ℕ)
    (hP : 8*sp.P j < sp.Q j) : Window ω (sp.P j-1) := by
  have hp : 0 < sp.P j := SparsePairs.den_pos hw _
  refine ⟨CF.pair hw (sp.index j+1),?_,?_,hw,sp.index j+1,rfl⟩
  · change sp.P j ≤ 8*(sp.P j-1+1)
    omega
  · change 8*(sp.P j-1+1) < sp.Q j
    rwa [Nat.sub_add_cancel hp]

theorem band_off_divisor {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (j : ℕ)
    (hPQ : 8*sp.P j < sp.Q j) {i : ℤ} (hi : 8*|(i:ℝ)| ≤ sp.Q j)
    (ho : ¬((sp.P j:ℤ) ∣ i)) :
    (chord ω i)⁻¹ ≤ sp.P j := by
  let w := bandWindow sp j hPQ
  have hp : w.P = sp.P j := rfl
  have hq : w.Q = sp.Q j := by rfl
  have hWide : 8*(w.P:ℝ) ≤ w.Q := by rw [hp,hq]; exact_mod_cast hPQ.le
  have hi' : 8*|(i:ℝ)| ≤ w.Q := hq.symm ▸ hi
  have ho' : i ∈ Lattice.off w.P := by rw [hp]; exact ho
  have b := Lattice.off_lower (w:=w) hWide hi' ho'
  rw [hp] at b
  exact (inv_le_iff_one_le_mul₀ (chord_pos hw (Lattice.off_ne ho'))).mpr b

end KAM.Supplement
