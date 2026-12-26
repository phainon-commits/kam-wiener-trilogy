import KAM.II.PacketDecay
import Mathlib.Algebra.Order.Round

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory

def packetConst : ℝ := 8 * (1+localConst/(2*Real.pi)^2)

theorem packetConst_pos : 0 < packetConst := by
  unfold packetConst
  have := localConst_pos
  positivity

theorem local_weight_bound (l : ℝ) (hl : 0 < l) (M : ℕ) (n : ℤ) (p d dd : ℝ → ℝ)
    (hp : ∀ y, HasDerivAt p (d y) y) (hd : ∀ y, HasDerivAt d (dd y) y)
    (hdd : Continuous dd) (h₁ : ∀ y, |y| ≤ l → |d y| ≤ 2/l)
    (h₂ : ∀ y, |y| ≤ l → |dd y| ≤ 1/l^2) :
    ‖localIntegral l p ((M:ℤ)*n)‖ ≤ packetConst * l * weight ((M:ℝ)*l) n := by
  let a : ℝ := (M:ℝ)*l*|(n:ℝ)|
  let A : ℝ := ‖localIntegral l p ((M:ℤ)*n)‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hA : 0 ≤ A := norm_nonneg _
  have hB : A ≤ 2*l := local_length_bound l hl _ p
  have hC := local_second_bound l hl ((M:ℤ)*n) p d dd hp hd hdd h₁ h₂
  have hm : ((M:ℤ):ℝ) = (M:ℝ) := Int.cast_natCast _
  rw [Int.cast_mul, hm, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)] at hC
  change ((M:ℝ)*|(n:ℝ)|)^2*A ≤ _ at hC
  have hC' : a^2*A ≤ 2*localConst/(2*Real.pi)^2*l := by
    calc
      _ = l^2*(((M:ℝ)*|(n:ℝ)|)^2*A) := by unfold a; ring
      _ ≤ l^2*(2*localConst/(l*(2*Real.pi)^2)) :=
        mul_le_mul_of_nonneg_left hC (sq_nonneg _)
      _ = _ := by field_simp [hl.ne', Real.pi_ne_zero]
  change A ≤ packetConst*l*(1/(1+a)^2)
  rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (1+a)^2)]
  have hpos : 0 ≤ localConst/(2*Real.pi)^2 := by
    have := localConst_pos
    positivity
  by_cases h : a ≤ 1
  · calc
      _ ≤ A*4 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]) hA
      _ ≤ 2*l*4 := by gcongr
      _ ≤ _ := by unfold packetConst; nlinarith
  · have h' : 1 ≤ a := (lt_of_not_ge h).le
    calc
      _ ≤ A*(2*a)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-1)]) hA
      _ = 4*(a^2*A) := by ring
      _ ≤ 4*(2*localConst/(2*Real.pi)^2*l) := by gcongr
      _ ≤ _ := by
        unfold packetConst
        rw [show 4*(2*localConst/(2*Real.pi)^2*l) = 8*(localConst/(2*Real.pi)^2)*l by ring]
        nlinarith

def nearest (M : ℕ) (b : ℤ) (d : ℝ) : ℤ := round ((d-b)/M)

theorem nearest_err (M : ℕ) (hM : 0 < M) (b : ℤ) (d : ℝ) :
    |d - ((b+(M:ℤ)*nearest M b d : ℤ) : ℝ)| ≤ (M:ℝ)/2 := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h₀ : d - ((b+(M:ℤ)*nearest M b d : ℤ) : ℝ) =
      (M:ℝ) * (((d-b)/M) - (nearest M b d : ℝ)) := by
    push_cast
    field_simp [hM'.ne']
    ring
  rw [h₀, abs_mul, abs_of_pos hM', show (M:ℝ)/2 = (M:ℝ)*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left (abs_sub_round _) hM'.le

theorem derivative_variation (d dd : ℝ → ℝ) (hd : ∀ x, HasDerivAt d (dd x) x)
    (K : ℝ) (hK : ∀ x, |dd x| ≤ K) (x y : ℝ) :
    |d (x+y)-d x| ≤ K*|y| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by simpa [Real.norm_eq_abs] using hK x)
    (Set.mem_univ x) (Set.mem_univ (x+y))
  simpa [Real.norm_eq_abs] using h

theorem waveR_cast_mul (j : ℤ) (y : ℝ) : waveR ((j:ℝ)*y) = wave j y := by
  unfold waveR wave mode
  congr 1
  push_cast
  ring

theorem waveR_add (y z : ℝ) : waveR (y+z) = waveR y * waveR z := by
  simpa only [waveR, Complex.ofReal_add] using wave_translate 1 (y:ℂ) (z:ℂ)

def centeredRow (l : ℝ) (ψ : ℝ → ℝ) (x : ℝ) (j : ℤ) : ℂ :=
  ∫ y in -l..l, (window l y : ℂ) * (waveR (ψ (x+y)) * wave (-j) (x+y : ℝ))

theorem centered_modulate (l : ℝ) (ψ : ℝ → ℝ) (x : ℝ) (j₀ k : ℤ) :
    centeredRow l ψ x (j₀+k) = wave (-k) x *
      localIntegral l (fun y => ψ (x+y) - (j₀:ℝ)*(x+y)) k := by
  unfold centeredRow localIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext y
  rw [neg_add, wave_add, Complex.ofReal_add, wave_translate, localWave, sub_eq_add_neg,
    waveR_add, ← neg_mul, ← Int.cast_neg, waveR_cast_mul, Complex.ofReal_add]
  simp only [wave_translate]
  ring

end KAM.II.Packet


