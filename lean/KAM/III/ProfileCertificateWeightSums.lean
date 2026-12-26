import KAM.III.ProfileCertificateScalarU
import KAM.III.ProfileCertificateTail

/-! Outward enclosures for the positive Fourier weight sums. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def positiveStart (N : ℕ) : ℚ := (N+1:ℕ)-tauUpper
def negativeStart (N : ℕ) : ℚ := (N+1:ℕ)+tauLower

def centralUpper (N k : ℕ) : ℚ :=
  tally (N+1) (fun j => (weightUpper j)^k)+
    tally N (fun j => (weightUpper (-((j:ℤ)+1)))^k)

def massUpperAt (N : ℕ) : ℚ :=
  centralUpper N 1 + (positiveStart N-1/2)⁻¹+(negativeStart N-1/2)⁻¹

def squareUpperAt (N : ℕ) : ℚ :=
  centralUpper N 2 + (3*(positiveStart N-1/2)^3)⁻¹+
    (3*(negativeStart N-1/2)^3)⁻¹

theorem positive_distance (N : ℕ) (j : ℕ) :
    (positiveStart N:ℝ)+j ≤ |(((j+(N+1):ℕ):ℤ):ℝ)-golden| := by
  have h := golden_enclosed.2.le
  unfold positiveStart
  push_cast
  have he : 0 ≤ (j:ℝ)+((N:ℝ)+1)-golden := by linarith [golden_bounds.2,(show (0:ℝ) ≤ (j:ℝ) by positivity),(show (0:ℝ) ≤ (N:ℝ) by positivity)]
  rw [abs_of_nonneg he]
  linarith

theorem negative_distance (N : ℕ) (j : ℕ) :
    (negativeStart N:ℝ)+j ≤ |(((-((j+N:ℕ):ℤ)-1:ℤ):ℝ))-golden| := by
  have h := golden_enclosed.1
  unfold negativeStart
  push_cast
  have he : -(j:ℝ)-(N:ℝ)-1-golden ≤ 0 := by
    linarith [golden_bounds.1,(show (0:ℝ) ≤ (j:ℝ) by positivity),(show (0:ℝ) ≤ (N:ℝ) by positivity)]
  rw [show -((j:ℝ)+(N:ℝ))-1-golden = -(j:ℝ)-(N:ℝ)-1-golden by ring,abs_of_nonpos he]
  linarith

theorem enclose_tail {f : ℕ → ℝ} {x : ℝ} (hx : 1/2 < x)
    (hf₀ : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ ((x+(n:ℝ))^2)⁻¹) :
    (∑' n, f n) ≤ (x-1/2)⁻¹ := by
  let g : ℕ → ℝ := fun n => (x+(n:ℝ)-1/2)⁻¹
  have hN (n : ℕ) : 0 < x+(n:ℝ)-1/2 := by linarith [(show (0:ℝ) ≤ (n:ℝ) by positivity)]
  have hd (n : ℕ) : f n ≤ g n-g (n+1) := by
    refine (hf n).trans ?_
    have he := midpoint_rpow_two (show 1/2 < x+(n:ℝ) by linarith [hN n])
    simp only [g,Nat.cast_succ]
    rw [show x+((n:ℝ)+1)-1/2 = x+(n:ℝ)+1/2 by ring]
    exact he
  exact (tail_of_telescope f g hf₀ (fun n => inv_nonneg.mpr (hN n).le) hd).trans_eq
    (by simp [g])

theorem enclose_square_tail {f : ℕ → ℝ} {x : ℝ} (hx : 1/2 < x)
    (hf₀ : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ ((x+(n:ℝ))^4)⁻¹) :
    (∑' n, f n) ≤ (3*(x-1/2)^3)⁻¹ := by
  let g : ℕ → ℝ := fun n => (3*(x+(n:ℝ)-1/2)^3)⁻¹
  have hN (n : ℕ) : 0 < x+(n:ℝ)-1/2 := by linarith [(show (0:ℝ) ≤ (n:ℝ) by positivity)]
  have hd (n : ℕ) : f n ≤ g n-g (n+1) := by
    refine (hf n).trans ?_
    have he := midpoint_rpow_four (show 1/2 < x+(n:ℝ) by linarith [hN n])
    simp only [g,Nat.cast_succ]
    rw [show x+((n:ℝ)+1)-1/2 = x+(n:ℝ)+1/2 by ring]
    exact he
  exact (tail_of_telescope f g hf₀ (fun n => by have := hN n; unfold g; positivity) hd).trans_eq
    (by simp [g])

theorem weight_upper_sq (j : ℤ) : w j^2 ≤ (weightUpper j:ℝ)^2 :=
  pow_le_pow_left₀ (weight_nonneg _) (weight_upper_sound j) 2

theorem weight_pow_tail_le {j : ℤ} {x : ℝ} (hx : 0 < x) (h : x ≤ |(j:ℝ)-golden|) :
    w j^2 ≤ (x^4)⁻¹ := by
  calc
    _ ≤ ((x^2)⁻¹)^2 := pow_le_pow_left₀ (weight_nonneg _) (weight_interval_upper j hx h) 2
    _ = _ := by rw [← inv_pow,← pow_mul]; norm_num

def lowerCrossAt (d : ℕ) : ℚ := tally d (fun n =>
  weightLower ((1:ℤ)-d+n)*weightLower ((1:ℤ)+n))

theorem weight_central_upper (N k : ℕ) :
    (∑ j ∈ Finset.range (N+1), w j^k) +
      (∑ j ∈ Finset.range N, w (-((j:ℤ)+1))^k) ≤ (centralUpper N k:ℝ) := by
  unfold centralUpper
  simp_rw [tally_eq,Rat.cast_add,Rat.cast_sum,Rat.cast_pow]
  exact add_le_add (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (weight_nonneg _)
    (weight_upper_sound _) _)) (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (weight_nonneg _)
      (weight_upper_sound _) _))

set_option maxHeartbeats 800000 in
theorem weight_split (N k : ℕ) (hs : Summable (fun j : ℤ => w j^k)) :
    (∑' j : ℤ, w j^k) =
      ((∑ j ∈ Finset.range (N+1), w j^k) +
        (∑ j ∈ Finset.range N, w (-((j:ℤ)+1))^k))+
      (∑' j : ℕ, w ((j+(N+1):ℕ):ℤ)^k)+(∑' j : ℕ, w (-((j+N:ℕ):ℤ)-1)^k) := by
  let u := fun j : ℕ => w j^k
  let v := fun j : ℕ => w (-((j:ℤ)+1))^k
  have hu : Summable u := hs.comp_injective Nat.cast_injective
  have hv : Summable v := hs.comp_injective (fun _ _ h => by omega)
  rw [tsum_of_nat_of_neg_add_one (f:=fun j : ℤ => w j^k) hu hv]
  change (∑' j, u j)+(∑' j, v j) = _
  rw [← hu.sum_add_tsum_nat_add (N+1),← hv.sum_add_tsum_nat_add N]
  have he (j : ℕ) : v (j+N) = w (-((j+N:ℕ):ℤ)-1)^k := by
    unfold v
    rw [neg_add_rev,add_comm (-1:ℤ)]
    rfl
  simp_rw [he]
  unfold u v
  ring

theorem starts_positive {N : ℕ} (hN : 0 < N) :
    (1/2:ℝ) < (positiveStart N:ℝ) ∧ (1/2:ℝ) < (negativeStart N:ℝ) := by
  have ⟨hl,hu⟩ := grid_interval
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  unfold positiveStart negativeStart
  push_cast
  constructor <;> linarith

theorem mass_upper_sound {N : ℕ} (hN : 0 < N) : mass ≤ (massUpperAt N:ℝ) := by
  have ⟨hp,hn⟩ := starts_positive hN
  have P := enclose_tail (f:=fun j => w ((j+(N+1):ℕ):ℤ)) hp
    (fun _ => weight_nonneg _) (fun j => weight_interval_upper _ (by linarith [(show (0:ℝ) ≤ (j:ℝ) by positivity)])
      (positive_distance N j))
  have M := enclose_tail (f:=fun j => w (-((j+N:ℕ):ℤ)-1)) hn
    (fun _ => weight_nonneg _) (fun j => weight_interval_upper _ (by linarith [(show (0:ℝ) ≤ (j:ℝ) by positivity)])
      (negative_distance N j))
  have hC := weight_central_upper N 1
  have hs := weight_split N 1 (by simpa using weight_summable)
  unfold massUpperAt mass
  push_cast
  simp only [pow_one] at hs hC
  linarith only [hs,hC,P,M]

theorem square_upper_sound {N : ℕ} (hN : 0 < N) : weightSquares ≤ (squareUpperAt N:ℝ) := by
  have ⟨hp,hn⟩ := starts_positive hN
  have P := enclose_square_tail (f:=fun j => w ((j+(N+1):ℕ):ℤ)^2) hp
    (fun _ => sq_nonneg _) (fun j => weight_pow_tail_le (by linarith [(show (0:ℝ) ≤ (j:ℝ) by positivity)])
      (positive_distance N j))
  have M := enclose_square_tail (f:=fun j => w (-((j+N:ℕ):ℤ)-1)^2) hn
    (fun _ => sq_nonneg _) (fun j => weight_pow_tail_le (by linarith [(show (0:ℝ) ≤ (j:ℝ) by positivity)])
      (negative_distance N j))
  have hC := weight_central_upper N 2
  have hd (j : ℤ) : w j^2 ≤ w j*W := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (w_peak j) (weight_nonneg j)
  have hs : Summable (fun j => w j^2) :=
    (weight_summable.mul_right W).of_nonneg_of_le (fun j => sq_nonneg _) hd
  have h := weight_split N 2 hs
  unfold weightSquares squareUpperAt
  push_cast
  linarith only [h,hC,P,M]

theorem cross_lower_sound (d : ℕ) : (lowerCrossAt d:ℝ) ≤ crossProduct d := by
  unfold lowerCrossAt crossProduct
  rw [tally_eq]
  push_cast
  have he : (∑ j ∈ Finset.Icc (1-(d:ℤ)) 0, w j*w (j+d)) =
      ∑ n ∈ Finset.range d, w ((1:ℤ)-d+n)*w ((1:ℤ)+n) := by
    symm
    apply Finset.sum_bij (fun (n : ℕ) _ => (1:ℤ)-d+n)
    · intro n hn
      have hh := Finset.mem_range.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro n _ m _ he
      omega
    · intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      let n := (j-(1-(d:ℤ))).toNat
      have hcast : (n:ℤ) = j-(1-(d:ℤ)) := Int.toNat_of_nonneg (by omega)
      exact ⟨n,Finset.mem_range.mpr (by omega),by omega⟩
    · intro n _
      rw [show (1:ℤ)-d+n+d = (1:ℤ)+n by ring]
  rw [he]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul (weight_lower_sound _) (weight_lower_sound _)
    (by exact_mod_cast weightLower_nonneg _) (weight_nonneg _))

end KAM.III.Profile.Certificate


