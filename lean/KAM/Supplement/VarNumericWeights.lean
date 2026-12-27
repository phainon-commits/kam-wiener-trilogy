import KAM.III.ProfileCertificateTail

/-! Outward rational weight enclosures with the midpoint tail estimate.
The old quadratic certificate uses the same bound, but this proof only imports
its algebraic weight bounds and tail lemma. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile
open KAM.III.Profile.Certificate

def modeTally : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n+1, f => modeTally n f+f n

theorem modeTally_eq (n : ℕ) (f : ℕ → ℚ) :
    modeTally n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [modeTally]
  | succ n ih => rw [modeTally,Finset.sum_range_succ,ih]

namespace VarWeightCertificate

def positiveStart (N : ℕ) : ℚ := (N+1:ℕ)-tauUpper
def negativeStart (N : ℕ) : ℚ := (N+1:ℕ)+tauLower

def centralUpper (N k : ℕ) : ℚ :=
  modeTally (N+1) (fun j => (weightUpper j)^k)+
    modeTally N (fun j => (weightUpper (-((j:ℤ)+1)))^k)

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

theorem weight_central_upper (N k : ℕ) :
    (∑ j ∈ Finset.range (N+1), w j^k) +
      (∑ j ∈ Finset.range N, w (-((j:ℤ)+1))^k) ≤ (centralUpper N k:ℝ) := by
  unfold centralUpper
  simp_rw [modeTally_eq,Rat.cast_add,Rat.cast_sum,Rat.cast_pow]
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

theorem square_upper_sound {N : ℕ} (hN : 0 < N) : (∑' j : ℤ, (w j)^2) ≤ (squareUpperAt N:ℝ) := by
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
  unfold squareUpperAt
  push_cast
  linarith only [h,hC,P,M]

end VarWeightCertificate

theorem peak_interval : (6.8541:ℝ) < W ∧ W < 6.8542 := by
  have hl : (68541/10000:ℚ) < weightLower 1 := by decide +kernel
  have hu : weightUpper 1 < (34271/5000:ℚ) := by decide +kernel
  exact ⟨(show (6.8541:ℝ) < (weightLower 1:ℝ) by
    have hr : ((68541/10000:ℚ):ℝ) < (weightLower 1:ℝ) := Rat.cast_lt.mpr hl
    norm_num at hr ⊢
    exact hr).trans_le
    (weight_lower_sound 1), (weight_upper_sound 1).trans_lt
    (show (weightUpper 1:ℝ) < 6.8542 by
      have hr : (weightUpper 1:ℝ) < ((34271/5000:ℚ):ℝ) := Rat.cast_lt.mpr hu
      norm_num at hr ⊢
      exact hr)⟩

theorem weightSquare_summable : Summable (fun j : ℤ => (w j)^2) :=
  (weight_summable.mul_right W).of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (w_peak j) (weight_nonneg j))

theorem offPeakSquare_lt : (∑' j : ℤ, if j=1 then 0 else (w j)^2) < (2.75:ℝ)^2 := by
  have hf : (VarWeightCertificate.squareUpperAt 8:ℚ) - (weightLower 1)^2 < (11/4:ℚ)^2 := by decide +kernel
  have hc : (VarWeightCertificate.squareUpperAt 8:ℝ) - (weightLower 1:ℝ)^2 < (2.75:ℝ)^2 := by
    have hr : ((VarWeightCertificate.squareUpperAt 8 - (weightLower 1)^2:ℚ):ℝ) < (((11/4:ℚ)^2:ℚ):ℝ) := Rat.cast_lt.mpr hf
    push_cast at hr
    norm_num at hr ⊢
    exact hr
  have hw := pow_le_pow_left₀ (show 0 ≤ (weightLower 1:ℝ) by
    exact_mod_cast (show (0:ℚ) ≤ weightLower 1 by decide +kernel)) (weight_lower_sound 1) 2
  have hs := VarWeightCertificate.square_upper_sound (N:=8) (by decide)
  have he := weightSquare_summable.tsum_eq_add_tsum_ite (1:ℤ)
  change (∑' j : ℤ, (w j)^2) = W^2 + _ at he
  change (weightLower 1:ℝ)^2 ≤ W^2 at hw
  linarith only [hc,hw,hs,he]

theorem mass_lt_1137 : mass < (11.37:ℝ) := by
  have h : VarWeightCertificate.massUpperAt 8 < (1137/100:ℚ) := by decide +kernel
  exact (VarWeightCertificate.mass_upper_sound (N:=8) (by decide)).trans_lt (by
    have hr : (VarWeightCertificate.massUpperAt 8:ℝ) < ((1137/100:ℚ):ℝ) := Rat.cast_lt.mpr h
    norm_num at hr ⊢
    exact hr)

end KAM.Supplement
