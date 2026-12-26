import KAM.III.PositiveBessel

/-! Sampling with a nearest integer chosen independently at each center. -/
noncomputable section
namespace KAM.III.Positive
open KAM.II.Packet MeasureTheory Set

def offset (β : ℝ) : ℤ ≃ ℤ := Equiv.addRight (-(round β))

theorem offset_le (β : ℝ) (j : ℤ) :
    |(offset β j : ℝ)| ≤ |(j:ℝ)-β|+1/2 := by
  have h : ((offset β j : ℤ):ℝ) = ((j:ℝ)-β)+(β-(round β:ℝ)) := by
    change ((j + -(round β) : ℤ):ℝ) = _
    push_cast
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_sub_round β))

theorem distance_le_freq (β : ℝ) (j : ℤ) {T : ℝ} (hT : 1 ≤ T) :
    |(j:ℝ)-β| ≤ |freq T β j| := by
  rw [freq,abs_mul,abs_of_nonneg (zero_le_one.trans hT)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (abs_nonneg ((j:ℝ)-β))

theorem offset_tail_le (β : ℝ) {j : ℤ} (hj : j ≠ round β) :
    1+|(offset β j:ℝ)| ≤ 4*|(j:ℝ)-β| := by
  have h₁ : 1 ≤ |(offset β j:ℝ)| := by
    have hne : offset β j ≠ 0 := by
      change j + -(round β) ≠ 0
      omega
    have hpos : (0:ℤ) < |offset β j| := abs_pos.mpr hne
    exact_mod_cast (show (1:ℤ) ≤ |offset β j| by omega)
  linarith [offset_le β j]

theorem sum_offset_weight (β : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, weight 1 (offset β j) ≤ 3 := by
  obtain ⟨h₀,h₁⟩ := weight_summable 1 zero_lt_one le_rfl
  have h₂ := h₀.sum_le_tsum (S.image (offset β)) (fun j _ => weight_nonneg 1 j)
  rw [Finset.sum_image (fun i _ j _ h => (offset β).injective h)] at h₂
  exact h₂.trans (by simpa using h₁)

theorem bump_sample_sum {T : ℝ} (hT : 1 ≤ T) (β : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖sample bumpC (freq T β j)‖ ≤ 1 + 1536*T⁻¹^2 := by
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hfar (j : ℤ) (hj : j ≠ round β) :
      ‖sample bumpC (freq T β j)‖ ≤ (512*T⁻¹^2)*weight 1 (offset β j) := by
    have hξ := offset_tail_le β hj
    let u := 1 + |(offset β j:ℝ)|
    have hu : 0 < u := by dsimp [u]; positivity
    have hd : T*u ≤ 4*|freq T β j| := by
      rw [freq,abs_mul,abs_of_pos hT']
      calc
        _ ≤ T*(4*|(j:ℝ)-β|) := mul_le_mul_of_nonneg_left hξ hT'.le
        _ = _ := by ring
    have hle := pow_le_pow_left₀ (mul_nonneg hT'.le hu.le) hd 2
    have hb := bump_sample_decay (freq T β j)
    have h := mul_le_mul_of_nonneg_right hle (norm_nonneg (sample bumpC (freq T β j)))
    rw [mul_pow,mul_pow,show (4:ℝ)^2=16 by norm_num] at h
    have hbound : (T^2*u^2)*‖sample bumpC (freq T β j)‖ ≤ 512 := by
      nlinarith only [h,hb]
    calc
      _ ≤ 512/(T^2*u^2) := (le_div_iff₀ (by positivity)).2 (by linarith)
      _ = _ := by
        simp only [weight,one_mul]
        change _ = 512*T⁻¹^2*(1/u^2)
        field_simp [hT'.ne',hu.ne']
  have hmain : (if round β ∈ S then ‖sample bumpC (freq T β (round β))‖ else 0) ≤ 1 := by
    split
    · exact bump_sample_one _
    · norm_num
  have hsum := Finset.sum_erase_add (s:=S) (a:=round β) (f:=fun j => ‖sample bumpC (freq T β j)‖)
  have hsplit : (∑ j ∈ S, ‖sample bumpC (freq T β j)‖) =
      (∑ j ∈ S.erase (round β), ‖sample bumpC (freq T β j)‖) +
      (if round β ∈ S then ‖sample bumpC (freq T β (round β))‖ else 0) := by
    by_cases h : round β ∈ S
    · rw [if_pos h]
      exact (hsum h).symm
    · rw [Finset.erase_eq_of_notMem h,if_neg h,add_zero]
  rw [hsplit]
  calc
    _ ≤ (∑ j ∈ S.erase (round β), (512*T⁻¹^2)*weight 1 (offset β j)) + 1 :=
      add_le_add (Finset.sum_le_sum fun j hj => hfar j (Finset.mem_erase.mp hj).1) hmain
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (sum_offset_weight β (S.erase (round β)))
        (show 0 ≤ 512*T⁻¹^2 by positivity)
      linarith

theorem sample_sum {f df : ℝ → ℂ} (hf : ∀ z, HasDerivAt f (df z) z)
    (hd : Continuous df) (hf₁ : f (-1) = 0) (hf₂ : f 1 = 0)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h₀ : ∀ z, |z| ≤ 1 → ‖f z‖ ≤ M) (h₁ : ∀ z, |z| ≤ 1 → ‖df z‖ ≤ D)
    {T : ℝ} (hT : 1 ≤ T) (β : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖sample f (freq T β j)‖ ≤ 15*(M+D) := by
  let a := fun j => ‖sample f (freq T β j)‖
  let v := fun j => ‖sample df (freq T β j)‖
  have hparts (j : ℤ) : |freq T β j| * a j ≤ v j := by
    have h := congrArg norm (sample_parts (freq T β j) hf hd hf₁ hf₂)
    rw [norm_mul,norm_neg] at h
    exact (mul_le_mul_of_nonneg_right (sample_slope_le _) (norm_nonneg _)).trans h.le
  have hbound (j : ℤ) :
      (a j)^2 ≤ (4*weight 1 (offset β j))*(2*((a j)^2+(v j)^2)) := by
    let u := 1 + |(offset β j:ℝ)|
    have hu : 0 < u := by dsimp [u]; positivity
    have h := mul_le_mul_of_nonneg_right
      (show u ≤ 2*(1+|freq T β j|) by
        dsimp [u]
        linarith [offset_le β j,distance_le_freq β j hT,abs_nonneg (freq T β j)])
      (norm_nonneg (sample f (freq T β j)))
    have h' : u*a j ≤ 2*(a j+v j) := by
      change u*a j ≤ _ at h
      nlinarith only [h,hparts j]
    have h'' := pow_le_pow_left₀ (by dsimp [a]; positivity : 0 ≤ u*a j) h' 2
    simp only [weight,one_mul]
    change (a j)^2 ≤ (4*(1/u^2))*(2*((a j)^2+(v j)^2))
    rw [show (4*(1/u^2))*(2*((a j)^2+(v j)^2)) = 8*((a j)^2+(v j)^2)/u^2 by ring]
    refine (le_div_iff₀ (sq_pos_of_pos hu)).2 ?_
    nlinarith only [h'', sq_nonneg (a j-v j)]
  have hsc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun j _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (weight_nonneg 1 (offset β j)))
    (fun j _ => show 0 ≤ 2*((a j)^2+(v j)^2) by positivity) (fun j _ => hbound j)
  have he₀ := sample_energy (continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt))
    hM h₀ hT β S
  have he₁ := sample_energy hd hD h₁ hT β S
  have h₀' : ∑ j ∈ S, 4*weight 1 (offset β j) ≤ 12 := by
    rw [← Finset.mul_sum]
    linarith [sum_offset_weight β S]
  have h₁' : ∑ j ∈ S, 2*((a j)^2+(v j)^2) ≤ 18*(M^2+D^2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    change ∑ j ∈ S, (a j)^2 ≤ _ at he₀
    change ∑ j ∈ S, (v j)^2 ≤ _ at he₁
    linarith
  have hs : (∑ j ∈ S, a j)^2 ≤ (15*(M+D))^2 := by
    refine (hsc.trans (mul_le_mul h₀' h₁' (Finset.sum_nonneg fun _ _ => by positivity)
      (by norm_num))).trans ?_
    nlinarith only [mul_nonneg hM hD,sq_nonneg M,sq_nonneg D]
  exact le_of_sq_le_sq hs (by positivity)

end KAM.III.Positive
