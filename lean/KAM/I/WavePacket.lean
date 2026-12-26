import KAM.I.WaveResponse

/-! Packet estimates on the original strip. For the Wiener norm the
linear loss L/ν already suffices because the arithmetic exponent is at
least two. The low-row estimate uses the full derivative gain. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ M N ν L : ℝ} {f g : Seq} {p i : ℤ}

theorem Energy.point (h : Energy ρ f M) (i : ℤ) : mass ρ f i ≤ 2*M := by
  have hx := h.2 {i}
  rw [Finset.sum_singleton] at hx
  nlinarith [h.1,sq_nonneg (mass ρ f i - 2*M)]

theorem integer_sep (hi : i ≠ p) : 1 ≤ |(i:ℝ)-(p:ℝ)| := by
  rw [← Int.cast_sub]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)

theorem Energy.packet (h : Energy ρ f M) (s : Finset ℤ) (hs : ∀ i ∈ s, i ≠ p) :
    ∑ i ∈ s, mass ρ f i / |(i:ℝ)-(p:ℝ)| ≤ 4*M := by
  have he := separated_full s (fun i : ℤ => (i:ℝ)-(p:ℝ))
    (fun i hi => integer_sep (hs i hi)) (fun i _ j _ hij => by
      rw [sub_sub_sub_cancel_right]
      exact integer_sep hij)
  simp_rw [div_eq_mul_inv]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (mass ρ f)
    (fun i => |(i:ℝ)-(p:ℝ)|⁻¹)).trans ?_
  have h₁ : Real.sqrt (∑ i ∈ s, mass ρ f i ^ 2) ≤ 2*M :=
    (Real.sqrt_le_sqrt ((h.2 s).trans (by nlinarith [sq_nonneg M] :
      2*M^2 ≤ (2*M)^2))).trans_eq (Real.sqrt_sq (by linarith [h.1]))
  have h₂ := Real.sqrt_le_sqrt he
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h₂
  exact (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by linarith [h.1])).trans_eq (by ring)

def Transport (p : ℤ) (f g : Seq) : Prop := ∀ i, (p:ℂ)*g i = (i:ℂ)*f i

theorem Transport.main_row (h : Transport p f g) (ρ : ℝ) (i : ℤ) :
    |(p:ℝ)| * Strip.mass ρ g i = |(i:ℝ)| * Strip.mass ρ f i := by
  have he := congrArg norm (h i)
  rw [norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_intCast] at he
  rw [Strip.mass,Strip.mass,mul_left_comm,mul_left_comm |(i:ℝ)|,he]

theorem Transport.defect (h : Transport p f g) (ρ : ℝ) (i : ℤ) :
    |(p:ℝ)| * Strip.mass ρ (g-f) i = |(i:ℝ)-(p:ℝ)| * Strip.mass ρ f i := by
  have he : (p:ℂ) * (g-f) i = ((i-p:ℤ):ℂ) * f i := by
    rw [Pi.sub_apply,mul_sub,h,Int.cast_sub,sub_mul]
  have hh := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_intCast,Int.cast_sub] at hh
  rw [Strip.mass,Strip.mass,mul_left_comm,mul_left_comm |(i:ℝ)-(p:ℝ)|,hh]

theorem Transport.total (h : Transport p f g) (hf : Energy ρ f M) (hd : Energy ρ (g-f) N) :
    size ρ f ≤ 2*M + |(p:ℝ)| * (4*N) := by
  apply Real.tsum_le_of_sum_le (mass_nonneg _ _)
  intro s
  have hh := hd.packet (p := p) (s.erase p) (fun i hi => (Finset.mem_erase.mp hi).1)
  have he : ∑ i ∈ s.erase p, mass ρ f i ≤ |(p:ℝ)| * (4*N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => le_of_eq ?_
    have h₁ := zero_lt_one.trans_le (integer_sep (Finset.mem_erase.mp hi).1)
    rw [← mul_div_assoc,h.defect, mul_div_cancel_left₀ _ h₁.ne']
  by_cases hp : p ∈ s
  · rw [← Finset.add_sum_erase s _ hp]
    exact add_le_add (hf.point _) he
  · rw [Finset.erase_eq_of_notMem hp] at he
    exact he.trans (le_add_of_nonneg_left (by linarith [hf.1]))

theorem Transport.low (h : Transport p f g) (hd : Energy ρ (g-f) N)
    (hp : L/2 ≤ |(p:ℝ)|) (hv : ν ≤ L) (s : Finset ℤ) (hs : ∀ i ∈ s, i ∈ low ν) :
    ∑ i ∈ s, mass ρ f i / |(i:ℝ)| ≤ 8*N := by
  have hh := hd.packet (p := 0) s (fun i hi => (hs i hi).1)
  simp only [Int.cast_zero,sub_zero] at hh
  refine le_trans ?_ (show 2 * ∑ i ∈ s, mass ρ (g-f) i / |(i:ℝ)| ≤ 8*N by linarith)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (hs i hi).2
  have he : |(p:ℝ)| ≤ 2 * |(i:ℝ)-(p:ℝ)| := by
    have := abs_sub_abs_le_abs_sub (p:ℝ) (i:ℝ)
    rw [abs_sub_comm] at this
    linarith
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < |(p:ℝ)| by linarith [abs_nonneg (i:ℝ)])
  rw [mul_left_comm _ (2:ℝ),h.defect,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (mass_nonneg _ _ _)

end KAM.I.Strip
