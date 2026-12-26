import KAM.III.SignedGridCount
import KAM.III.VariationGrid

noncomputable section
namespace KAM.III
open Finset KAM.I.Strip

theorem waveReciprocal_err (x : ℝ) {ε : ℝ} (hε : 0 < ε) (hx : ε ≤ err x 1) :
    ‖waveReciprocal x‖ ≤ 1/(4*ε) := by
  have H : chord x 1=‖1-signedWave x‖ := by
    unfold chord symbol signedWave
    exact norm_sub_rev _ _
  rw [waveReciprocal,norm_inv,one_div,← H]
  exact inv_anti₀ (mul_pos (by norm_num) hε)
    ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (chord_lower x 1))

theorem GridProxy.near_err_count {g : ℤ → ℝ} {s : Finset ℤ} {U V W D ρ : ℝ}
    (a : GridProxy g s U V W) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ U*D) :
    (((s.filter fun i => err (g i) 1 ≤ ρ).card:ℝ)/U) ≤
      (W*D+2)*(2*ρ/V+1/U) := by
  simpa only [err,residue,Int.cast_one,one_mul] using a.near_count hD hρ hdiam

theorem GridProxy.reciprocal_levels {g : ℤ → ℝ} {s : Finset ℤ} {U V W D ε : ℝ}
    (a : GridProxy g s U V W) (hD : 0 ≤ D) (hε : 0 < ε)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ U*D) (n : ℕ) :
    (∑ i ∈ s.filter (fun i => ε ≤ err (g i) 1 ∧ err (g i) 1 ≤ ε*2^n),
      ‖waveReciprocal (g i)‖)/U ≤
      (W*D+2)*(((n:ℝ)+1)/V+(3-2*(1/2:ℝ)^n)/(4*ε*U)) := by
  classical
  let K := W*D+2
  have hK : 0 ≤ K := by dsimp [K]; linarith [mul_nonneg a.speed_hi hD]
  have hVU := a.mesh_pos
  have hVV := a.speed_pos
  have shell {t ρ : ℝ} {f : Finset ℤ} (ht : 0 < t) (hρ : 0 ≤ ρ)
      (hf : ∀ i ∈ f, i ∈ s ∧ t ≤ err (g i) 1 ∧ err (g i) 1 ≤ ρ) :
      (∑ i ∈ f, ‖waveReciprocal (g i)‖)/U ≤ K*(2*ρ/V+1/U)*(1/(4*t)) := by
    have hsub : f ⊆ s.filter (fun i => err (g i) 1 ≤ ρ) := fun i hi =>
      mem_filter.mpr ⟨(hf i hi).1,(hf i hi).2.2⟩
    have hc := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hVU.le).trans
      (a.near_err_count hD hρ hdiam)
    have hs : ∑ i ∈ f, ‖waveReciprocal (g i)‖ ≤ ∑ _ ∈ f, 1/(4*t) :=
      sum_le_sum fun i hi => waveReciprocal_err _ ht (hf i hi).2.1
    refine (div_le_div_of_nonneg_right hs hVU.le).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,mul_one]
    refine (shell hε hε.le (by
      intro i hi
      exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)).trans ?_
    have H : (2*ε/V+1/U)*(1/(4*ε)) ≤ (1/V+(3-2*1)/(4*ε*U)) := by
      field_simp [hε.ne',hVU.ne',hVV.ne']
      nlinarith [mul_nonneg hε.le hVU.le]
    simpa only [K,mul_assoc,mul_one] using (mul_le_mul_of_nonneg_left H hK)
  | succ n ih =>
    let f := s.filter (fun i => ε ≤ err (g i) 1 ∧ err (g i) 1 ≤ ε*2^(n+1))
    let L := fun i : ℤ => err (g i) 1 ≤ ε*2^n
    have hpow : (0:ℝ) < 2^n := by positivity
    have hlt : ε*2^n ≤ ε*2^(n+1) := by rw [pow_succ]; nlinarith [mul_nonneg hε.le hpow.le]
    have hf : f.filter L = s.filter (fun i => ε ≤ err (g i) 1 ∧ err (g i) 1 ≤ ε*2^n) := by
      ext i
      simp only [f,L,mem_filter]
      grind
    have hS := shell (f := f.filter fun i => ¬ L i) (t := ε*2^n) (ρ := ε*2^(n+1))
      (by positivity) (by positivity) (by
        intro i hi
        have h := mem_filter.mp hi
        exact ⟨(mem_filter.mp h.1).1,le_of_lt (not_le.mp h.2),(mem_filter.mp h.1).2.2⟩)
    have he : (2*(ε*2^(n+1))/V+1/U)*(1/(4*(ε*2^n))) =
        1/V+(1/2:ℝ)^n/(4*ε*U) := by
      rw [pow_succ,one_div,div_pow,one_pow]
      field_simp [hVU.ne',hVV.ne',hε.ne',hpow.ne']
      ring
    change (∑ i ∈ f, ‖waveReciprocal (g i)‖)/U ≤ _
    rw [← sum_filter_add_sum_filter_not f L,add_div,hf]
    refine (add_le_add ih hS).trans_eq ?_
    rw [mul_assoc K,he,Nat.cast_succ,pow_succ]
    dsimp [K]
    ring

theorem GridProxy.mean_reciprocal {g : ℤ → ℝ} {s : Finset ℤ} {U V W D P m : ℝ}
    (a : GridProxy g s U V W) (hD : 0 ≤ D) (hP : 1 ≤ P) (hm : 0 ≤ m)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ U*D) :
    let ε := P^(-m)
    (∑ i ∈ s.filter (fun i => ε ≤ err (g i) 1), ‖waveReciprocal (g i)‖)/U ≤
      (W*D+2)*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U)) := by
  let ε := P^(-m)
  have hP' := zero_lt_one.trans_le hP
  have he : 0 < ε := Real.rpow_pos_of_pos hP' _
  have hU := a.mesh_pos
  obtain ⟨n,hn,hn'⟩ := exists_logarithmic_degree hP (show (1:ℝ) ≤ 1 from le_rfl) hm
  rw [one_mul,one_div,inv_pow,← div_eq_inv_mul,div_le_one (by positivity)] at hn
  have hεn : 1 ≤ ε*(2:ℝ)^n := by
    dsimp [ε]
    rw [Real.rpow_neg hP'.le,inv_mul_eq_div,one_le_div (Real.rpow_pos_of_pos hP' _)]
    exact hn
  have hcut : s.filter (fun i => ε ≤ err (g i) 1) =
      s.filter (fun i => ε ≤ err (g i) 1 ∧ err (g i) 1 ≤ ε*(2:ℝ)^n) := by
    ext i
    have H := err_half (g i) 1
    simp only [mem_filter]
    grind
  change (∑ i ∈ s.filter (fun i => ε ≤ err (g i) 1), ‖waveReciprocal (g i)‖)/U ≤ _
  rw [hcut]
  refine (a.reciprocal_levels hD he hdiam n).trans ?_
  have hV := a.speed_pos
  have hn'' : (n:ℝ)+1 ≤ 2+m*Real.log P/Real.log 2 := by rw [Real.log_one,zero_add] at hn'; linarith
  apply mul_le_mul_of_nonneg_left _ (by linarith [mul_nonneg a.speed_hi hD])
  exact add_le_add (div_le_div_of_nonneg_right hn'' hV.le)
    (div_le_div_of_nonneg_right (by linarith [show 0 ≤ (1/2:ℝ)^n by positivity]) (by positivity))

end KAM.III
