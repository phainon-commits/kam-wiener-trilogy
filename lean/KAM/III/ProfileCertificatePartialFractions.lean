import KAM.III.ProfileCertificateCorrelation
import KAM.III.ProfileCertificateNormalize

/-! The telescoping correction in the correlation of the inverse squares. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open Filter
open scoped Topology

def firstPower (j : ℤ) : ℝ := ((j:ℝ)-golden)⁻¹

theorem shifted_nonzero (j : ℤ) : (j:ℝ)-golden ≠ 0 := by
  intro he
  have hz := phase_weight_pos j
  simp [w,he] at hz

theorem firstPower_sq (j : ℤ) : firstPower j ^ 2 = w j := by
  unfold firstPower w
  rw [inv_pow]

theorem firstPower_step (j : ℤ) :
    firstPower j-firstPower (j+1) = firstPower j*firstPower (j+1) := by
  have h₁ := shifted_nonzero j
  have h₂ := shifted_nonzero (j+1)
  unfold firstPower
  push_cast at h₂ ⊢
  field_simp [h₁,h₂]
  ring

theorem firstPower_diff_summable :
    Summable (fun j => firstPower j-firstPower (j+1)) := by
  have hs : Summable (fun j : ℤ => w j+w (j+1)) :=
    weight_summable.add (weight_summable.comp_injective (fun _ _ h => by omega))
  apply Summable.of_norm_bounded hs
  intro j
  rw [firstPower_step,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,← firstPower_sq,← firstPower_sq,
    ← sq_abs (firstPower j),← sq_abs (firstPower (j+1))]
  nlinarith only [sq_nonneg (|firstPower j|- |firstPower (j+1)|),
    abs_nonneg (firstPower j),abs_nonneg (firstPower (j+1))]

theorem firstPower_nat_zero : Tendsto (fun n : ℕ => firstPower n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)-golden) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt (b+golden)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa [firstPower,Function.comp_def] using tendsto_inv_atTop_zero.comp h

theorem firstPower_neg_nat_zero : Tendsto (fun n : ℕ => firstPower (-(n:ℤ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+golden) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt (b-golden)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he (n : ℕ) : firstPower (-(n:ℤ)) = -((n:ℝ)+golden)⁻¹ := by
    unfold firstPower
    push_cast
    rw [show -(n:ℝ)-golden = -((n:ℝ)+golden) by ring,inv_neg]
  simp_rw [he]
  simpa using (tendsto_inv_atTop_zero.comp h).neg

theorem firstPower_diff_sum :
    (∑' j : ℤ, (firstPower j-firstPower (j+1))) = 0 := by
  let f := fun j : ℤ => firstPower j-firstPower (j+1)
  have hs := firstPower_diff_summable
  have hp : Summable (fun n : ℕ => f n) := hs.comp_injective Nat.cast_injective
  have hn : Summable (fun n : ℕ => f (-((n:ℤ)+1))) :=
    hs.comp_injective (fun _ _ h => by omega)
  change (∑' j, f j) = 0
  rw [tsum_of_nat_of_neg_add_one hp hn]
  have hpt : (∑' n : ℕ, f n) = firstPower 0 := by
    apply tendsto_nhds_unique hp.hasSum.tendsto_sum_nat
    have h : Tendsto (fun n : ℕ => firstPower 0-firstPower n) atTop (𝓝 (firstPower 0-0)) :=
      tendsto_const_nhds.sub firstPower_nat_zero
    rw [sub_zero] at h
    refine h.congr (fun N => ?_)
    exact (Finset.sum_range_sub' (fun n : ℕ => firstPower n) N).symm
  have hnt : (∑' n : ℕ, f (-((n:ℤ)+1))) = -firstPower 0 := by
    apply tendsto_nhds_unique hn.hasSum.tendsto_sum_nat
    have he (n : ℕ) : f (-((n:ℤ)+1)) =
        - (firstPower (-(n:ℤ))-firstPower (-((n+1:ℕ):ℤ))) := by
      dsimp [f]
      rw [show -((n:ℤ)+1)+1 = -(n:ℤ) by omega]
      ring
    have hN (N : ℕ) : (∑ n ∈ Finset.range N, f (-((n:ℤ)+1))) =
        -(firstPower 0-firstPower (-(N:ℤ))) := by
      simp_rw [he]
      rw [Finset.sum_neg_distrib]
      have hs' := Finset.sum_range_sub' (fun n : ℕ => firstPower (-(n:ℤ))) N
      rw [hs']
      simp
    simpa only [sub_zero] using
      ((tendsto_const_nhds.sub firstPower_neg_nat_zero).neg.congr (fun N => (hN N).symm))
  rw [hpt,hnt,add_neg_cancel]

theorem firstPower_gap_hasSum (d : ℕ) :
    HasSum (fun j : ℤ => firstPower j-firstPower (j+d)) 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : ℤ ≃ ℤ := Equiv.addRight d
    have hs : HasSum (fun j : ℤ => firstPower j-firstPower (j+1)) 0 :=
      firstPower_diff_sum ▸ firstPower_diff_summable.hasSum
    have hs' := e.hasSum_iff.mpr hs
    have h := ih.add hs'
    rw [add_zero] at h
    have h' : HasSum (fun j : ℤ => (firstPower j-firstPower (j+d))+
        (firstPower (j+d)-firstPower (j+d+1))) 0 := h
    convert h' using 1
    funext j
    push_cast
    rw [← add_assoc]
    ring

theorem unsigned_weight_correlation (d : ℕ) (hd : 0 < d) :
    HasSum (fun j : ℤ => w j*w (j+d)) (2*mass/(d:ℝ)^2) := by
  let e : ℤ ≃ ℤ := Equiv.addRight d
  have hw : HasSum w mass := weight_summable.hasSum
  have hs := (((hw.add (e.hasSum_iff.mpr hw)).div_const ((d:ℝ)^2)).sub
    ((firstPower_gap_hasSum d).mul_left (2/(d:ℝ)^3)))
  have hs' : mass+mass=2*mass := by ring
  rw [mul_zero,sub_zero,hs'] at hs
  have hr : HasSum (fun j : ℤ => (w j+w (j+d))/(d:ℝ)^2-(2/(d:ℝ)^3)*
      (firstPower j-firstPower (j+d))) (2*mass/(d:ℝ)^2) := hs
  have he (j : ℤ) : (w j+w (j+d))/(d:ℝ)^2-(2/(d:ℝ)^3)*
      (firstPower j-firstPower (j+d)) = w j*w (j+d) := by
    have h₁ := shifted_nonzero j
    have h₂ := shifted_nonzero (j+d)
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold w firstPower
    push_cast at h₂ ⊢
    field_simp [h₁,h₂,hd']
    ring
  simpa only [he] using hr

theorem signed_weight_correlation (d : ℕ) (hd : 0 < d) :
    referenceCorrelation d = 2*mass/(d:ℝ)^2-
      2*∑ j ∈ Finset.Icc (1-(d:ℤ)) 0, w j*w (j+d) := by
  let S := Finset.Icc (1-(d:ℤ)) 0
  let g := fun j : ℤ => if j ∈ S then w j*w (j+d) else 0
  have hg : Summable g :=
    summable_of_ne_finset_zero (s:=S) (fun j hj => if_neg hj)
  have hg' : (∑' j, g j) = ∑ j ∈ S, w j*w (j+d) := by
    rw [tsum_eq_sum (s:=S) (fun j hj => if_neg hj)]
    exact Finset.sum_congr rfl (fun j hj => if_pos hj)
  have he (j : ℤ) : signedWeight j*signedWeight (j+d) = w j*w (j+d)-2*g j := by
    unfold signedWeight g
    by_cases h₁ : j ≤ 0 <;> by_cases h₂ : j+(d:ℤ) ≤ 0
    · have h : j ∉ S := by simp only [S,Finset.mem_Icc]; omega
      rw [if_pos h₁,if_pos h₂,if_neg h]
      ring
    · have h : j ∈ S := by simp only [S,Finset.mem_Icc]; omega
      rw [if_pos h₁,if_neg h₂,if_pos h]
      ring
    · omega
    · have h : j ∉ S := by simp only [S,Finset.mem_Icc]; omega
      rw [if_neg h₁,if_neg h₂,if_neg h]
      ring
  unfold referenceCorrelation
  simp_rw [he]
  rw [Summable.tsum_sub (unsigned_weight_correlation d hd).summable (hg.mul_left 2),
    (unsigned_weight_correlation d hd).tsum_eq,tsum_mul_left,hg']

end KAM.III.Profile.Certificate






