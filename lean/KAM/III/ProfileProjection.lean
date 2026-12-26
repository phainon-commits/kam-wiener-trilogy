import KAM.III.ProfileLogCoeffs
import KAM.III.ProfileEnergy

/-! Quantitative projection of an argument with quadratic Fourier decay. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set

def phaseProjection (D : ℕ) (f : Seq) (j : ℤ) : ℂ :=
  if 0 < j.natAbs ∧ j.natAbs ≤ D then f j else 0

def projectPhase (D : ℕ) (f : Seq) (hf : RealSeq f) : Phase where
  seq := phaseProjection D f
  weighted := summable_of_ne_finset_zero (s:=Finset.Icc (-(D:ℤ)) (D:ℤ)) (fun j hj => by
    have hn : ¬ (0 < j.natAbs ∧ j.natAbs ≤ D) := by
      rintro ⟨_,hh⟩
      apply hj
      rw [Finset.mem_Icc, ← abs_le,Int.abs_eq_natAbs]
      exact_mod_cast hh
    simp only [phaseProjection,if_neg hn,norm_zero,mul_zero])
  real := fun j => by
    simp only [phaseProjection,Int.natAbs_neg]
    split
    · exact hf j
    · simp
  mean_zero := by simp [phaseProjection]

theorem projection_cost {D : ℕ} (hD : 0 < D) (f : Seq) (hf : RealSeq f)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ j : ℤ, |(j:ℝ)|^2*‖f j‖ ≤ A) :
    (projectPhase D f hf).cost ≤ 3*A*(D:ℝ)^(s-1) := by
  let S : Finset ℤ := Finset.Icc (-(D:ℤ)) (D:ℤ)
  let F := fun j => KAM.I.Wiener.weight s j*‖phaseProjection D f j‖
  have hvan (j : ℤ) (hj : j ∉ S) : F j = 0 := by
    have hn : ¬ (0 < j.natAbs ∧ j.natAbs ≤ D) := by
      rintro ⟨_,hh⟩
      apply hj
      change j ∈ Finset.Icc (-(D:ℤ)) (D:ℤ)
      rw [Finset.mem_Icc,← abs_le,Int.abs_eq_natAbs]
      exact_mod_cast hh
    simp only [F,phaseProjection,if_neg hn,norm_zero,mul_zero]
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hi (j : ℤ) : F j ≤ A*(D:ℝ)^(s-2) := by
    unfold F phaseProjection
    split
    · rename_i hj
      have hj' : |(j:ℝ)| = (j.natAbs:ℝ) := by
        rw [← Int.cast_abs]
        exact (congrArg (fun i : ℤ => (i:ℝ)) (Int.abs_eq_natAbs j)).trans (Int.cast_natCast _)
      have hj₀ : (1:ℝ) ≤ |(j:ℝ)| := by
        rw [hj']
        exact_mod_cast hj.1
      have hjD : |(j:ℝ)| ≤ D := by rw [hj']; exact_mod_cast hj.2
      rw [KAM.I.Wiener.weight,max_eq_right hj₀]
      have hp : 0 < |(j:ℝ)| := zero_lt_one.trans_le hj₀
      calc
        _ = |(j:ℝ)|^(s-2) * (|(j:ℝ)|^2*‖f j‖) := by
          rw [← Real.rpow_natCast |(j:ℝ)| 2, ← mul_assoc,← Real.rpow_add hp]
          norm_num
        _ ≤ _ := by
          rw [mul_comm A]
          exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hj₀) hjD (by norm_num [s,r]))
            (h j) (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg hDp.le _)
    · rw [norm_zero,mul_zero]
      exact mul_nonneg hA (Real.rpow_nonneg hDp.le _)
  have hcard : (S.card:ℝ) ≤ 3*(D:ℝ) := by
    have he : S.card = 2*D+1 := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    have hcard' : S.card ≤ 3*D := by omega
    exact_mod_cast hcard'
  change (∑' j, F j) ≤ _
  rw [tsum_eq_sum hvan]
  refine (Finset.sum_le_sum (fun j _ => hi j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hA (by positivity))).trans_eq ?_
  calc
    _ = (3*A)*((D:ℝ)*(D:ℝ)^(s-2)) := by ring
    _ = _ := by rw [mul_comm (D:ℝ),← Real.rpow_add_one hDp.ne']; congr 2; ring

theorem quartic_tail_nat {D : ℕ} (hD : 0 < D) :
    Summable (fun n : ℕ => (((D:ℝ)+(n:ℝ)+1)^4)⁻¹) ∧
      (∑' n : ℕ, (((D:ℝ)+(n:ℝ)+1)^4)⁻¹) ≤ ((D:ℝ)^3)⁻¹ := by
  let f := fun n : ℕ => (((D:ℝ)+(n:ℝ)+1)^4)⁻¹
  let g := fun n : ℕ => (((D:ℝ)+(n:ℝ))^3)⁻¹
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have h₀ (n : ℕ) : 0 ≤ f n := inv_nonneg.mpr (by positivity)
  have hs (n : ℕ) : f n ≤ g n-g (n+1) := by
    let x : ℝ := (D:ℝ)+(n:ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by positivity
    unfold f g
    push_cast
    rw [← add_assoc (D:ℝ)]
    change ((x+1)^4)⁻¹ ≤ (x^3)⁻¹-((x+1)^3)⁻¹
    field_simp [hx.ne',hx'.ne']
    nlinarith [pow_nonneg hx.le 4,pow_nonneg hx.le 3,pow_nonneg hx.le 2]
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ ((D:ℝ)^3)⁻¹ := by
    have ht : ∑ n ∈ Finset.range N, (g n-g (n+1)) = g 0-g N := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; ring
    refine (Finset.sum_le_sum (fun n _ => hs n)).trans (ht.le.trans ?_)
    have hn : 0 ≤ g N := by dsimp [g]; positivity
    simpa [g] using sub_le_self (g 0) hn
  exact ⟨summable_of_sum_range_le h₀ hsum,Real.tsum_le_of_sum_range_le h₀ hsum⟩

theorem quartic_tail_int {D : ℕ} (hD : 0 < D) :
    let u : ℤ → ℝ := fun j => if D < j.natAbs then (|(j:ℝ)|^4)⁻¹ else 0
    Summable u ∧ (∑' j, u j) ≤ 2*((D:ℝ)^3)⁻¹ := by
  dsimp only
  let u : ℤ → ℝ := fun j => if D < j.natAbs then (|(j:ℝ)|^4)⁻¹ else 0
  let v := fun n : ℕ => u ((n:ℤ)+1)
  have hEven : Function.Even u := fun j => by simp [u]
  have he (n : ℕ) : v (n+D) = (((D:ℝ)+(n:ℝ)+1)^4)⁻¹ := by
    simp only [v,u,← Int.natCast_succ,Int.natAbs_natCast]
    rw [if_pos (by omega)]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring
  obtain ⟨hs,h⟩ := quartic_tail_nat hD
  have hv : Summable v := (summable_nat_add_iff D).1 (by simpa only [he] using hs)
  have hv' : ∑' n, v n ≤ ((D:ℝ)^3)⁻¹ := by
    rw [← hv.sum_add_tsum_nat_add D]
    have hz : ∑ n ∈ Finset.range D, v n = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      simp only [v,u,← Int.natCast_succ,Int.natAbs_natCast]
      rw [if_neg (by have := Finset.mem_range.mp hn; omega)]
    rw [hz,zero_add]
    simpa only [he] using h
  have hnat : Summable (fun n : ℕ => u (n:ℤ)) := (summable_nat_add_iff 1).1 (by
    simpa only [v,Nat.cast_add,Nat.cast_one] using hv)
  have hneg : Summable (fun n : ℕ => u (-(n:ℤ))) :=
    hnat.congr fun n => (hEven (n:ℤ)).symm
  have huv : Summable u :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat,hneg⟩
  refine ⟨huv,?_⟩
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven huv]
  have he' : (∑' n : ℕ+, u (n:ℕ)) = ∑' n, v n := by
    rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => u (n:ℤ))]
    simp only [v,Nat.cast_succ]
  rw [he',show u 0 = 0 by simp [u],zero_add,two_nsmul]
  linarith

end KAM.III.Profile
