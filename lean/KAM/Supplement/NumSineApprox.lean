import KAM.Supplement.NumSine
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.I.Strip

def modeSineRows : Finset ℤ := Finset.Icc (-12) 12

theorem modeSineRows_mem (j : ℤ) : j ∈ modeSineRows ↔ j.natAbs ≤ 12 := by
  unfold modeSineRows
  simp only [Finset.mem_Icc]
  omega

theorem modeBessel_tail_shift {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (i : ℕ) :
    besselJ (i+13) z ≤ ((z/2)^13/(Nat.factorial 13:ℕ))*(1/2:ℝ)^i := by
  have hb := (modeBessel_head hz (hz'.trans (by norm_num)) (i+13)).2
  have hd : ((Nat.factorial 13:ℕ):ℝ) ≤ ((i+13).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show 13 ≤ i+13 by omega)
  have hp := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) (show z/2 ≤ 1/2 by linarith) i
  refine hb.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans ?_)
  rw [pow_add]
  calc
    (z/2)^i*(z/2)^13/((Nat.factorial 13:ℕ):ℝ) =
        ((z/2)^13/((Nat.factorial 13:ℕ):ℝ))*(z/2)^i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem modeBessel_tail_sum {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑' j : ℤ, if j ∈ modeSineRows then 0 else besselJ j.natAbs z) ≤
      4*((z/2)^13/(Nat.factorial 13:ℕ)) := by
  let a (j : ℤ) := if j ∈ modeSineRows then 0 else besselJ j.natAbs z
  have hn (j : ℤ) : 0 ≤ besselJ j.natAbs z :=
    (modeBessel_head hz (hz'.trans (by norm_num)) _).1
  have hJ : Summable (fun j : ℤ => besselJ j.natAbs z) := by
    have h := (cosineExpSeq_mem z).abs_summable le_rfl
    simpa only [← cosineExp_fourier, bessel_norm hz hz'] using h
  have ha : Summable a := hJ.of_nonneg_of_le (fun j => by
    unfold a
    split_ifs
    · exact le_rfl
    · exact hn j) (fun j => by
    unfold a
    split_ifs
    · exact hn j
    · exact le_rfl)
  let u (n : ℕ) := a n
  let v (n : ℕ) := a (-((n:ℤ)+1))
  have hu : Summable u := ha.comp_injective Nat.cast_injective
  have hv : Summable v := ha.comp_injective (fun _ _ h => by omega)
  have hu0 (i : ℕ) (hi : i ∈ Finset.range 13) : u i = 0 := by
    exact if_pos ((modeSineRows_mem _).mpr (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hv0 (i : ℕ) (hi : i ∈ Finset.range 12) : v i = 0 := by
    have hh := Finset.mem_range.mp hi
    exact if_pos ((modeSineRows_mem _).mpr (by omega))
  let M : ℝ := (z/2)^13/(Nat.factorial 13:ℕ)
  let b : ℕ → ℝ := fun n => M*(1/2:ℝ)^n
  have hb : Summable b := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_left M
  have hBu (i : ℕ) : u (i+13) ≤ b i := by
    have hnot : ¬ ((i+13:ℕ):ℤ) ∈ modeSineRows := by rw [modeSineRows_mem]; omega
    simpa only [u,a,if_neg hnot,Int.natAbs_natCast,b,M] using modeBessel_tail_shift hz hz' i
  have hBv (i : ℕ) : v (i+12) ≤ b i := by
    have he : (-(((i+12:ℕ):ℤ)+1)).natAbs = i+13 := by omega
    have hnot : ¬ (-(((i+12:ℕ):ℤ)+1)) ∈ modeSineRows := by rw [modeSineRows_mem,he]; omega
    simpa only [v,a,if_neg hnot,he,b,M] using modeBessel_tail_shift hz hz' i
  have ht : (∑' i, b i) = 2*M := by rw [tsum_mul_left,tsum_geometric_two,mul_comm]
  have hu' := ((summable_nat_add_iff 13).2 hu).tsum_le_tsum hBu hb
  have hv' := ((summable_nat_add_iff 12).2 hv).tsum_le_tsum hBv hb
  change (∑' j, a j) ≤ 4*M
  rw [tsum_of_nat_of_neg_add_one hu hv,← hu.sum_add_tsum_nat_add 13,← hv.sum_add_tsum_nat_add 12,
    Finset.sum_eq_zero hu0,Finset.sum_eq_zero hv0,zero_add,zero_add]
  linarith only [hu',hv',ht]

def modeSineRatSigned (F : ℕ → ℚ) (j : ℤ) : ℚ :=
  (if j<0 then (-1:ℚ)^j.natAbs else 1)*F j.natAbs

theorem modeSineRatSigned_cast (F : ℕ → ℚ) (j : ℤ) :
    (modeSineRatSigned F j:ℝ) = modeSign j*(F j.natAbs:ℝ) := by
  unfold modeSineRatSigned modeSign
  split_ifs <;> push_cast <;> rfl

def modeSineApprox (F : ℕ → ℚ) (q : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ modeSineRows, ((modeSineRatSigned F j:ℚ):ℂ)*wave ((q:ℤ)*j) x

theorem modeSineApprox_continuous (F : ℕ → ℚ) (q : ℕ) : Continuous (modeSineApprox F q) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (wave_continuous _))

theorem modeSineApprox_error (F : ℕ → ℚ) (q : ℕ) (hq : 0 < q)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    {E : ℝ} (hF : ∀ n ≤ 12, |besselJ n z-(F n:ℝ)| ≤ E) (x : ℝ) :
    ‖phaseExp (modeSine q hq z) x-modeSineApprox F q x‖ ≤
      25*E+4*((z/2)^13/(Nat.factorial 13:ℕ)) := by
  let a (j : ℤ) := ((modeSign j*besselJ j.natAbs z:ℝ):ℂ)*wave ((q:ℤ)*j) x
  let b (j : ℤ) := if j ∈ modeSineRows then ((modeSineRatSigned F j:ℚ):ℂ)*wave ((q:ℤ)*j) x else 0
  let c (j : ℤ) := if j ∈ modeSineRows then E else besselJ j.natAbs z
  let c₁ (j : ℤ) := if j ∈ modeSineRows then E else 0
  let c₂ (j : ℤ) := if j ∈ modeSineRows then 0 else besselJ j.natAbs z
  have ha : Summable a := modeSine_coeff_summable q z x
  have hb : Summable b := summable_of_ne_finset_zero (s:=modeSineRows) (fun j hj => if_neg hj)
  have hc₁ : Summable c₁ := summable_of_ne_finset_zero (s:=modeSineRows) (fun j hj => if_neg hj)
  have hJ : Summable (fun j : ℤ => besselJ j.natAbs z) := by
    have h := (cosineExpSeq_mem z).abs_summable le_rfl
    simpa only [← cosineExp_fourier,bessel_norm hz hz'] using h
  have hN (j : ℤ) : 0 ≤ besselJ j.natAbs z := (modeBessel_head hz (hz'.trans (by norm_num)) _).1
  have hc₂ : Summable c₂ := hJ.of_nonneg_of_le (fun j => by
    dsimp only [c₂]
    split_ifs <;> first | exact le_rfl | exact hN j) (fun j => by
    dsimp only [c₂]
    split_ifs <;> first | exact le_rfl | exact hN j)
  have hc : c = fun j => c₁ j+c₂ j := by
    funext j
    by_cases h : j ∈ modeSineRows <;> simp [c,c₁,c₂,h]
  have hterm (j : ℤ) : ‖a j-b j‖ ≤ c j := by
    by_cases h : j ∈ modeSineRows
    · simp only [a,b,c,if_pos h]
      rw [← sub_mul,norm_mul,wave_real,mul_one,← Complex.ofReal_ratCast,modeSineRatSigned_cast,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,modeSign_abs,one_mul]
      exact hF _ ((modeSineRows_mem j).mp h)
    · simp only [a,b,c,if_neg h,sub_zero,norm_mul,wave_real,mul_one,Complex.norm_real,Real.norm_eq_abs,
        modeSign_abs,one_mul,abs_of_nonneg (hN j),le_rfl]
  have hsum₁ : (∑' j, c₁ j) = 25*E := by
    rw [tsum_eq_sum (s:=modeSineRows) (fun j hj => show c₁ j = 0 from if_neg hj)]
    simp only [c₁,Finset.sum_congr rfl (fun j hj => if_pos hj : ∀ j ∈ modeSineRows,
      (if j ∈ modeSineRows then E else 0) = E),Finset.sum_const,nsmul_eq_mul]
    norm_num [modeSineRows,Int.card_Icc,show (25:ℤ).toNat=25 by decide]
  have hsumB : (∑' j, b j) = modeSineApprox F q x := by
    rw [tsum_eq_sum (s:=modeSineRows) (fun j hj => show b j = 0 from if_neg hj)]
    exact Finset.sum_congr rfl (fun _ hj => if_pos hj)
  rw [modeSine_series,← hsumB,show (∑' j, a j)-(∑' j, b j) = ∑' j, (a j-b j) from
    (Summable.tsum_sub ha hb).symm]
  have hs := (ha.sub hb).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hterm (hc ▸ hc₁.add hc₂)).trans ?_)
  rw [hc,Summable.tsum_add hc₁ hc₂,hsum₁]
  exact add_le_add le_rfl (modeBessel_tail_sum hz hz')

end KAM.Supplement
