import KAM.III.ProfileWeights
import KAM.III.RationalReverse

/-! The aggregate gap for higher golden cluster rows. -/
noncomputable section
namespace KAM.III.Profile
open Finset

theorem golden_row_distance (a : ℕ) (ha : 0 < a) (j : ℤ) :
    1/(3*(a:ℝ)) ≤ |(j:ℝ)-(a:ℝ)*golden| := by
  have ha' : 1 ≤ (a:ℝ) := Nat.one_le_cast.mpr ha
  have ha₀ := zero_lt_one.trans_le ha'
  have hquad : golden^2+golden=1 := reverseGolden_properties.2
  by_cases hlarge : 1/2 ≤ |(j:ℝ)-(a:ℝ)*golden|
  · refine le_trans ?_ hlarge
    apply (div_le_iff₀ (by positivity : 0 < 3*(a:ℝ))).mpr
    linarith
  have hd := abs_lt.mp (lt_of_not_ge hlarge)
  have hnz : (j:ℝ)-(a:ℝ)*golden ≠ 0 := by
    have hx := reverseGolden_bad_approx a ha j
    rw [abs_sub_comm] at hx
    exact abs_pos.mp ((by positivity : 0 < 1/(4*(a:ℝ))).trans_le hx)
  have hpos : 0 < (j:ℝ)+(a:ℝ)*(1+golden) := by
    have H := golden_bounds.1
    nlinarith [mul_nonneg ha₀.le (show 0 ≤ golden by linarith)]
  have hcap : (j:ℝ)+(a:ℝ)*(1+golden) ≤ 3*(a:ℝ) := by
    obtain ⟨_,hG⟩ := golden_tight
    have hga := mul_le_mul_of_nonneg_left (show golden ≤ 0.619 from hG.le) ha₀.le
    linarith only [hd.2,hga,ha']
  have he : ((j:ℝ)-(a:ℝ)*golden)*((j:ℝ)+(a:ℝ)*(1+golden)) =
      ((j^2+j*(a:ℤ)-(a:ℤ)^2 : ℤ):ℝ) := by
    push_cast
    nlinarith only [congrArg (fun t : ℝ => (a:ℝ)^2*t) hquad]
  have hi : (j^2+j*(a:ℤ)-(a:ℤ)^2 : ℤ) ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact (mul_ne_zero hnz hpos.ne') he
  have hI : (1:ℝ) ≤ |((j^2+j*(a:ℤ)-(a:ℤ)^2 : ℤ):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |j^2+j*(a:ℤ)-(a:ℤ)^2| by have := abs_pos.mpr hi; omega)
  rw [← he,abs_mul,abs_of_pos hpos] at hI
  exact (div_le_iff₀ (by positivity)).mpr (hI.trans
    (mul_le_mul_of_nonneg_left hcap (abs_nonneg _)))

def higherWeight (a : ℕ) (j : ℤ) : ℝ := (((j:ℝ)-(a:ℝ)*golden)^2)⁻¹

theorem half_integer_majorant_summable :
    Summable (fun n : ℕ => (((1/2:ℝ)+(n:ℝ))^2)⁻¹) := by
  have hs : Summable (fun n : ℕ => w ((n:ℤ)+1)) :=
    weight_summable.comp_injective (by intro x y h; exact_mod_cast (add_right_cancel h))
  apply hs.of_nonneg_of_le (fun n => inv_nonneg.mpr (sq_nonneg _))
  intro n
  unfold w
  have h (n : ℕ) : 0 < (n:ℝ)+1-golden := by
    linarith [golden_bounds.2,Nat.cast_nonneg (α:=ℝ) n]
  push_cast
  apply inv_anti₀ (sq_pos_of_pos (h n))
  apply pow_le_pow_left₀ (h n).le
  linarith [golden_bounds.1]

theorem higherWeight_sum (a : ℕ) (ha : 0 < a) :
    Summable (higherWeight a) ∧ (∑' j : ℤ, higherWeight a j) ≤ 9*(a:ℝ)^2+12 := by
  let c := (a:ℝ)*golden
  let b := round c
  let f (j : ℤ) := higherWeight a (j+b)
  let g (n : ℕ) := (((1/2:ℝ)+(n:ℝ))^2)⁻¹
  have hb : |(b:ℝ)-c| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round c
  have hp (n : ℕ) : f ((n:ℤ)+1) ≤ g n := by
    have hdist := (abs_le.mp hb).1
    unfold f g higherWeight
    push_cast
    have hh : 1/2+(n:ℝ) ≤ (n:ℝ)+1+(b:ℝ)-c := by linarith
    have h₀ : 0 < (1/2:ℝ)+(n:ℝ) := by positivity
    apply inv_anti₀ (sq_pos_of_pos h₀)
    exact pow_le_pow_left₀ h₀.le hh _
  have hn (n : ℕ) : f (-((n:ℤ)+1)) ≤ g n := by
    have hdist := (abs_le.mp hb).2
    unfold f g higherWeight
    push_cast
    change (((-(↑n+1)+(b:ℝ)-c)^2)⁻¹) ≤ _
    rw [show -(↑n+1)+(b:ℝ)-c = -(↑n+1-((b:ℝ)-c)) by ring,neg_sq]
    have hh : 1/2+(n:ℝ) ≤ (n:ℝ)+1-((b:ℝ)-c) := by linarith
    have h₀ : 0 < (1/2:ℝ)+(n:ℝ) := by positivity
    exact inv_anti₀ (sq_pos_of_pos h₀) (pow_le_pow_left₀ h₀.le hh _)
  have hnn (j : ℤ) : 0 ≤ f j := inv_nonneg.mpr (sq_nonneg _)
  have hsp := half_integer_majorant_summable.of_nonneg_of_le
    (fun n : ℕ => hnn ((n:ℤ)+1)) hp
  have hsn := half_integer_majorant_summable.of_nonneg_of_le
    (fun n : ℕ => hnn (-((n:ℤ)+1))) hn
  have hs : Summable (fun n : ℕ => f (n:ℤ)) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hsp)
  have hsn' : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hsn)
  have hsall : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hs,hsn'⟩
  have hf₀ : f 0 ≤ 9*(a:ℝ)^2 := by
    have ha₀ : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
    have hd := golden_row_distance a ha b
    change higherWeight a (0+b) ≤ _
    rw [zero_add]
    unfold higherWeight
    rw [← sq_abs]
    exact (inv_anti₀ (sq_pos_of_pos (by positivity : 0 < 1/(3*(a:ℝ))))
      (pow_le_pow_left₀ (by positivity) hd 2)).trans_eq (by field_simp [ha₀.ne']; ring)
  have hg : (∑' n, g n) ≤ 6 := by
    have H := harmonic_quadratic (by norm_num : 0 < (1/2:ℝ))
    norm_num at H
    exact H
  have hsum : (∑' j : ℤ, f j) ≤ 9*(a:ℝ)^2+12 := by
    rw [tsum_of_nat_of_neg_add_one hs hsn,← hs.sum_add_tsum_nat_add 1]
    simp only [sum_range_one,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    linarith only [hf₀,(hsp.tsum_le_tsum hp half_integer_majorant_summable).trans hg,
      (hsn.tsum_le_tsum hn half_integer_majorant_summable).trans hg]
  exact ⟨(Equiv.addRight b).summable_iff.mp hsall,
    ((Equiv.addRight b).tsum_eq (higherWeight a)) ▸ hsum⟩

theorem cubic_inverse_tail (a : ℕ) (ha : 2 ≤ a) :
    Summable (fun n : ℕ => (((n:ℝ)+(a:ℝ))^3)⁻¹) ∧
      (∑' n : ℕ, (((n:ℝ)+(a:ℝ))^3)⁻¹) ≤ (2*((a:ℝ)-1)*(a:ℝ))⁻¹ := by
  let f (n : ℕ) := (((n:ℝ)+(a:ℝ))^3)⁻¹
  let g (n : ℕ) := (2*((n:ℝ)+(a:ℝ)-1)*((n:ℝ)+(a:ℝ)))⁻¹
  have hg₀ (n : ℕ) : 0 ≤ g n := by
    unfold g
    have h : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n])) (by positivity))
  have hstep (n : ℕ) : f n ≤ g n-g (n+1) := by
    let x : ℝ := (n:ℝ)+(a:ℝ)
    have hx : 1 < x := by
      have h : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
      dsimp [x]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hx₀ := zero_lt_one.trans hx
    have h₁ : 0 < x-1 := sub_pos.mpr hx
    have h₂ : 0 < x+1 := by positivity
    have he : (2*(x-1)*x)⁻¹-(2*x*(x+1))⁻¹ = ((x-1)*x*(x+1))⁻¹ := by
      field_simp [h₁.ne',hx₀.ne',h₂.ne']
      ring
    dsimp only [f,g]
    push_cast
    rw [show (n:ℝ)+1+(a:ℝ)=x+1 by unfold x; ring]
    change (x^3)⁻¹ ≤ (2*(x-1)*x)⁻¹-(2*(x+1-1)*(x+1))⁻¹
    rw [add_sub_cancel_right,he]
    exact inv_anti₀ (by positivity) (by nlinarith only [hx₀.le])
  have hnn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hsum (N : ℕ) : ∑ n ∈ range N, f n ≤ g 0 :=
    ((sum_le_sum fun n _ => hstep n).trans_eq (sum_range_sub' g N)).trans
      (sub_le_self _ (hg₀ N))
  simp only [g,Nat.cast_zero,zero_add] at hsum
  exact ⟨summable_of_sum_range_le hnn hsum,Real.tsum_le_of_sum_range_le hnn hsum⟩

theorem higher_rows_sum :
    (∑' n : ℕ, ((n:ℝ)+2)^(-r)*(∑' j : ℤ, higherWeight (n+2) j)) < 3 := by
  let f (n : ℕ) := (((n:ℝ)+2)^3)⁻¹
  let g (n : ℕ) := (((n:ℝ)+2)^5)⁻¹
  let H (n : ℕ) := ((n:ℝ)+2)^(-r)*(∑' j : ℤ, higherWeight (n+2) j)
  have hf : Summable f ∧ (∑' n, f n) ≤ 1/4 := by
    simpa only [Nat.cast_ofNat,show (2*((2:ℝ)-1)*2)⁻¹=1/4 by norm_num] using
      cubic_inverse_tail 2 (by norm_num)
  have hf₁ : (∑' n : ℕ, f (n+1)) ≤ 1/12 := by
    have h := (cubic_inverse_tail 3 (by norm_num)).2
    change (∑' n : ℕ, (((((n+1:ℕ):ℝ)+2)^3)⁻¹)) ≤ _
    push_cast
    simpa only [add_assoc,show (1:ℝ)+2=3 by norm_num,Nat.cast_ofNat,
      show (2*((3:ℝ)-1)*3)⁻¹=1/12 by norm_num] using h
  have hfg (n : ℕ) : g n ≤ f n := by
    unfold g f
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)
  have hgs : Summable g := hf.1.of_nonneg_of_le (fun n => inv_nonneg.mpr (by positivity)) hfg
  have hgs₁ (n : ℕ) : g (n+1) ≤ (1/9)*f (n+1) := by
    let x : ℝ := ((n+1:ℕ):ℝ)+2
    have hx : 3 ≤ x := by unfold x; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hx₀ : 0 < x := by positivity
    change (x^5)⁻¹ ≤ (1/9)*(x^3)⁻¹
    rw [← one_div, ← one_div,div_mul_div_comm,one_mul]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [show x^5=x^3*x^2 by ring,mul_comm 9]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-3)]) (by positivity)
  have hg : (∑' n, g n) ≤ 1/32+(1/9)*(1/12) := by
    rw [← hgs.sum_add_tsum_nat_add 1,sum_range_one]
    have hs := (summable_nat_add_iff 1).2 hf.1
    have hg' := ((summable_nat_add_iff 1).2 hgs).tsum_le_tsum hgs₁ (hs.mul_left (1/9:ℝ))
    rw [tsum_mul_left] at hg'
    have hf' := mul_le_mul_of_nonneg_left hf₁ (by norm_num : 0 ≤ (1:ℝ)/9)
    norm_num [g] at *
    linarith only [hg',hf']
  have hH (n : ℕ) : H n ≤ 9*f n+12*g n := by
    let x : ℝ := (n:ℝ)+2
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hx₀ := zero_lt_one.trans_le hx
    have hrow := (higherWeight_sum (n+2) (by omega)).2
    push_cast at hrow
    change x^(-r)*(∑' j : ℤ, higherWeight (n+2) j) ≤ 9*(x^3)⁻¹+12*(x^5)⁻¹
    calc
      _ ≤ x^(-r)*(9*x^2+12) := mul_le_mul_of_nonneg_left hrow (by positivity)
      _ ≤ x^(-5:ℝ)*(9*x^2+12) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [r])) (by positivity)
      _ = _ := by rw [Real.rpow_neg hx₀.le,Real.rpow_ofNat]; field_simp [hx₀.ne']
  have hmajor := (hf.1.mul_left (9:ℝ)).add (hgs.mul_left (12:ℝ))
  have hHs := hmajor.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (tsum_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _))) hH
  have hu := hHs.tsum_le_tsum hH hmajor
  rw [Summable.tsum_add (hf.1.mul_left (9:ℝ)) (hgs.mul_left (12:ℝ)),tsum_mul_left,tsum_mul_left] at hu
  change (∑' n, H n) < 3
  linarith only [hu,hf.2,hg]

end KAM.III.Profile
