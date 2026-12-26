import KAM.III.PairPrevious
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace KAM.III
open KAM.I

def reverseGolden : ℝ := (Real.sqrt 5-1)/2

theorem reverseGolden_properties : (0 < reverseGolden ∧ reverseGolden < 1) ∧
    reverseGolden^2+reverseGolden=1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs := Real.sqrt_nonneg (5:ℝ)
  have h1 : (1:ℝ) < Real.sqrt 5 := by nlinarith
  have h3 : Real.sqrt (5:ℝ) < 3 := by nlinarith
  unfold reverseGolden
  exact ⟨⟨by linarith,by linarith⟩,by nlinarith⟩

theorem reverseGolden_bad_approx (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    1/(4*(q:ℝ)) ≤ |(q:ℝ)*reverseGolden-p| := by
  let α := reverseGolden
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by linarith
  have ha : 0 < α ∧ α < 1 := reverseGolden_properties.1
  have ha2 : α^2+α=1 := reverseGolden_properties.2
  by_cases hlarge : (1:ℝ) ≤ |(q:ℝ)*α-p|
  · exact ((div_le_iff₀ (mul_pos (by norm_num) hq₀)).2 (by linarith)).trans hlarge
  have hp := abs_lt.mp (lt_of_not_ge hlarge)
  have hsqrt : Irrational (Real.sqrt (5:ℝ)) := (show Nat.Prime 5 by decide).irrational_sqrt
  have hδ : (q:ℝ)*α-p ≠ 0 := by
    intro he
    apply hsqrt.ne_rat (((2*(p:ℚ))+(q:ℚ))/(q:ℚ))
    push_cast
    rw [eq_div_iff hq₀.ne']
    dsimp [α,reverseGolden] at he
    nlinarith
  have hΔ : -(q:ℝ)*(1+α)-p < 0 := by nlinarith [mul_nonneg hq₀.le ha.1.le]
  have he : ((q:ℝ)*α-p)*(-(q:ℝ)*(1+α)-p) =
      ((p^2+p*(q:ℤ)-(q:ℤ)^2:ℤ):ℝ) := by
    push_cast
    nlinarith only [congrArg (fun x : ℝ => (q:ℝ)^2*x) ha2]
  have hn : (p^2+p*(q:ℤ)-(q:ℤ)^2:ℤ) ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact (mul_ne_zero hδ hΔ.ne) he
  have hI : (1:ℝ) ≤ |((p^2+p*(q:ℤ)-(q:ℤ)^2:ℤ):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |p^2+p*(q:ℤ)-(q:ℤ)^2| by have := abs_pos.mpr hn; omega)
  have hΔ' : |-(q:ℝ)*(1+α)-p| ≤ 4*(q:ℝ) := by
    rw [abs_of_neg hΔ]
    nlinarith [mul_le_mul_of_nonneg_left ha.2.le hq₀.le]
  rw [← he,abs_mul] at hI
  exact (div_le_iff₀ (mul_pos (by norm_num) hq₀)).2
    (hI.trans (mul_le_mul_of_nonneg_left hΔ' (abs_nonneg _)))

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem reverse_residual (j k : ℕ) (hk₁ : h.index j+2 ≤ k) (hk₂ : k ≤ h.index (j+1)) :
    |reverseGolden*(CF.den hw k:ℝ)-(CF.den hw (k-1):ℝ)| ≤ h.Q j := by
  let α := reverseGolden
  have ha := reverseGolden_properties.1
  have ha2 := reverseGolden_properties.2
  have hMono : Monotone h.index := monotone_nat_of_le_succ fun a =>
    (Nat.le_add_right _ 2).trans (h.separated a)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k+1=h.index j+2
    · rw [he,show h.index j+2-1=h.index j+1 by omega]
      change |α*(h.Q j:ℝ)-(h.P j:ℝ)| ≤ h.Q j
      have hpq : (h.P j:ℝ) ≤ h.Q j :=
        Nat.cast_le.mpr (KAM.II.den_mono hw (by omega))
      apply abs_le.mpr
      have hq₀ : 0 ≤ (h.Q j:ℝ) := Nat.cast_nonneg _
      have hp₀ : 0 ≤ (h.P j:ℝ) := Nat.cast_nonneg _
      have H := mul_le_mul_of_nonneg_right ha.2.le hq₀
      have H' := mul_nonneg ha.1.le hq₀
      exact ⟨by linarith,by linarith⟩
    · have h₁ : h.index j+2 ≤ k := by omega
      have h₂ : k < h.index (j+1) := by omega
      have hord (a : ℕ) : k ≠ h.index a ∧ k ≠ h.index a+1 := by
        by_cases ha' : a ≤ j
        · have H := hMono ha'
          omega
        · have H := hMono (show j+1 ≤ a by omega)
          omega
      have hr := h.ordinary k (by omega) hord
      have hi := ih h₁ h₂.le
      change |α*(CF.den hw (k+1):ℝ)-(CF.den hw k:ℝ)| ≤ h.Q j
      rw [hr,Nat.cast_add]
      have hre : α*((CF.den hw k:ℝ)+(CF.den hw (k-1):ℝ))-(CF.den hw k:ℝ) =
          -α*(α*(CF.den hw k:ℝ)-(CF.den hw (k-1):ℝ)) := by
        nlinarith only [congrArg (fun x : ℝ => (CF.den hw k:ℝ)*x) ha2]
      rw [hre,abs_mul,abs_neg,abs_of_pos ha.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.2.le).trans hi

include h in
theorem reverse_ratio_error (j : ℕ) :
    |(h.V (j+1):ℝ)/h.U (j+1)-reverseGolden| ≤ (h.Q j:ℝ)/h.U (j+1) := by
  have H := h.reverse_residual j (h.index (j+1)) (h.separated j) le_rfl
  change |reverseGolden*(h.U (j+1):ℝ)-(h.V (j+1):ℝ)| ≤ h.Q j at H
  have hU : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  rw [show (h.V (j+1):ℝ)/h.U (j+1)-reverseGolden =
      ((h.V (j+1):ℝ)-reverseGolden*(h.U (j+1):ℝ))/h.U (j+1) by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  exact div_le_div_of_nonneg_right H hU.le

include h in
theorem small_label_distance (j : ℕ) {q : ℕ} (hq : 1 ≤ q) (p : ℤ)
    (hsize : 8*(q:ℝ)^2*(h.Q j:ℝ) ≤ h.U (j+1)) :
    1/(8*(q:ℝ)^2) ≤ |(p:ℝ)/(q:ℝ)-(h.P (j+1):ℝ)/h.U (j+1)| := by
  let U := (h.U (j+1):ℝ)
  let V := (h.V (j+1):ℝ)
  let Q := (h.Q j:ℝ)
  let p' := p-(q:ℤ)*h.U (j+1)
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hU : 0 < U := Nat.cast_pos.mpr (den_pos hw _)
  have he : (p:ℝ)/(q:ℝ)-(h.P (j+1):ℝ)/U = (p':ℝ)/(q:ℝ)-V/U := by
    rw [h.P_eq,Nat.cast_add,Nat.cast_pow]
    dsimp [p',V,U]
    push_cast
    have hU' : (h.U (j+1):ℝ) ≠ 0 := hU.ne'
    field_simp [hU',hq₀.ne']; ring
  have hR : 1/(4*(q:ℝ)^2) ≤ |(p':ℝ)/(q:ℝ)-reverseGolden| := by
    have H := reverseGolden_bad_approx q hq p'
    rw [show (p':ℝ)/(q:ℝ)-reverseGolden =
      ((p':ℝ)-(q:ℝ)*reverseGolden)/(q:ℝ) by field_simp [hq₀.ne'],
      abs_div,abs_sub_comm,abs_of_pos hq₀]
    exact (show 1/(4*(q:ℝ)^2)=1/(4*(q:ℝ))/(q:ℝ) by field_simp [hq₀.ne']).trans_le
      (div_le_div_of_nonneg_right H hq₀.le)
  have hQ : Q/U ≤ 1/(8*(q:ℝ)^2) := by
    apply (div_le_div_iff₀ hU (by positivity)).2
    have H : 8*(q:ℝ)^2*Q ≤ U := hsize
    linarith only [H]
  have hT := abs_sub ((p':ℝ)/(q:ℝ)-V/U) (reverseGolden-V/U)
  rw [show (p':ℝ)/(q:ℝ)-V/U-(reverseGolden-V/U)=(p':ℝ)/(q:ℝ)-reverseGolden by ring,
    abs_sub_comm reverseGolden] at hT
  rw [he]
  have hE : |V/U-reverseGolden| ≤ Q/U := h.reverse_ratio_error j
  have two : 1/(4*(q:ℝ)^2)=2*(1/(8*(q:ℝ)^2)) := by ring
  linarith only [hR,hT,hE,hQ,two]

end SparsePairs
end KAM.III
