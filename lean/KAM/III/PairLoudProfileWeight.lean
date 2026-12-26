import KAM.III.PairLoudTorusDiff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace KAM.III.History.Loud
open Finset UnitAddTorus KAM.I KAM.I.Strip

def majorant (n : ℤ) : ℝ := max 1 |(n:ℝ)|

theorem one_le_majorant (n : ℤ) : 1 ≤ majorant n := le_max_left _ _

theorem summable_majorant : Summable (fun n : ℤ => (majorant n ^ 2)⁻¹) := by
  have hs := (Real.summable_one_div_int_pow (p:=2)).2 (by norm_num)
  have h₀ : Summable (fun n : ℤ => 1/(n:ℝ)^2 + if n = 0 then 1 else 0) :=
    hs.add ((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable)
  apply h₀.congr
  intro x
  by_cases hx : x = 0
  · simp [hx,majorant]
  · have hh : (1:ℤ) ≤ |x| := Int.add_one_le_of_lt (abs_pos.mpr hx)
    have hh' : (1:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast hh
    simp [hx,majorant,max_eq_right hh',sq_abs,one_div]

theorem summable_profile_majorant (d : ℕ) :
    Summable (fun n : Fin d → ℤ => ∏ i, (majorant (n i)^2)⁻¹) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    apply e.summable_iff.mp
    apply (summable_majorant.mul_of_nonneg ih (fun _ => by positivity) (fun _ => by positivity)).congr
    intro p
    simp [e,Fin.prod_univ_succ,Fin.consEquiv,mul_comm]

theorem profile_weight_majorant {d : ℕ} (n : Fin d → ℤ) {R : ℝ}
    (hR : 0 ≤ R) (hR' : R ≤ 6) :
    (1+∑ i, |(n i:ℝ)|)^R*(∏ i, (majorant (n i)^8)⁻¹) ≤
      ((d:ℝ)+1)^R * ∏ i, (majorant (n i)^2)⁻¹ := by
  let m := ∏ i, majorant (n i)
  have hm : 1 ≤ m := Finset.one_le_prod fun i _ => one_le_majorant (n i)
  have hm' (i : Fin d) : majorant (n i) ≤ m := by
    change majorant (n i) ≤ ∏ i, majorant (n i)
    rw [← Finset.prod_mul_prod_compl {i},Finset.prod_singleton]
    exact le_mul_of_one_le_right (zero_le_one.trans (one_le_majorant _))
      (Finset.one_le_prod fun j _ => one_le_majorant _)
  have hs : (∑ i : Fin d, |(n i:ℝ)|) ≤ (d:ℝ)*m := calc
    _ ≤ ∑ _i : Fin d, m := sum_le_sum fun i _ => (le_max_right 1 _).trans (hm' i)
    _ = _ := by simp
  have h₀ : (1+∑ i : Fin d, |(n i:ℝ)|)^R ≤ ((d:ℝ)+1)^R*m^6 := by
    calc
      _ ≤ (((d:ℝ)+1)*m)^R := Real.rpow_le_rpow (by positivity) (by linarith only [hs,hm]) hR
      _ = ((d:ℝ)+1)^R*m^R := Real.mul_rpow (by positivity) (zero_le_one.trans hm)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [← Real.rpow_natCast m 6]; exact Real.rpow_le_rpow_of_exponent_le hm hR') (by positivity)
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq ?_
  have hpow (k : ℕ) : (∏ i : Fin d, (majorant (n i)^k)⁻¹) = (m^k)⁻¹ := by
    unfold m
    rw [Finset.prod_inv_distrib,Finset.prod_pow]
  rw [hpow 8,hpow 2]
  have hpos : 0 < m := zero_lt_one.trans_le hm
  field_simp [hpos.ne']

def profileFourierConstant (d : ℕ) (R : ℝ) : ℝ :=
  ((d:ℝ)+1)^R*(∑' n : Fin d → ℤ, ∏ i, (majorant (n i)^2)⁻¹)

theorem profileFourier_weight {d : ℕ} {F : UnitAddTorus (Fin d) → ℂ} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hR' : R ≤ 6)
    (hcoeff : ∀ n, ‖mFourierCoeff F n‖ ≤ B*∏ i, (majorant (n i)^8)⁻¹) :
    (Summable fun n : Fin d → ℤ => (1+∑ i, |(n i:ℝ)|)^R*‖mFourierCoeff F n‖) ∧
      (∑' n : Fin d → ℤ, (1+∑ i, |(n i:ℝ)|)^R*‖mFourierCoeff F n‖) ≤
        profileFourierConstant d R*B := by
  let g := fun n : Fin d → ℤ => (1+∑ i, |(n i:ℝ)|)^R*‖mFourierCoeff F n‖
  let w := fun n : Fin d → ℤ => ∏ i, (majorant (n i)^2)⁻¹
  have hs := (summable_profile_majorant d).mul_left (B*((d:ℝ)+1)^R)
  have hle (n : Fin d → ℤ) : g n ≤ (B*((d:ℝ)+1)^R)*w n := calc
    _ ≤ (1+∑ i, |(n i:ℝ)|)^R*(B*∏ i, (majorant (n i)^8)⁻¹) :=
      mul_le_mul_of_nonneg_left (hcoeff n) (by positivity)
    _ = B*((1+∑ i, |(n i:ℝ)|)^R*(∏ i, (majorant (n i)^8)⁻¹)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (profile_weight_majorant n hR hR') hB).trans_eq (by
      unfold w
      ring)
  have hg := hs.of_nonneg_of_le (fun n => by dsimp [g]; positivity) hle
  refine ⟨hg,(hg.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  unfold profileFourierConstant w
  ring

end KAM.III.History.Loud
