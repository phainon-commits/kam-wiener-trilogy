import KAM.III.ProfileVariationAlignment
import KAM.III.ProfileTaylor

/-! The first variation against the aligned dual profile. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem integral_product_of_square_bounds {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : (∫ x in (0:ℝ)..1, f x^2) ≤ a^2)
    (hgb : (∫ x in (0:ℝ)..1, g x^2) ≤ b^2) :
    (∫ x in (0:ℝ)..1, f x*g x) ≤ a*b := by
  have hpoint (x : ℝ) : (b*f x-a*g x)^2 =
      b^2*f x^2+a^2*g x^2-2*a*b*(f x*g x) := by ring
  have hh := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=1)
    zero_le_one (fun x _ => sq_nonneg (b*f x-a*g x))
  simp_rw [hpoint] at hh
  have h₁ : IntervalIntegrable (fun x => b^2*f x^2) volume 0 1 :=
    ((hf.pow 2).const_mul (b^2)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => a^2*g x^2) volume 0 1 :=
    ((hg.pow 2).const_mul (a^2)).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun x => 2*a*b*(f x*g x)) volume 0 1 :=
    ((hf.mul hg).const_mul (2*a*b)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hh
  have he := add_le_add (mul_le_mul_of_nonneg_left hfa (sq_nonneg b))
    (mul_le_mul_of_nonneg_left hgb (sq_nonneg a))
  apply (mul_le_mul_iff_right₀ (show 0 < 2*a*b by positivity)).mp
  nlinarith only [hh,he]

theorem offPeakL2_pos : 0 < offPeakL2 := by
  have hmono (j : ℤ) : w j ≤ mass :=
    weight_summable.le_tsum j fun k _ => weight_nonneg k
  have hs : Summable (fun j : ℤ => if j=1 then 0 else (w j)^2) :=
    (weight_summable.mul_left mass).of_nonneg_of_le
      (fun j => by split_ifs <;> positivity)
      (fun j => by
        split_ifs
        · exact mul_nonneg mass_nonneg (weight_nonneg _)
        · simpa only [pow_two] using mul_le_mul_of_nonneg_right (hmono j) (weight_nonneg j))
  have hc := hs.le_tsum 0 (fun j _ => by split_ifs <;> positivity)
  norm_num at hc
  exact Real.sqrt_pos.2 ((sq_pos_of_pos (Certificate.phase_weight_pos 0)).trans_le hc)

theorem real_first_variation {z u : ℂ} (hu : ‖u‖ = 1) (G t v : ℝ) (ht : 0 ≤ t) :
    (u*Complex.exp (((-t*v:ℝ):ℂ)*Complex.I)*conj z).re ≥
      (u*conj z).re-t*(‖z-(G:ℂ)*u‖*|v|)-‖z‖*v^2*t^2/2 := by
  let q := ((-t*v:ℝ):ℂ)*Complex.I
  let E := Complex.exp q-1-q
  have hq : ‖q‖ = t*|v| := by
    unfold q
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_neg,abs_of_nonneg ht]
  have hE : ‖E‖ ≤ t^2*v^2/2 := by
    have h := exp_linear_half (-t*v)
    convert h using 1
    ring
  have hconst : (u*q*conj ((G:ℂ)*u)).re = 0 := by
    have hunit : u*conj u = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      norm_num
    rw [map_mul,Complex.conj_ofReal]
    rw [show u*q*((G:ℂ)*conj u) = (G:ℂ)*q*(u*conj u) by ring,hunit,mul_one]
    unfold q
    simp [Complex.mul_re]
  have hl : -(t*(‖z-(G:ℂ)*u‖*|v|)) ≤ (u*q*conj z).re := by
    have he : (u*q*conj (z-(G:ℂ)*u)).re = (u*q*conj z).re := by
      rw [map_sub,mul_sub,Complex.sub_re,hconst,sub_zero]
    have hn := (abs_le.mp (Complex.abs_re_le_norm (u*q*conj (z-(G:ℂ)*u)))).1
    rw [he,norm_mul,norm_mul,hu,one_mul,hq,Complex.norm_conj] at hn
    linarith only [hn]
  have hr : -(‖z‖*v^2*t^2/2) ≤ (u*E*conj z).re := by
    have hn := (abs_le.mp (Complex.abs_re_le_norm (u*E*conj z))).1
    rw [norm_mul,norm_mul,hu,one_mul,Complex.norm_conj] at hn
    have hh := mul_le_mul_of_nonneg_right hE (norm_nonneg z)
    nlinarith only [hn,hh]
  have he : u*Complex.exp q*conj z = u*conj z+u*q*conj z+u*E*conj z := by
    unfold E
    ring
  change _ ≤ (u*Complex.exp q*conj z).re
  rw [he,Complex.add_re,Complex.add_re]
  linarith only [hl,hr]

end KAM.III.Profile
