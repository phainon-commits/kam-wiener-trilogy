import KAM.III.PairQuietDivisor
import KAM.III.PairQuietPoisson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

theorem lattice_residue {ω : ℝ} (u : CF.Pair ω) {n : ℤ}
    (hn : |(n:ℝ)| ≤ (u.Q:ℝ)/2) :
    residue ω (n*(u.q:ℤ)) = (n:ℝ)*((u.q:ℝ)*ω-u.p) := by
  have hΔ : |(u.q:ℝ)*ω-u.p| = u.x := by
    have h := congrArg abs u.left
    have he : |(u.ε:ℝ)|=1 := by exact_mod_cast u.sign
    rwa [abs_mul,he,one_mul,abs_of_pos u.xp] at h
  have hm : |(n:ℝ)*((u.q:ℝ)*ω-u.p)| < 1/2 := by
    rw [abs_mul,hΔ]
    have hx : u.x<1/(u.Q:ℝ) := by rw [lt_div_iff₀ u.Qpos,mul_comm]; exact u.x_upper
    apply (mul_le_mul_of_nonneg_right hn u.xp.le).trans_lt
    exact (mul_lt_mul_of_pos_left hx (div_pos u.Qpos (by norm_num))).trans_eq
      (by field_simp [u.Qpos.ne'])
  have hh : round (((n*(u.q:ℤ):ℤ):ℝ)*ω) = n*u.p := by
    apply round_eq_iff.2
    change ((n*u.p:ℤ):ℝ)-1/2 ≤ _ ∧ _ < ((n*u.p:ℤ):ℝ)+1/2
    push_cast
    obtain ⟨ha,hb⟩ := abs_lt.mp hm
    constructor <;> nlinarith only [ha,hb]
  unfold residue
  rw [hh]
  push_cast
  ring

theorem inverse_exp_multiplier {x : ℝ} (hx : x ≠ 0) (hsmall : 2*Real.pi*|x| ≤ 1) :
    ‖(Complex.I*↑(2*Real.pi*x))/(Complex.exp (Complex.I*↑(2*Real.pi*x))-1)-1‖
      ≤ Real.pi^2 * |x| := by
  let z : ℂ := Complex.I*↑(2*Real.pi*x)
  have hz : ‖z‖ = 2*Real.pi*|x| := by
    simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have hres : residue x 1 = x := by
    have hh : |x| < (1:ℝ)/2 := by nlinarith only [hsmall,Real.pi_gt_three,abs_nonneg x]
    have hr : round x = 0 := by
      rw [round_eq_iff]
      simp only [Set.mem_Ico, Int.cast_zero]
      obtain ⟨ha,hb⟩ := abs_lt.mp hh
      constructor <;> linarith
    simp [residue,hr]
  have hc : 4*|x| ≤ ‖Complex.exp z-1‖ := by
    have he := chord_lower x 1
    rwa [chord,symbol_residue,err,hres] at he
  have hn : 0 < ‖Complex.exp z-1‖ :=
    (mul_pos (by norm_num) (abs_pos.mpr hx)).trans_le hc
  change ‖z/(Complex.exp z-1)-1‖ ≤ _
  rw [div_sub_one (norm_pos_iff.mp hn),norm_div,div_le_iff₀ hn]
  have hh := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 from hz ▸ hsmall)
  rw [hz] at hh
  calc
    ‖z-(Complex.exp z-1)‖ = ‖Complex.exp z-1-z‖ := norm_sub_rev _ _
    _ ≤ (2*Real.pi*|x|)^2 := hh
    _ = Real.pi^2*|x| *(4*|x|) := by ring
    _ ≤ Real.pi^2*|x| *‖Complex.exp z-1‖ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem lattice_forward_multiplier {ω : ℝ} (u : CF.Pair ω) {n : ℤ} (hn : n ≠ 0)
    (hB : |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hsmall : 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1) :
    ‖mode n / symbol ω (n*(u.q:ℤ)) - (((u.q:ℝ)*ω-u.p : ℝ):ℂ)⁻¹‖
      ≤ Real.pi^2 * |(n:ℝ)| := by
  let δ : ℝ := (u.q:ℝ)*ω-u.p
  have hδ : δ ≠ 0 := by
    have he : |δ| = u.x := by
      have h := congrArg abs u.left
      have he : |(u.ε:ℝ)|=1 := by exact_mod_cast u.sign
      simpa only [abs_mul,he,one_mul,abs_of_pos u.xp] using h
    exact abs_pos.mp (he ▸ u.xp)
  have hδc : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ
  have hδn : (n:ℝ)*δ ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hδ
  have he := inverse_exp_multiplier hδn hsmall
  have hs : symbol ω (n*(u.q:ℤ)) = Complex.exp (Complex.I*↑(2*Real.pi*((n:ℝ)*δ)))-1 := by
    rw [symbol_residue,lattice_residue u hB]
  have hz :
      Complex.I*↑(2*Real.pi*((n:ℝ)*δ)) = (δ:ℂ)*mode n := by
    unfold mode
    push_cast
    ring
  have hform : (δ:ℂ)*mode n/symbol ω (n*(u.q:ℤ))-1 =
      (δ:ℂ)*(mode n/symbol ω (n*(u.q:ℤ))-(δ:ℂ)⁻¹) := by
    rw [mul_sub,mul_inv_cancel₀ hδc,mul_div_assoc]
  rw [← hs,hz,hform,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul] at he
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hδ)
  exact he.trans_eq (by ring)

theorem lattice_backward_multiplier {ω : ℝ} (u : CF.Pair ω) {n : ℤ} (hn : n ≠ 0)
    (hB : |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hsmall : 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1) :
    ‖mode n / (1-wave (n*(u.q:ℤ)) (-ω:ℝ)) - (((u.q:ℝ)*ω-u.p : ℝ):ℂ)⁻¹‖
      ≤ Real.pi^2 * |(n:ℝ)| := by
  have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
  have hb' : |((-n:ℤ):ℝ)| ≤ (u.Q:ℝ)/2 := by simpa using hB
  have hs' : 2*Real.pi*|((-n:ℤ):ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1 := by
    simpa only [Int.cast_neg,neg_mul,abs_neg] using hsmall
  have h := lattice_forward_multiplier u hn' hb' hs'
  have hm : mode (-n) = -mode n := by simp [mode,mul_neg]
  have hw : symbol ω (-n*(u.q:ℤ)) = -(1-wave (n*(u.q:ℤ)) (-ω:ℝ)) := by
    rw [symbol,neg_mul,Complex.ofReal_neg,show wave (-(n*(u.q:ℤ))) (ω:ℂ) =
      wave (n*(u.q:ℤ)) (-(ω:ℂ)) from by simp [wave,mode,mul_neg]]
    ring
  simpa only [hm,hw,neg_div_neg_eq,Int.cast_neg,abs_neg] using h

theorem multiplier_sum {m : ℤ → ℂ} {a : Seq} (S : Finset ℤ) {U : ℕ} {d : ℂ} {K : ℝ}
    (h : ∀ n ∈ S, ‖m n-d‖ ≤ K*|(n:ℝ)|) (x : ℝ) :
    ‖(∑ n ∈ S, wave (n*(U:ℤ)) x*m n*a n) -
      d*(∑ n ∈ S, wave (n*(U:ℤ)) x*a n)‖^2 ≤
      (∑ n ∈ S, (K*|(n:ℝ)|)^2)*(∑ n ∈ S, ‖a n‖^2) := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  have e (n : ℤ) : wave (n*(U:ℤ)) x*m n*a n-d*(wave (n*(U:ℤ)) x*a n) =
      wave (n*(U:ℤ)) x*(m n-d)*a n := by ring
  simp_rw [e]
  have h₀ := norm_sum_le S (fun n => wave (n*(U:ℤ)) x*(m n-d)*a n)
  simp only [norm_mul,wave_real,one_mul] at h₀
  have h₁ := h₀.trans (Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (h n hn) (norm_nonneg _)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end KAM.III.History