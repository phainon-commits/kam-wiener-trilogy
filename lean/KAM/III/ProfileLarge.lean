import KAM.III.ProfileArgument
import KAM.III.ProfileRate

/-! Large-budget estimates from the logarithmic phase of a dual maximizer. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip
open scoped ComplexConjugate

def logArgument (u : Seq) := imagSeq (logSeq (normalized u))

def argDecay : ℝ := (4/W)*logMoment 0.8

theorem logMoment_nonneg : 0 ≤ logMoment 0.8 :=
  tsum_nonneg (fun _ => by positivity)

theorem argDecay_nonneg : 0 ≤ argDecay :=
  mul_nonneg (div_nonneg (by norm_num) (weight_nonneg 1)) logMoment_nonneg

theorem logArgument_mem {u : Seq} (hu : ∀ j, ‖u j‖ = w j) :
    Mem 0 (logArgument u) :=
  imagSeq_mem (logSeq_mem (normalized_mem hu) (by norm_num) (by norm_num) (normalized_size hu))

theorem logArgument_real {u : Seq} (hu : ∀ j, ‖u j‖ = w j) :
    RealSeq (logArgument u) :=
  imagSeq_real (logSeq_mem (normalized_mem hu) (by norm_num) (by norm_num) (normalized_size hu))

theorem logArgument_decay {u : Seq} (hu : ∀ j, ‖u j‖ = w j) (j : ℤ) :
    |(j:ℝ)|^2*‖logArgument u j‖ ≤ argDecay :=
  imagSeq_decay argDecay_nonneg
    (logSeq_decay (normalized_mem hu) (by norm_num) (by norm_num)
      (by exact div_nonneg (by norm_num) (weight_nonneg 1))
      (normalized_size hu) (normalized_decay hu)) j

theorem aligned_logArgument {u : Seq} (hu : ∀ j, ‖u j‖ = w j)
    (hlog : ∀ x : ℝ, Complex.exp (eval (logSeq (normalized u)) x) =
      1+eval (normalized u) x)
    (x : ℝ) :
    ((u 1/(W:ℂ))*wave 1 x*Complex.exp (((eval (logArgument u) x).re:ℂ)*Complex.I))*
      conj (eval u x) = (‖eval u x‖:ℂ) := by
  let z := eval (logSeq (normalized u)) x
  let q := (u 1/(W:ℂ))*wave 1 x*Complex.exp ((z.im:ℂ)*Complex.I)
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85).trans_le peak_lower
  have hη : ‖u 1/(W:ℂ)‖ = 1 := by rw [norm_div,hu 1,Complex.norm_real,
    Real.norm_of_nonneg hW.le,← W,div_self hW.ne']
  have hq : ‖q‖ = 1 := by
    unfold q
    rw [norm_mul,norm_mul,hη]
    simp [wave_real,Complex.norm_exp]
  have hf : eval (logArgument u) x = (z.im:ℂ) :=
    imagSeq_eval (logSeq_mem (normalized_mem hu) (by norm_num) (by norm_num)
      (normalized_size hu)) x
  set c := W*Real.exp z.re
  have hc : 0 ≤ c := by exact mul_nonneg hW.le (Real.exp_pos _).le
  have huq : eval u x = (c:ℂ)*q := by
    rw [eval_normalized hu x,← hlog x]
    change u 1 * wave 1 x * Complex.exp z = _
    conv_lhs =>
      rw [← Complex.re_add_im z,Complex.exp_add,← Complex.ofReal_exp]
    unfold q
    dsimp [c]
    push_cast
    have hW' : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
    field_simp
  have hnu : ‖eval u x‖ = c := by
    rw [huq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,hq,mul_one]
  rw [hf,Complex.ofReal_re,hnu]
  change q * conj (eval u x) = (c:ℂ)
  rw [huq,map_mul,Complex.conj_ofReal,← mul_assoc,mul_comm q _,mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hq]
  norm_num

theorem large_budget_of_exp_series
    (hlog : ∀ (u : Seq), Mem 0 u → size 0 u ≤ 0.8 → ∀ x : ℝ,
      Complex.exp (eval (logSeq u) x) = 1+eval u x) :
    ∃ M ≥ 0, ∀ T ≥ 1, 0 ≤ K-C T ∧ K-C T ≤ M*asymptoticRate T := by
  obtain ⟨u,hu,hK⟩ := dual_maximum
  have hE : 0 ≤ mass*argDecay^2 := mul_nonneg mass_nonneg (sq_nonneg _)
  have hA : 0 ≤ 3*argDecay := by have := argDecay_nonneg; positivity
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85).trans_le peak_lower
  have hη : ‖u 1/(W:ℂ)‖ = 1 := by rw [norm_div,hu 1,Complex.norm_real,
    Real.norm_of_nonneg hW.le,← W,div_self hW.ne']
  let M := mass*argDecay^2+2*Real.pi*K*(3*argDecay)*(2:ℝ)^(s-1)
  have hK' : 0 ≤ K := (weight_nonneg 1).trans ((W_le_C (by norm_num : 0 ≤ (1:ℝ))).trans
    (C_le_K (by norm_num : 0 < (1:ℝ))))
  refine ⟨M,by have := Real.pi_pos; dsimp [M]; positivity,?_⟩
  intro T hT
  apply rate_from_weighted_witness hA hE _ hT
  intro D hD
  refine ⟨projectPhase D (logArgument u) (logArgument_real hu),?_,?_⟩
  · rw [hK]
    exact projection_payoff hu (logArgument_mem hu) (logArgument_real hu) hη
      (aligned_logArgument hu (hlog _ (normalized_mem hu) (normalized_size hu))) hD
      argDecay_nonneg (logArgument_decay hu)
  · exact projection_cost hD _ (logArgument_real hu) argDecay_nonneg (logArgument_decay hu)

end KAM.III.Profile

