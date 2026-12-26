import KAM.III.PairLoudRemainderBudget
import KAM.III.PairLoudFastBound
import KAM.III.PairLoudCoordinateDeriv

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter Finset
open scoped Topology

def expFirstQuotient (v : ℝ) := 1+v/2*expSecondQuotient v

theorem expFirstQuotient_exact (v : ℝ) : v*expFirstQuotient v=Real.exp v-1 := by
  by_cases hv : v=0
  · simp [hv]
  · unfold expFirstQuotient
    rw [expSecondQuotient_formula hv]
    field_simp
    ring

def normalizedFastDerivative (z : (ℝ×ℝ)×ℝ) : ℝ :=
  (1-z.1.1)*z.2*expFirstQuotient (z.1.2*z.2)*
    boundedRecip (z.1.1*(Real.exp (z.1.2*z.2)-1))

theorem normalizedFastDerivative_smooth (n : ℕ) : ContDiff ℝ n normalizedFastDerivative := by
  have hExp : ContDiff ℝ n expSecondQuotient := by
    rw [← funext expMoment_zero]
    exact (expMoment_smooth 0).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))
  have hExp' : ContDiff ℝ n expFirstQuotient :=
    contDiff_const.add ((contDiff_id.div_const _).mul hExp)
  unfold normalizedFastDerivative
  have hη : ContDiff ℝ n (fun z : (ℝ×ℝ)×ℝ => z.1.2*z.2) := by fun_prop
  have hRatio : ContDiff ℝ n (fun z : (ℝ×ℝ)×ℝ => z.1.1) := by fun_prop
  exact (((contDiff_const.sub hRatio).mul contDiff_snd).mul (hExp'.comp hη)).mul
    ((boundedRecip_contDiff n).comp (hRatio.mul ((Real.contDiff_exp.comp hη).sub contDiff_const)))

theorem fastDerivative_local_scaled {ratio b U : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) {s : ℝ}
    (h : |ratio*(Real.exp (b/(U*ratio)*s)-1)| ≤ 1/2) :
    deriv (fastDisplacement ratio b U) s =
      (b/(U*ratio))*normalizedFastDerivative ((ratio,b/(U*ratio)),s) := by
  rw [(fastDisplacement_deriv hRat hRat₁ hb hU).deriv]
  unfold normalizedFastDerivative fastArg
  dsimp only
  rw [boundedRecip_eq h]
  have he : b/ratio*(s/U)=b/(U*ratio)*s := by field_simp
  rw [he,← expFirstQuotient_exact (b/(U*ratio)*s)]
  ring

theorem fastDerivative_uniform_local (n : ℕ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {ratio b U : ℝ}, 0 < ratio → ratio < 1 → 0 < b → 0 < U →
      b/(U*ratio) ≤ 1/8 → ∀ j ≤ n, ∀ s ∈ Icc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ j (fastDisplacement ratio b U) s‖ ≤ C*(b/(U*ratio)) := by
  let D : ((ℝ×ℝ)×ℝ) → ℝ := fun z => ∑ j ∈ range (n+1),
    ‖iteratedFDeriv ℝ j normalizedFastDerivative z‖
  let K : Set ((ℝ×ℝ)×ℝ) := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1
  have hD : Continuous D := continuous_finsetSum _ fun j hj =>
    ((normalizedFastDerivative_smooth n).continuous_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))).norm
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max 2 B,le_max_left _ _,?_⟩
  intro ratio b U hRat hRat₁ hb hU hη j hj s hs
  let η := b/(U*ratio)
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 := hη.trans (by norm_num)
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact (fastDisplacement_bound hRat hRat₁ hb hU hη' hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hη₀.le)
  | succ j =>
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ']
    have hden : |ratio*(Real.exp (η*s)-1)| < 1/2 := by
      have hs' : |η*s| ≤ 1/8 := by
        rw [abs_of_nonneg (mul_nonneg hη₀.le hs.1)]
        exact (mul_le_of_le_one_right hη₀.le hs.2).trans hη
      rw [abs_mul,abs_of_pos hRat]
      have he := Real.abs_exp_sub_one_le (hs'.trans (by norm_num))
      nlinarith only [mul_le_of_le_one_left (abs_nonneg (Real.exp (η*s)-1)) hRat₁.le,he,hs']
    have hdenC : Continuous (fun y => |ratio*(Real.exp (η*y)-1)|) := by fun_prop
    have hloc : deriv (fastDisplacement ratio b U) =ᶠ[𝓝 s]
        (fun x => η*normalizedFastDerivative ((ratio,η),x)) := by
      filter_upwards [(hdenC.continuousAt (x:=s)).eventually (gt_mem_nhds hden)] with x hx
      exact fastDerivative_local_scaled hRat hRat₁ hb hU hx.le
    have hF := (hloc.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,hF,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul_field,
      norm_mul,Real.norm_eq_abs η,abs_of_pos hη₀,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    apply mul_le_mul_of_nonneg_left _ hη₀.le |>.trans_eq (mul_comm _ _)
    have hK : ((ratio,η),s) ∈ K := ⟨⟨⟨hRat.le,hRat₁.le⟩,⟨hη₀.le,hη'⟩⟩,hs⟩
    refine (iterated_slice_bound (normalizedFastDerivative_smooth n) (by omega) (ratio,η) s).trans ?_
    calc
      _ ≤ D ((ratio,η),s) := single_le_sum (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le (by omega)))
      _ = ‖D ((ratio,η),s)‖ := (Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).symm
      _ ≤ B := hB _ hK
      _ ≤ _ := le_max_right _ _

end KAM.III.History.LoudPhase
