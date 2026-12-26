import KAM.III.PairLoudAverageBounds
import KAM.III.PairLoudFamilyOps

noncomputable section
namespace KAM.III.History.Loud
open Set Filter
open scoped ContDiff
universe u

theorem ProfilePower.along_small_path {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → F → G} {g : ι → E → F} {a b : ℝ}
    (hU : ∀ᶠ i in l, 1 ≤ U i) (hf : ProfilePower l U f a)
    (hg : ProfilePower l U g b) (hb : b ≤ 0) (x₀ : ι → F) :
    ProfilePower l U (fun i x => f i (x₀ i+g i x)) a := by
  intro n
  obtain ⟨A,hA,ha⟩ := (hf.translate x₀) n
  obtain ⟨B,hB,hg⟩ := (hg.weaken hU hb) n
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨n.factorial*D^n*A,by positivity,?_⟩
  filter_upwards [ha,hg] with i ha hg
  rw [Real.rpow_zero,mul_one] at hg
  have H := ha.comp hg.1 hD (fun j _ hj x => (hg.2 j hj x).trans (le_max_right _ _))
  have he : (fun x => f i (x+x₀ i)) ∘ g i = (fun x => f i (x₀ i+g i x)) := by
    funext x
    exact congrArg (f i) (add_comm _ _)
  rw [he] at H
  simpa only [mul_assoc] using H

theorem ProfilePower.comp_fixed_scalar {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : ∀ᶠ i in l, 1 ≤ U i) {g : ι → E → ℝ} {b : ℝ}
    (hg : ProfilePower l U g b) (hb : b ≤ 0) {f : ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ProfilePower l U (fun i => f ∘ g i) 0 := by
  intro n
  obtain ⟨B,hB,hg⟩ := (hg.weaken hU hb) n
  let K := Icc (-B) B
  have hK : IsCompact K := isCompact_Icc
  have hCont (j : ℕ) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hM (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    obtain ⟨z,hz,hM⟩ := hK.exists_isMaxOn (nonempty_Icc.mpr (by linarith only [hB])) (hCont j).continuousOn
    exact ⟨_,norm_nonneg _,hM⟩
  choose C hC hCd using hM
  let M := ∑ j ∈ Finset.range (n+1), C j
  have hM' : 0 ≤ M := Finset.sum_nonneg fun j _ => hC j
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨n.factorial*D^n*M,by positivity,?_⟩
  filter_upwards [hg] with i hi
  rw [Real.rpow_zero,mul_one] at hi ⊢
  have hF : ContDiff ℝ n f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hF.comp hi.1,fun j hj x => ?_⟩
  have hKx : g i x ∈ K := by
    have h := hi.2 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact abs_le.mp h
  have hDj (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ j) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ D^k := by
    have hKD : ‖iteratedFDeriv ℝ k (g i) x‖ ≤ D :=
      (hi.2 k (hk'.trans hj) x).trans (le_max_right 1 B)
    refine hKD.trans ?_
    simpa using pow_le_pow_right₀ hD hk
  have hFj (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k f (g i x)‖ ≤ M :=
    (hCd k _ hKx).trans (Finset.single_le_sum (fun j _ => hC j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hj))))
  have H := norm_iteratedFDeriv_comp_le hF hi.1 (by exact_mod_cast hj) x hFj hDj
  have hfact : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  rw [mul_right_comm _ M] at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul hfact (pow_le_pow_right₀ hD hj)
    (by positivity) (by positivity)) hM')

theorem ProfilePower.value_small {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {a : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (ha : a < 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ ε := by
  obtain ⟨B,hB,hf⟩ := hf 0
  have hh := ((tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hU).const_mul B
  rw [mul_zero] at hh
  filter_upwards [hf,hh.eventually_le_const hε] with i hi h'
  intro x
  have H := hi.2 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at H
  exact H.trans (by simpa only [Function.comp_apply,neg_neg] using h')

end KAM.III.History.Loud
