import KAM.III.PairLoudMaskPower
import KAM.III.PairLoudVariableEven

noncomputable section
namespace KAM.III.History.Loud
open Filter

theorem ProfilePower.coord {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {a : ℝ} {f : ι → ℝ → ℝ} (hf : ProfilePower l U f a)
    {d : ℕ} (k : Fin d) : ProfilePower l U (fun i (x : Fin d → ℝ) => f i (x k)) a := by
  intro n
  obtain ⟨C,hC,h⟩ := hf n
  exact ⟨C,hC,h.mono (fun _ hi => hi.coord k)⟩

theorem ProfilePower.scalar_vector {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ι → F} {f : ι → E → ℝ} {a b : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i) (hf : ProfilePower l U f a)
    (hv : ScalarPower l U (fun i => ‖v i‖) b) :
    ProfilePower l U (fun i x => f i x • v i) (a+b) := by
  intro n
  obtain ⟨C,hC,h⟩ := hf n
  obtain ⟨K,hK,hv⟩ := hv
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  filter_upwards [hU,h,hv] with i hu hi hk
  have hk' := (le_abs_self _).trans hk
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (v i)
  have hL : ‖L‖ ≤ ‖v i‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun x => by simp [L,norm_smul,mul_comm])
  have H := hi.linear L
  change IteratedBudget n _ (fun x => f i x • v i) at H
  apply H.mono
  rw [Real.rpow_add hu]
  exact (mul_le_mul (hL.trans hk') le_rfl hi.nonneg (by positivity)).trans_eq (by ring)

theorem ScalarPower.weaken {ι : Type*} {l : Filter ι} {U f : ι → ℝ} {a b : ℝ}
    (hU : ∀ᶠ i in l, 1 ≤ U i) (hf : ScalarPower l U f a) (hab : a ≤ b) :
    ScalarPower l U f b := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(h.and hU).mono fun i hi => hi.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi.2 hab) hC)⟩

theorem finite_vector_power {ι : Type*} {l : Filter ι} {U : ι → ℝ}
    {d : ℕ} {v : ι → Fin d → ℝ} {a : ℝ}
    (hv : ∀ k, ScalarPower l U (fun i => v i k) a) :
    ScalarPower l U (fun i => ‖v i‖) a := by
  classical
  choose C hC h using hv
  refine ⟨Finset.univ.sum C,Finset.sum_nonneg (fun k _ => hC k),?_⟩
  have hAll : ∀ᶠ i in l, ∀ k, |v i k| ≤ C k*(U i)^a := Filter.eventually_all.mpr h
  filter_upwards [hAll] with i hi
  rw [abs_of_nonneg (norm_nonneg _),Finset.sum_mul]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun k _ =>
    (abs_nonneg _).trans (hi k)))).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact (hi k).trans (Finset.single_le_sum (fun j _ => (abs_nonneg _).trans (hi j)) (Finset.mem_univ k))

end KAM.III.History.Loud
