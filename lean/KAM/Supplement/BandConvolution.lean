import KAM.Supplement.BandTransfer
import KAM.III.ProfileTransitionConvolution
import KAM.III.ProfilePhaseEval

/-! Full convolution on the sampled progression when the background rows
have a simultaneous summable mass estimate. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile

theorem band_full_convolution (p : Phase) (f : ℝ → ℂ) (P Q : ℤ)
    (hf : Continuous f) (hmag : ∀ x, ‖f x‖ ≤ 1) {Z M : ℝ} (hZ : 0 ≤ Z)
    (hBp : ∀ b, B b p ≤ Z) (hm : ∀ V : Finset ℤ, ∑ j ∈ V, ‖unitCoeff f (Q+j*P)‖ ≤ M) :
    (∑' j : ℤ, w j*‖unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) (Q+j*P)‖) ≤ M*Z := by
  let a j := ‖unitCoeff f (Q+j*P)‖
  let F l := unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) (Q+l*P)
  let g l b := w l * (‖unitCoeff (phaseExp p) (l-b)‖*a b)
  have ha : Summable a := summable_of_sum_le (fun _ => norm_nonneg _) hm
  have haM : (∑' j, a j) ≤ M := ha.tsum_le_of_sum_le hm
  have hGa (l b : ℤ) : 0 ≤ g l b := mul_nonneg (weight_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hGb (l b : ℤ) : g l b ≤ w l*a b := by
    have h := coeff_bound (fun x => (phaseExp_norm p x).le) (l-b)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h) (weight_nonneg _)
  have hG : Summable (Function.uncurry g) := (weight_summable.mul_of_nonneg ha weight_nonneg
    (fun _ => norm_nonneg _)).of_nonneg_of_le (fun i => hGa i.1 i.2) (fun i => hGb i.1 i.2)
  have hGs (l : ℤ) : Summable (g l) := (ha.mul_left (w l)).of_nonneg_of_le (hGa l) (hGb l)
  have hRow (l : ℤ) : w l*‖F l‖ ≤ ∑' b : ℤ, g l b := by
    let b (n : ℤ) : ℂ := unitCoeff (phaseExp p) n * unitCoeff f (Q+(l-n)*P)
    have hb := ((phaseExp_fourier_mem p).abs_summable le_rfl).of_nonneg_of_le
      (fun n => norm_nonneg (b n)) (fun n => by
        rw [show ‖b n‖ = _ from norm_mul _ _]
        exact mul_le_of_le_one_right (norm_nonneg _) (coeff_bound hmag _))
    have h := profile_progression_convolution p f hf hmag P (Q+l*P)
    simp_rw [show ∀ n : ℤ, Q+l*P-n*P = Q+(l-n)*P by intro n; ring] at h
    change F l = ∑' n, b n at h
    rw [h]
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hb) (weight_nonneg _)).trans_eq ?_
    rw [← tsum_mul_left]
    let e : ℤ ≃ ℤ := ⟨fun n => l-n, fun n => l-n,
      fun n => sub_sub_cancel _ _, fun n => sub_sub_cancel _ _⟩
    rw [← e.tsum_eq (g l)]
    apply tsum_congr
    intro n
    dsimp [b,g,a,e]
    rw [sub_sub_cancel,norm_mul]
  have hGsum := ((summable_prod_of_nonneg (fun i => hGa i.1 i.2)).mp hG).2
  have hS : Summable (fun l => w l*‖F l‖) := hGsum.of_nonneg_of_le
    (fun l => mul_nonneg (weight_nonneg _) (norm_nonneg _)) hRow
  change (∑' l, w l*‖F l‖) ≤ _
  refine (hS.tsum_le_tsum hRow hGsum).trans ?_
  rw [← hG.tsum_comm]
  have hEq (b : ℤ) : (∑' l, g l b) = B b p*a b := by
    simp only [g,← mul_assoc,tsum_mul_right,B]
  simp_rw [hEq]
  have he (b : ℤ) : B b p*a b ≤ Z*a b := mul_le_mul_of_nonneg_right (hBp b) (norm_nonneg _)
  have hs := (ha.mul_left Z).of_nonneg_of_le (fun b => mul_nonneg (B_nonneg _ _) (norm_nonneg _)) he
  calc
    _ ≤ ∑' b, Z*a b := hs.tsum_le_tsum he (ha.mul_left Z)
    _ = Z*(∑' b, a b) := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_left haM hZ).trans_eq (mul_comm _ _)

theorem band_phase_displacement_mem (P M : ℕ) (L : ℝ) (p : Phase) (hp : degree M p) :
    Mem 0 (phaseDisplacement P L p) := by
  unfold Mem
  apply summable_of_ne_finset_zero (s := Wiener.indices (P*M))
  intro i hi
  rw [Strip.mass,phaseDisplacement_support P L p hp i (lt_of_not_ge fun h => hi ((Wiener.mem_indices _ _).mpr h)),
    norm_zero,mul_zero]

theorem band_phase_displacement_carrier {P M L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (p : Phase) (hp : degree M p) {u : Strip.Seq} (hu : Mem 0 u) (x : ℝ) :
    let v := phaseDisplacement P L p
    let U := u+v
    eval (carrier (L:ℤ) U) x = phaseExp p ((P:ℝ)*x) * eval (carrier (L:ℤ) u) x := by
  let v := phaseDisplacement P L p
  have hv : Mem 0 v := band_phase_displacement_mem P M L p hp
  have hsum := (hu.add hv).1
  have he : eval v x = ((p.val ((P:ℝ)*x)/(2*Real.pi*L):ℝ):ℂ) := by
    rw [← (phaseDisplacement_real P L p).eval_real x,eval_phase_displacement hP L p hp]
  dsimp only
  rw [eval_carrier hsum _ (by simp),eval_carrier hu _ (by simp),Newton.lift,
    hu.eval_add hv (by simp),← add_assoc,wave_translate,he]
  have hphase : wave (L:ℤ) ((p.val ((P:ℝ)*x)/(2*Real.pi*L):ℝ):ℂ) = phaseExp p ((P:ℝ)*x) := by
    unfold wave mode phaseExp
    congr 1
    push_cast
    have h₁ : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hphase,mul_comm]
  rfl

end KAM.Supplement
