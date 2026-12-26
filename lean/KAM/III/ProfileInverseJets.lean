import KAM.III.ProfileSawDifference
import KAM.III.PairLoudInverse
import KAM.III.PairLoudInverseBudget

/-! Reuse of the physical inverse-profile estimates for the realization ramp. -/
noncomputable section
namespace KAM.III.Profile
open Set Filter KAM.III.History.Loud KAM.III.History.LoudPhase
open scoped Topology ContDiff

theorem real_comp_jet_bound {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : ℝ) {A B : ℝ}
    (ha : ∀ m ≤ n, |iteratedDeriv m f (g x)| ≤ A)
    (hb : ∀ m, 1 ≤ m → m ≤ n → |iteratedDeriv m g x| ≤ B^m) :
    |iteratedDeriv n (f ∘ g) x| ≤ (n.factorial:ℝ)*A*B^n := by
  simp only [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at ha hb ⊢
  exact norm_iteratedFDeriv_comp_le (contDiff_infty.mp hf n) (contDiff_infty.mp hg n)
    (by exact_mod_cast (le_rfl : n≤n)) x (fun i hi => ha i hi) hb

theorem bounded_inverse_lift_jets (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Function.RightInverse g (fun x => x+f x) →
      (∀ n ≤ N, ∀ x, |iteratedDeriv n f x| ≤ 1/2) →
      ∀ n, 1 ≤ n → n ≤ N → ∀ x, |iteratedDeriv n g x| ≤ B^n := by
  obtain ⟨C,hC,hInv⟩ := inverse_iterated_budget (E:=ℝ) N
  let B := 1+C/2
  have hB : 1 ≤ B := by unfold B; linarith
  refine ⟨B,hB,?_⟩
  intro f g hf hg he hjet j hj hj' x
  let s (x : ℝ) := g x-x
  have hs : ContDiff ℝ N s := (contDiff_infty.mp hg N).sub contDiff_id
  have hb : IteratedBudget N (1/2) f := ⟨contDiff_infty.mp hf N,fun j hj x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact hjet j hj x⟩
  have hShift : inverseShift (1:ℝ) s=g := by
    funext x
    unfold inverseShift s
    simp only [smul_eq_mul,mul_one]
    ring
  have hrec (x : ℝ) : s x = -f (inverseShift (1:ℝ) s x) := by
    rw [hShift]
    have H : g x+f (g x)=x := he x
    change g x-x = -f (g x)
    linarith only [H]
  have H := (hInv (1:ℝ) f s (1/2) hb hs (by norm_num) hrec).shift_positive
    (1:ℝ) j hj hj' x
  rw [hShift,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,norm_one,mul_one] at H
  exact H.trans ((show 1+C*(1/2:ℝ)=B by unfold B; ring).le.trans (le_self_pow₀ hB (by omega)))

end KAM.III.Profile
