import KAM.III.PairLoudFastBudget
import KAM.III.PairLoudFastGenuine

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud

theorem fastProfile_uniform (n : ℕ) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ {ratio b U : ℝ}, 0 < ratio → ratio < 1 → 0 < b → 0 < U →
      let η := b/(U*ratio)
      η ≤ ε → ∃ e : ℝ → ℝ,
        (∀ s, e s+fastChart ratio b U (e s)=s) ∧
        (∀ s, e (s+1)=e s+1) ∧
        IteratedBudget (n+1) (B*η) (fastChart ratio b U) ∧
        IteratedBudget n (B*η) (fun x => e x-x) ∧
        IteratedBudget n (B*η) (fun x => deriv (fastChart ratio b U) (e x)) := by
  obtain ⟨A,hA,hChart⟩ := fastChart_uniform_budget (n+1)
  obtain ⟨C,hC,hInv⟩ := inverse_iterated_budget (E:=ℝ) n
  let D := 1+C/2
  let M := n.factorial*D^n*A
  let B := max A (max (C*A) M)
  refine ⟨B,min (1/8) (1/(2*A)),hA.trans_le (le_max_left _ _),
    lt_min (by norm_num) (by positivity),?_⟩
  intro ratio b U hRat hRat₁ hb hU η hη
  let f := fastChart ratio b U
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hAη : A*η ≤ 1/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (hη.trans (min_le_right _ _))
    linarith only [H]
  have hf : IteratedBudget (n+1) (A*η) f := hChart hRat hRat₁ hb hU (hη.trans (min_le_left _ _))
  have hsmall (x : ℝ) : |deriv f x| ≤ 1/2 := by
    have h := hf.2 1 (by omega) x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Real.norm_eq_abs] at h
    exact h.trans hAη
  obtain ⟨e,he,hdeg,_,hc⟩ := smooth_inverse_of_displacement
    (fastChart_contDiff hRat hRat₁) (fastChart_periodic _ _ _) hsmall
  let s : ℝ → ℝ := fun x => e x-x
  have he' (x : ℝ) : inverseShift (1:ℝ) s x=e x := by unfold inverseShift s; simp
  have hs (x : ℝ) : s x = -f (inverseShift (1:ℝ) s x) := by
    rw [he']
    change e x-x = -f (e x)
    linarith only [he x]
  have hf' : IteratedBudget n (A*η) f := ⟨hf.1.of_le (by exact_mod_cast Nat.le_succ n),
    fun j hj x => hf.2 j (hj.trans (Nat.le_succ n)) x⟩
  have hc₀ : ContDiff ℝ n e := hc.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))
  have hc' : ContDiff ℝ n s := hc₀.sub contDiff_id
  have hS := hInv 1 f s (A*η) hf' hc' (by simpa using hAη) hs
  have hDir := hf.direction (1:ℝ)
  have hDer : IteratedBudget n (A*η) (deriv f) := by simpa only [norm_one,mul_one,fderiv_apply_one_eq_deriv] using hDir
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hC]
  have hcomp : IteratedBudget n (M*η) (deriv f ∘ e) := by
    have hBd (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) (x : ℝ) :
        ‖iteratedFDeriv ℝ j e x‖ ≤ D := by
      rw [← funext he']
      refine (hS.shift_positive 1 j hj₁ hj₂ x).trans ?_
      dsimp [D]
      norm_num only [abs_one,mul_one]
      linarith only [mul_le_mul_of_nonneg_left hAη (zero_le_one.trans hC)]
    exact (show IteratedBudget n (n.factorial*D^n*(A*η)) (deriv f ∘ e) from
      hDer.comp hc₀ hD hBd).mono (le_of_eq (by dsimp [M]; ring))
  refine ⟨e,he,hdeg,hf.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hη₀.le),?_,?_⟩
  · apply hS.mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left (C*A) M).trans (le_max_right A _)) hη₀.le
  · exact hcomp.mono (mul_le_mul_of_nonneg_right ((le_max_right (C*A) M).trans
      (le_max_right A _)) hη₀.le)

end KAM.III.History.LoudPhase
