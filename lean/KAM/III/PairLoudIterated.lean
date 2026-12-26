import KAM.III.PairLoudInverseDeriv

noncomputable section
namespace KAM.III.History.Loud

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem BoundedJets.of_iterated {f : E → F} {n : ℕ} {B : ℝ}
    (hf : ContDiff ℝ n f) (h : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    BoundedJets n B f := by
  induction n generalizing f B with
  | zero =>
    intro x
    simpa only [norm_iteratedFDeriv_zero] using h 0 le_rfl x
  | succ n ih =>
    refine ⟨fun x => by simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _) x,
      hf.differentiable (by norm_num),?_⟩
    intro d
    let g := fderiv ℝ f
    let L := ContinuousLinearMap.apply ℝ F d
    have hg : ContDiff ℝ n g := hf.fderiv_right (by rw [Nat.cast_succ])
    have hL : ‖L‖ ≤ ‖d‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun H => by
      rw [ContinuousLinearMap.apply_apply,mul_comm]
      exact H.le_opNorm _)
    apply ih (L.contDiff.comp hg)
    intro i hi x
    change ‖iteratedFDeriv ℝ i (L ∘ g) x‖ ≤ B*‖d‖
    rw [L.iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hi)]
    have hh := L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ i g x)
    refine hh.trans ?_
    have H : ‖iteratedFDeriv ℝ i g x‖ ≤ B := by
      dsimp [g]
      rw [norm_iteratedFDeriv_fderiv]
      exact h (i+1) (Nat.succ_le_succ hi) x
    exact (mul_le_mul hL H (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem iterated_periodic_add {f : E → F} {v : E} (h : ∀ x, f (x+v)=f x) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n f (x+v)=iteratedFDeriv ℝ n f x := by
  rw [← iteratedFDeriv_comp_add_right]
  rw [show (fun y => f (y+v))=f from funext h]

end

end KAM.III.History.Loud
