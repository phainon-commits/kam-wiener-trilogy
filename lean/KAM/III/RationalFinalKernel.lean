import KAM.III.RationalPlanLedger
import KAM.III.RationalFirstStage

noncomputable section
namespace KAM.III
open Classical Finset KAM.I.Strip

def rationalShortLag (P ell w : ℝ) (i : Fin 8) (ν : ℕ) : Prop :=
  (ν:ℝ) ≤ P^((paperClassBounds i).2.2+max 0 (alpha-ell)-w-0.00020)

def rationalFinalChoice (P U T ell w : ℝ) (i : Fin 8) (ν : ℕ) (j : ℤ) : Prop :=
  let q := rationalLabel ν j
  ¬rationalShortLag P ell w i ν ∧ (q.den:ℝ) ≤ P^(w+0.00012) ∧
    0 < rationalLabelSize P U T q ∧
      Ledger.Domain (rationalPlanLedger P w ell (rationalLabelGroup P U T q) ν)

def rationalFinalEta (P U T ell w : ℝ) (i : Fin 8) (ν : ℕ) (j : ℤ) : ℝ :=
  if rationalFinalChoice P U T ell w i ν j then
    P^(-(rationalPlanLedger P w ell (rationalLabelGroup P U T (rationalLabel ν j)) ν).betaExp)
  else P^(-(0.27:ℝ))

theorem rational_final_eta_pos {P U T ell w : ℝ} {i : Fin 8} {ν : ℕ} {j : ℤ}
    (hP : 0 < P) : 0 < rationalFinalEta P U T ell w i ν j := by
  unfold rationalFinalEta
  split <;> positivity

theorem rational_final_eta_of_regular {P U T ell w : ℝ} {i : Fin 8} {ν : ℕ} {j : ℤ}
    (h : rationalFinalChoice P U T ell w i ν j) :
    rationalFinalEta P U T ell w i ν j =
      P^(-(rationalPlanLedger P w ell (rationalLabelGroup P U T (rationalLabel ν j)) ν).betaExp) :=
  if_pos h

def rationalFinalKernel {U : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (P ν : ℕ) (L C w T ell : ℝ) (i : Fin 8) (z : ℝ) : ℂ :=
  rationalMaskedChunk S a u v 0 Jd L P ν C w rationalCutoff
    (rationalFinalEta P U T ell w i ν) z

theorem rational_final_kernel_field {U P ν : ℕ} (S : Cells.Chunk U) {a : ℝ → ℝ}
    {u v Jd : Seq} {L C C₀ w T ell : ℝ} (i : Fin 8)
    (J : Flow.EndpointJets u v U P C₀) (hU : 0 < U)
    (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v)) (hd : Continuous (value Jd))
    (hχ : ∀ t, |rationalCutoff t| ≤ 1) :
    Cells.Field (rationalFinalKernel S a u v Jd P ν L C w T ell i) := by
  have hZ : Continuous (value (0:Seq)) := by
    rw [show value (0:Seq)=(fun _ => (0:ℝ)) from by funext x; simp [value,eval]]
    exact continuous_const
  exact rational_masked_chunk_field J S hU _ ha haB hF hv hZ hd hχ

end KAM.III
