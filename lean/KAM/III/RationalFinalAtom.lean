import KAM.III.RationalFinalUnique
import KAM.III.RationalTransportWeight

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set

def rationalFinalAtom {P U ν : ℕ} (I : Cells.Arc U) (a : ℝ → ℝ)
    (u v Jd : Seq) (L w T ell : ℝ) (i : Fin 8) (z : ℝ) (j n : ℤ) : ℂ :=
  let s := Cells.shift P U ν j
  rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z *
    rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n s z

theorem rational_final_atom_norm {P U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ}
    {u v Jd : Seq} {L w T ell : ℝ} (i : Fin 8) (z : ℝ) (j n : ℤ)
    (hU : 0 < (U:ℝ)) (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1) :
    ‖rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n‖ ≤ 1/(U:ℝ) := by
  unfold rationalFinalAtom
  dsimp only
  rw [rational_kernel_weighted_wave,norm_mul,show ∀ x, ‖signedWave x‖=1 from fun x => wave_real x 1,mul_one]
  exact rationalKernelWeight_norm I hU ha hχ _ _ _ _

theorem rational_final_atom_support {P U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ}
    {u v Jd : Seq} {L w T ell : ℝ} (i : Fin 8) (z : ℝ) (j n : ℤ)
    (hP : 1 ≤ (P:ℝ)) (h : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n ≠ 0) :
    let s := Cells.shift P U ν j
    z/(U:ℝ)∈I.overlap s ∧
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z| ≤
        2*(P:ℝ)^(-(0.27:ℝ)) := by
  let s := Cells.shift P U ν j
  have hM : rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z ≠ 0 :=
    fun he => h (by simp only [rationalFinalAtom,s,he,zero_mul])
  refine ⟨?_,rational_final_support hP hM⟩
  by_contra hf
  exact h (by simp only [rationalFinalAtom,rationalNearKernel,if_neg hf,mul_zero])

theorem rational_final_atom_unique {P U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ}
    {u v Jd : Seq} {C L w T ell : ℝ} (J : Flow.EndpointJets u v U P C)
    (i : Fin 8) (z : ℝ) (n : ℤ) (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ)) (hν : 0 < ν)
    (hT : 0 < T) (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hGap : 4*(P:ℝ)^(-(0.19:ℝ)) < (((U:ℝ)/(ν:ℝ))*(T/(4*C)))/(P:ℝ))
    (hArc : (∀ x ∈ Icc I.left I.right, T/C ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc I.left I.right, Flow.liftJet v 2 x ≤ -(T/C)))
    {j k : ℤ}
    (hj : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n ≠ 0)
    (hk : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z k n ≠ 0) :
    j=k := by
  have h₁ := rational_final_atom_support I i z j n hP hj
  have h₂ := rational_final_atom_support I i z k n hP hk
  have H : (P:ℝ)^(-(0.27:ℝ)) ≤ (P:ℝ)^(-(0.19:ℝ)) := pow_order hP (by norm_num)
  exact rational_final_kernel_unique J I n (zero_lt_one.trans_le hP) hU hν hT
    hDom (by linarith only [H,hGap]) hArc h₁.1 h₂.1 h₁.2 h₂.2

end KAM.III
