import KAM.II.TransferTheorem
import KAM.II.TransferLargest

/-! The sharp residue budget and the two physical columns determining
the normalized complex transfer. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer

def residueMass (P : ℕ) (F : Strip.Seq) (b : ℤ) :=
  ∑' i : ℤ, if i % (P:ℤ) = b % (P:ℤ) then ‖F i‖ else 0

def residueSup (P : ℕ) (F : Strip.Seq) := ⨆ b : ℤ, residueMass P F b

theorem residue_sup {P : ℕ} {F : Strip.Seq} {M : ℝ} (hm : ResidueBound P F M) :
    ResidueBound P F (residueSup P F) ∧ residueSup P F ≤ M := by
  have hv : BddAbove (Set.range (residueMass P F)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨b,rfl⟩
    exact hm b
  exact ⟨fun b => le_ciSup hv b,ciSup_le hm⟩

open scoped ComplexConjugate

theorem shiftTerm_formula (ω : ℝ) (B : Strip.Seq) (i : ℤ) :
    shiftTerm ω B 0 i = -((↑(chord ω i ^ 2):ℂ)⁻¹)*B i := by
  by_cases hi : i = 0
  · subst i
    simp [shiftTerm,chord,symbol]
  have hc : symbol (-ω) i = conj (symbol ω i) := by
    simp only [symbol,wave,map_sub,map_one,← Complex.exp_conj,map_mul,mode,Complex.ofReal_neg,
      Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]
  have hv : (↑(chord ω i ^ 2):ℂ) = symbol ω i * symbol (-ω) i := by
    rw [chord,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hc]
  change solvePlus ω (fun k => solveMinus ω B (k-0)) i = _
  simp only [solveMinus,solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,
    Pi.neg_apply,sub_zero,if_neg hi,hv,mul_inv_rev]
  ring

def actualComplex (ω r s : ℝ) (f : X) (L : ℕ) : Strip.Seq :=
  Jet.unpack s (column ω r s f (cosine L 1 norm_one)) -
    Complex.I • Jet.unpack s (column ω r s f (cosine L Complex.I Complex.norm_I))

end Transfer

open Transfer
variable {N : ℕ}

theorem Window.transfer_special (w : Window ω N) (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) {t : ℝ} (hr : w.InRange (r-s) L)
    (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (ht' : t ≤ threshold τ γ C r s)
    (hp : proj N f = f) :
    let u := axis ω r s f
    let F := carrier (L:ℤ) u
    let M := residueSup w.P F
    ResidueBound w.P F M ∧
    M ≤ largestFactor τ γ r s * (1 + Real.sqrt (t*L*w.curvature r)/w.P) ∧
    ∃ b : Strip.Seq, Mem ((1/64:ℝ)/L) b ∧ conv (jacobi ω u) b = unit ∧
      1/2 ≤ ‖b 0‖ ∧
      actualComplex ω r s f L = (↑((L:ℝ)^(-r)):ℂ) • response ω L u b ∧
      Approximation ω r s w.P w.Q L u (response ω L u b) M
        (slopeCost τ γ C r s * t) (mainCost s) (errorCost γ r s)
        (lowerCost s Window.residueConstant) ∧
      Bounds ω r s f L (gain (r-s) w.P w.Q L) (projectedMass w.P L F) M
        ((L:ℝ)/w.Q) (slopeCost τ γ C r s * t) (factor γ r s) := by
  obtain ⟨hm,hm'⟩ := residue_sup (largest a h hr hf ht hp)
  obtain ⟨b,hb,ha,hn,h₁,h₂⟩ := w.transfer_full a h hr hf ht ht' hp hm
  refine ⟨hm,hm',b,hb,ha,hn,?_,h₁,h₂⟩
  have he : proj L f = f :=
    (congrArg (proj L) hp.symm).trans ((proj_embed hr.high.le f).trans hp)
  have hv := polar_actual a h (Nat.zero_lt_of_lt hr.high) (hf.trans ht) he hb ha hn
  funext i
  exact (hv.recover i).1.symm

end KAM.II
