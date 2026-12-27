import KAM.Supplement.VarFinal
import KAM.Supplement.VarOne
import KAM.III.PaperGolden

/-! Attainment, strict improvement and the limiting constants. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

/-- Both variational limits and strict monotonicity at every finite sparsity budget. -/
theorem variational_chain :
    W = History.phi^4 ∧ Zd 0 = W ∧ Monotone Zd ∧ Tendsto Zd atTop (𝓝 Profile.K) ∧
    (∀ s : ℕ, ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = Zsharp s) ∧
    Zsharp 0 = W ∧ Zsharp 1 = Zd 1 ∧ StrictMono Zsharp ∧
    Tendsto Zsharp atTop (𝓝 Profile.K) :=
  ⟨W_eq_phi,Zd_zero,Zd_mono,Zd_tendsto_K,Zsharp_attained,Zsharp_zero,Zsharp_one_eq_Zd_one,
    Zsharp_strictMono,Zsharp_tendsto_K⟩

theorem Zsharp_lt_K (s : ℕ) : Zsharp s < Profile.K :=
  (Zsharp_strictMono (Nat.lt_succ_self s)).trans_le (Zsharp_le_K _)

theorem W_lt_Zd_one : W < Zd 1 := by
  rw [← Zsharp_zero,← Zsharp_one_eq_Zd_one]
  exact Zsharp_strictMono Nat.zero_lt_one

/-- An optimizer with a positive budget uses the entire budget. -/
theorem Zsharp_uses_budget {s : ℕ} {b : ℤ} {p : Phase} (he : B b p = Zsharp s)
    {v : ℕ} (hv : sparse v p) : s ≤ v := by
  by_contra! h
  have hb : B b p ≤ Zsharp v := by
    exact le_csSup (Zsharp_candidates_bdd v) ⟨b,p,hv,rfl⟩
  exact (Zsharp_strictMono h).not_ge (he ▸ hb)

end KAM.Supplement
