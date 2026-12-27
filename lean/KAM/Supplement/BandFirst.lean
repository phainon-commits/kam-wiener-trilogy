import KAM.Supplement.BandSource

/-! Split the first inverse into a retained polynomial, the off-lattice
part, and the discarded lattice rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

def bandRetained (P d : ℕ) (f : Strip.Seq) : Strip.Seq := bandCut (d*P) (Lattice.keep P f)

theorem band_lattice_split (P d : ℕ) (f : Strip.Seq) :
    f-bandRetained P d f = Lattice.drop P f+bandLateLattice P d f := by
  funext i
  by_cases hi : (P:ℤ) ∣ i <;> by_cases hb : i.natAbs ≤ d*P <;>
    simp [bandRetained,bandCut,Lattice.keep,Lattice.drop,Lattice.multiples,Lattice.off,
      Set.indicator,bandLateLattice,hi,hb,show d*P < i.natAbs ↔ ¬i.natAbs ≤ d*P from lt_iff_not_ge]

theorem band_minus_drop (P : ℕ) (ω : ℝ) (z : Strip.Seq) :
    solveMinus ω (Lattice.drop P z) = Lattice.drop P (solveMinus ω z) := by
  funext i
  by_cases hi : i ∈ Lattice.off P
  · simp only [solveMinus,solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,Pi.neg_apply,
      Lattice.drop,Set.indicator_of_mem hi]
  · simp only [solveMinus,solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,Pi.neg_apply,
      Lattice.drop,Set.indicator_of_notMem hi,mul_zero,neg_zero]

theorem band_retained_first {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (P d : ℕ) {ρ σ J T : ℝ} {f : Strip.Seq} (hσ : 0 < σ) (hρ : σ < ρ) (hρ1 : ρ ≤ 1)
    (hCost : SingleCost ω σ J) (hLate : Mem ρ (bandLateLattice P d f))
    (hOff : Mem (ρ-σ) (Lattice.drop P (solveMinus ω f)))
    (hOffB : size (ρ-σ) (Lattice.drop P (solveMinus ω f)) ≤ T) :
    let Z := solveMinus ω f-solveMinus ω (bandRetained P d f)
    Mem (ρ-σ) Z ∧ size (ρ-σ) Z ≤ T+J*size ρ (bandLateLattice P d f) := by
  have hS : SupBound ρ (size ρ (bandLateLattice P d f)) (bandLateLattice P d f) :=
    fun _ hz => hLate.eval_bound hz.le
  have hLateB := (hCost hρ hρ1 hLate hS).2
  have hLateMem := (hLate.solve_minus hσ reg.tau reg.gamma reg.dio).1
  have he : solveMinus ω f-solveMinus ω (bandRetained P d f) =
      Lattice.drop P (solveMinus ω f)+solveMinus ω (bandLateLattice P d f) := by
    rw [← band_minus_drop]
    have h := congrArg (solveMinus ω) (band_lattice_split P d f)
    simp only [solveMinus,solvePlus,map_sub,map_add] at h ⊢
    linear_combination h
  have h := hOff.add hLateMem
  rw [he]
  exact ⟨h.1,h.2.trans (add_le_add hOffB hLateB)⟩

end KAM.Supplement
