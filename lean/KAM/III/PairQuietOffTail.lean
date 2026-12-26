import KAM.III.PairQuietCut
import KAM.III.PairQuietPhaseTransfer

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Flow

def inverseEquation (b : Bool) (ω : ℝ) (u : Seq) :=
  if b then u-translate (-ω) u else Flow.edge ω u

theorem solve_inverseEquation (b : Bool) (ω : ℝ) (hw : Irrational ω) (u : Seq) {i : ℤ}
    (hi : i ≠ 0) : inverse b ω (inverseEquation b ω u) i=u i := by
  cases b
  · have h : symbol ω i ≠ 0 := norm_pos_iff.mp (chord_pos hw hi)
    simp only [inverse,inverseEquation,Bool.false_eq_true,if_false,solvePlus,Coeff.invertOffZero,
      Coeff.diagonal_apply,if_neg hi,Lattice.edge_mul]
    exact inv_mul_cancel_left₀ h _
  · have h : symbol (-ω) i ≠ 0 :=
      norm_pos_iff.mp (by rw [symbol_flip]; exact chord_pos hw hi)
    simp only [inverse,inverseEquation,if_true,solveMinus,Pi.neg_apply,solvePlus,
      Coeff.invertOffZero,Coeff.diagonal_apply,if_neg hi,Pi.sub_apply,translate]
    rw [← one_sub_mul,show (1:ℂ)-wave i (-ω:ℝ) = -symbol (-ω) i by simp [symbol]]
    rw [neg_mul,mul_neg,neg_neg,inv_mul_cancel_left₀ h]

theorem off_inverse_with_tail {ω ρ R p A B X G : ℝ}
    (hw : Irrational ω) (u : CF.Pair ω) (hp : 1 ≤ p)
    (hJ : (⌊p^(0.711:ℝ)⌋₊:ℝ) ≤ (u.Q:ℝ)/2) (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2)
    (hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^G ≤ weight R i)
    {f v : Seq} (hf : Energy ρ f A) (hdf : Energy ρ (D f) B)
    (hv : Mem (ρ+R) v) (hX : size (ρ+R) v ≤ X)
    (b : Bool) (he : inverseEquation b ω v=f) :
    Mem ρ (Lattice.drop u.q v) ∧ size ρ (Lattice.drop u.q v) ≤
      (16*(2*Real.pi)*Real.sqrt bucketEnergy)*((u.q:ℝ)*A+B/(2*Real.pi)) + p^(-G)*X := by
  let J := ⌊p^(0.711:ℝ)⌋₊
  let S : Set ℤ := {i | J < i.natAbs}
  let l := (retainedOff u.q J).indicator (inverse b ω f)
  let h := (Lattice.off u.q).indicator (S.indicator v)
  have hc := inverse_retained_off u hJ hQ hf hdf b
  have hd := high_cut_tail hp hg hv
  have hh : l+h = Lattice.drop u.q v := by
    funext i
    by_cases hi : (u.q:ℤ) ∣ i <;> by_cases hj : J < i.natAbs
    · have : i ∉ retainedOff u.q J := fun he => he.1 hi
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem this]
    · have : i ∉ retainedOff u.q J := fun he => he.1 hi
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem this]
    · have : i ∉ retainedOff u.q J := fun he => hj.not_ge he.2
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem this,S,hj]
    · have hi₀ : i ≠ 0 := fun h => hi (h.symm ▸ dvd_zero _)
      have hR : i ∈ retainedOff u.q J := ⟨hi,le_of_not_gt hj⟩
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_mem hR,S,hj,
        ← he,solve_inverseEquation b ω hw v hi₀]
  have ht := restrict_set hd.1 (Lattice.off u.q)
  rw [← hh]
  exact ⟨(hc.1.add ht.1).1,(hc.1.add ht.1).2.trans
    (add_le_add hc.2 (ht.2.trans (hd.2.trans (mul_le_mul_of_nonneg_left hX (by positivity)))))⟩

end KAM.III.History
