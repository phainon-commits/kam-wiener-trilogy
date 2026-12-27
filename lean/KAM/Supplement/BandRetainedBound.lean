import KAM.Supplement.BandSecond
import KAM.I.WavePacket

/-! A retained lattice polynomial has at most `2*d+1` rows, regardless
of the physical denominator or the support cardinality of the force. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_retained_mass {P d : ℕ} (hP : 0 < P) {ρ B : ℝ} {X : Strip.Seq}
    (hX : Energy ρ X B) (hB : 0 ≤ B) :
    Mem ρ (bandRetained P d X) ∧ size ρ (bandRetained P d X) ≤ 2*(2*(d:ℝ)+1)*B := by
  let f := bandRetained P d X
  let E := Wiener.indices d
  let g (j : ℤ) : ℝ := if j ∈ E then 2*B else 0
  have hOff (i : ℤ) (hi : ¬(P:ℤ) ∣ i) : mass ρ f i = 0 := by
    simp [f,mass,bandRetained,bandCut,Lattice.keep,Lattice.multiples,Set.indicator,hi]
  have hg : Summable g := summable_of_ne_finset_zero (s := E) fun j hj => if_neg hj
  have hg₀ (j : ℤ) : 0 ≤ g j := by
    dsimp only [g]
    split <;> positivity
  have hrow (j : ℤ) : mass ρ f ((P:ℤ)*j) ≤ g j := by
    rw [mass]
    by_cases hj : j ∈ E
    · have hj' : ((P:ℤ)*j).natAbs ≤ d*P := by
        rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm]
        exact Nat.mul_le_mul_right P ((Wiener.mem_indices _ _).mp hj)
      change _ ≤ (if j∈E then 2*B else 0)
      rw [if_pos hj,show f ((P:ℤ)*j) = X ((P:ℤ)*j) from by
        simp [f,bandRetained,bandCut,hj',Lattice.keep,Lattice.multiples,Set.indicator]]
      exact hX.point _
    · have hj' : ¬((P:ℤ)*j).natAbs ≤ d*P := by
        rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm]
        exact not_le_of_gt (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge fun h =>
          hj ((Wiener.mem_indices _ _).mpr h)) hP)
      simp [g,hj,f,bandRetained,bandCut,hj']
  have h := Profile.sum_dilated_majorant hP (mass_nonneg ρ f) hOff hg hg₀ hrow
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [tsum_eq_sum (s := E) fun j hj => if_neg hj]
  rw [Finset.sum_congr rfl (fun j hj => if_pos hj),Finset.sum_const,nsmul_eq_mul]
  have hCard : E.card = 2*d+1 := by dsimp [E,Wiener.indices]; rw [Int.card_Icc]; omega
  rw [hCard]
  push_cast
  ring

theorem band_inverse_cost {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    {ρ σ J : ℝ} {f : Strip.Seq} (hσ : 0 < σ) (hρ : σ < ρ) (hρ₁ : ρ ≤ 1)
    (hc : SingleCost ω σ J) (hf : Mem ρ f) (back : Bool) :
    Mem (ρ-σ) (inverse back ω f) ∧ size (ρ-σ) (inverse back ω f) ≤ J*size ρ f := by
  have hs : SupBound ρ (size ρ f) f := fun _ hz => hf.eval_bound hz.le
  cases back
  · exact ⟨(hf.solve_plus hσ reg.tau reg.gamma reg.dio).1,(hc hρ hρ₁ hf hs).1⟩
  · exact ⟨(hf.solve_minus hσ reg.tau reg.gamma reg.dio).1,(hc hρ hρ₁ hf hs).2⟩

end KAM.Supplement
