import KAM.Supplement.WideSlope
import KAM.Supplement.ExtendLattice

/-! Both off-lattice inverses on an unchanged rotation with a finite
initial exception and a bounded delay. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_inverse_offR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) (j : ℕ)
    (hWide : 8*sp.P j < sp.Q j) (hSize : (sp.P j:ℝ) ≤ High.M (sp.Q j))
    {ρ σ c B : ℝ} {X : Strip.Seq} (hc : 0 < c) (hσ : c/(sp.P j:ℝ) ≤ σ)
    (hX : Energy ρ X B) (back : Bool) :
    let Z := Lattice.drop (sp.P j) (inverse back ω X)
    Mem (ρ-σ) Z ∧ size (ρ-σ) Z ≤ (2*Lattice.offCost c)*(sp.P j:ℝ)*B := by
  let w := slopeBandWindow sp j hWide
  have hp : w.P = sp.P j := rfl
  have hq : w.Q = sp.Q j := rfl
  have hw' : 8*(w.P:ℝ) ≤ w.Q := by rw [hp,hq]; exact_mod_cast hWide.le
  have hu₀ : sp.U 0 ≤ w.P := by
    change CF.den hw (sp.index 0) ≤ CF.den hw (sp.index j+1)
    exact den_mono hw ((sp.index_mono (Nat.zero_le j)).trans (Nat.le_succ _))
  have h := Lattice.off_inverseR (w := w) sp hw' hu₀
    (L := sp.P j) (ReadyPairs.den_pos hw _) (show (sp.P j:ℝ) ≤ High.M w.Q from hq.symm ▸ hSize)
    hc hσ hX (v := inverse back ω X) (fun k hk => ?_)
  · rw [hp] at h
    exact ⟨h.1,h.2.trans_eq (by ring)⟩
  · rw [mass_inverse back ω ρ σ X (Lattice.off_ne hk),damp]

end KAM.Supplement
