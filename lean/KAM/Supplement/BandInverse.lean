import KAM.Supplement.BandOff

/-! Both strip inverses away from the paired-jump lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter

theorem band_inverse_off {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (j : ℕ)
    (hWide : 8*sp.P j < sp.Q j) (hSize : (sp.P j:ℝ) ≤ High.M (sp.Q j))
    {ρ σ c B : ℝ} {X : Strip.Seq} (hc : 0 < c) (hσ : c/(sp.P j:ℝ) ≤ σ)
    (hX : Energy ρ X B) (back : Bool) :
    let Z := Lattice.drop (sp.P j) (inverse back ω X)
    Mem (ρ-σ) Z ∧ size (ρ-σ) Z ≤ (2*Lattice.offCost c)*(sp.P j:ℝ)*B := by
  let w := bandWindow sp j hWide
  have hp : w.P = sp.P j := rfl
  have hq : w.Q = sp.Q j := rfl
  have hw' : 8*(w.P:ℝ) ≤ w.Q := by rw [hp,hq]; exact_mod_cast hWide.le
  have h := Lattice.off_inverse (w := w) sp hw'
    (L := sp.P j) (SparsePairs.den_pos hw _) (show (sp.P j:ℝ) ≤ High.M w.Q from hq.symm ▸ hSize)
    hc hσ hX (v := inverse back ω X) (fun k hk => ?_)
  · rw [hp] at h
    exact ⟨h.1,h.2.trans_eq (by ring)⟩
  · rw [mass_inverse back ω ρ σ X (Lattice.off_ne hk),damp]

end KAM.Supplement
