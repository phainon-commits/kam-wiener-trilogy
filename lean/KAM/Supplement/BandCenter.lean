import KAM.Supplement.BandLatticeMix
import KAM.Supplement.JetColumn

/-! The second inverse on a retained lattice source. The compatibility
scalar and outer centering gain the high Fourier tail of the multipliers. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_lattice_mean {P : ℕ} (hP : 0 < P) {ρ ρ' : ℝ}
    (hρ : 0 ≤ ρ') (hρ' : ρ' ≤ ρ) {b z : Strip.Seq}
    (hb : Mem ρ b) (hz : Mem ρ' z) (hz0 : z 0 = 0)
    (hzLat : ∀ i : ℤ, ¬(P:ℤ) ∣ i → z i=0) :
    ‖conv b z 0‖ ≤ Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' z := by
  have ht := band_keep_product_error hP hρ hρ' hb hz hzLat
  have h := ht.1.mean_bound
  rw [Pi.sub_apply,Lattice.keep,Set.indicator_of_mem (show 0 ∈ Lattice.multiples P from dvd_zero _),
    Pi.smul_apply,hz0,smul_zero,sub_zero] at h
  exact h.trans ht.2

theorem band_plus_drop (P : ℕ) (ω : ℝ) (z : Strip.Seq) :
    solvePlus ω (Lattice.drop P z) = Lattice.drop P (solvePlus ω z) := by
  funext i
  by_cases hi : i ∈ Lattice.off P
  · simp only [solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,Lattice.drop,Set.indicator_of_mem hi]
  · simp only [solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,Lattice.drop,Set.indicator_of_notMem hi,mul_zero]

theorem band_adjusted_retained {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    {P : ℕ} (hP : 0 < P) {ρ ρ' σ J T : ℝ} (hρ : 0 < ρ'-σ) (hρ' : ρ' ≤ ρ)
    (hσ : 0 < σ) (h1 : ρ' ≤ 1) (hc : SingleCost ω σ J)
    {b z : Strip.Seq} (hb : Mem ρ b) (hb2 : size ρ b ≤ 2) (hb0 : 1/2 ≤ ‖b 0‖)
    (hz : Mem ρ' z) (hz0 : z 0 = 0) (hzLat : ∀ i : ℤ, ¬(P:ℤ) ∣ i → z i=0)
    (hoff : Mem (ρ'-σ) (Lattice.drop P (solvePlus ω (conv b z))))
    (hoffB : size (ρ'-σ) (Lattice.drop P (solvePlus ω (conv b z))) ≤ T) :
    let E := solvePlus ω (adjusted b z)-(b 0) • solvePlus ω z
    Mem (ρ'-σ) E ∧ size (ρ'-σ) E ≤
      T+5*J*(Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' z) := by
  let B := Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' z
  let a := -(conv b z) 0 / b 0
  let U := Lattice.keep P (conv b z)-(b 0) • z
  let V := U+a • b
  have hρ0 : 0 ≤ ρ' := (sub_nonneg.mp hρ.le).trans' hσ.le
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_pos _).le (size_nonneg _ _)) (size_nonneg _ _)
  have hU := band_keep_product_error hP hρ0 hρ' hb hz hzLat
  have ha : ‖a‖ ≤ 2*B := by
    have h := band_lattice_mean hP hρ0 hρ' hb hz hz0 hzLat
    have hb₀' : 0 < ‖b 0‖ := by linarith
    rw [show a = _ from rfl,norm_div,norm_neg,div_le_iff₀ hb₀']
    have hmul := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 2*B by positivity)
    linarith
  have hb' := hb.restrict hρ'
  have hab := hb'.1.scale a
  have hV := hU.1.add hab.1
  have hVB : size ρ' V ≤ 5*B := by
    have habB := mul_le_mul ha (hb'.2.trans hb2) (size_nonneg _ _) (by positivity : 0 ≤ 2*B)
    rw [hab.2] at hV
    exact hV.2.trans (by linarith [hU.2,habB])
  have he : solvePlus ω (adjusted b z)-(b 0) • solvePlus ω z =
      Lattice.drop P (solvePlus ω (conv b z)) + solvePlus ω V := by
    rw [← band_plus_drop]
    simp only [solvePlus,← map_smul,← map_sub,← map_add]
    congr 1
    change conv b z+a • b-(b 0) • z = Lattice.drop P (conv b z)+
      (Lattice.keep P (conv b z)-(b 0) • z+a • b)
    calc
      _ = (Lattice.keep P (conv b z)+Lattice.drop P (conv b z))+a • b-(b 0) • z := by
        rw [Lattice.split]
      _ = _ := by abel
  have hVBsup : SupBound ρ' (5*B) V := fun _ h => (hV.1.eval_bound h.le).trans hVB
  have hI := (hc (by linarith) h1 hV.1 hVBsup).1
  have hIM := (hV.1.solve_plus hσ reg.tau reg.gamma reg.dio).1
  have h := hoff.add hIM
  rw [he]
  exact ⟨h.1,(h.2.trans (add_le_add hoffB hI)).trans_eq (by ring)⟩

end KAM.Supplement
