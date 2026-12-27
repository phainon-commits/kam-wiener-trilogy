import KAM.Supplement.BandCenterError
import KAM.Supplement.BandFirst

/-! The complete second inversion with separate bounds for earlier
off-lattice errors and the Fourier tails of the slow multipliers. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_supported_inverse (ω : ℝ) (back : Bool) (u : Strip.Seq) {i : ℤ}
    (hi : u i = 0) : inverse back ω u i = 0 := by
  cases back <;> simp [inverse,solvePlus,solveMinus,Coeff.invertOffZero,hi]

theorem band_second_response {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    {P d : ℕ} (hP : 0 < P) {ρ ρ' σ J T : ℝ} (hρ : 0 < ρ'-σ) (hρ' : ρ' ≤ ρ)
    (hσ : 0 < σ) (h1 : ρ' ≤ 1) (hc : SingleCost ω σ J)
    {u b F : Strip.Seq} (hb : Mem ρ b) (hb2 : size ρ b ≤ 2) (hb0 : 1/2 ≤ ‖b 0‖)
    (hA : Mem ρ (Newton.slope u)) (hA2 : size ρ (Newton.slope u) ≤ 2)
    (hLate : Mem ρ' (solveMinus ω (conv (Newton.slope u) F)-
      solveMinus ω (bandRetained P d (conv (Newton.slope u) F))))
    (hRet : Mem ρ' (solveMinus ω (bandRetained P d (conv (Newton.slope u) F))))
    (hOff : Mem (ρ'-σ) (Lattice.drop P (solvePlus ω
      (conv b (solveMinus ω (bandRetained P d (conv (Newton.slope u) F)))))))
    (hOffB : size (ρ'-σ) (Lattice.drop P (solvePlus ω
       (conv b (solveMinus ω (bandRetained P d (conv (Newton.slope u) F)))))) ≤ T) :
    let A := Newton.slope u
    let X := conv A F
    let Xr := bandRetained P d X
    let zR := solveMinus ω Xr
    let zE := solveMinus ω X-zR
    let wR := (b 0) • flat ω Xr
    let E := JacobiResponse ω u b F-conv A wR
    Mem (ρ'-σ) E ∧ size (ρ'-σ) E ≤
      6*(T+5*J*(Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' zR)+10*J*size ρ' zE)+
        2*(Real.exp (-2*Real.pi*(ρ-(ρ'-σ))*P)*size ρ A*size (ρ'-σ) wR) := by
  let A := Newton.slope u
  let X := conv A F
  let Xr := bandRetained P d X
  let z := solveMinus ω X
  let zR := solveMinus ω Xr
  let zE := z-zR
  let wR := (b 0) • flat ω Xr
  let w := solvePlus ω (adjusted b z)
  let V := solvePlus ω (adjusted b zR)-wR
  let E := Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' zR
  have hρ0 : 0 ≤ ρ' := by linarith
  have hzR0 : zR 0 = 0 := inverse_zero true ω _
  have hXrLat (i : ℤ) (hi : ¬(P:ℤ) ∣ i) : Xr i=0 := by
    simp only [Xr,bandRetained,bandCut,Lattice.keep,Set.indicator_of_notMem
      (show i ∉ Lattice.multiples P from hi),ite_self]
  have hzRLat (i : ℤ) (hi : ¬(P:ℤ) ∣ i) : zR i=0 := band_supported_inverse ω true Xr (hXrLat i hi)
  have hwR0 : wR 0 = 0 := by simp only [wR,Pi.smul_apply,flat,inverse_zero,smul_zero]
  have hwRLat (i : ℤ) (hi : ¬(P:ℤ) ∣ i) : wR i=0 := by
    have h := band_supported_inverse ω false zR (hzRLat i hi)
    change (b 0) • inverse false ω zR i = 0
    rw [h,smul_zero]
  have hwRmem : Mem (ρ'-σ) wR :=
    (((hRet.solve_plus hσ reg.tau reg.gamma reg.dio).1).scale (b 0)).1
  have hMain : Mem (ρ'-σ) V ∧ size (ρ'-σ) V ≤ T+5*J*E :=
    band_adjusted_retained reg hP hρ hρ' hσ h1 hc hb hb2 hb0 hRet hzR0 hzRLat hOff hOffB
  have hb' := hb.restrict hρ'
  have hAdj := band_adjusted_bound hρ0 hb'.1 (hb'.2.trans hb2) hb0 hLate
  have hAdjS : SupBound ρ' (10*size ρ' zE) (adjusted b zE) := fun _ hx =>
    (hAdj.1.eval_bound hx.le).trans hAdj.2
  have hInv := (hAdj.1.solve_plus hσ reg.tau reg.gamma reg.dio).1
  have hInvB := (hc (by linarith) h1 hAdj.1 hAdjS).1
  have he : w-wR = V+solvePlus ω (adjusted b zE) := by
    have h := adjusted_add hb'.1 hRet hLate hρ0
    rw [show zR+zE=z by dsimp [zE]; abel] at h
    change adjusted b z = adjusted b zR+adjusted b zE at h
    have hAdd : solvePlus ω (adjusted b zR+adjusted b zE) =
        solvePlus ω (adjusted b zR)+solvePlus ω (adjusted b zE) :=
      map_add (Coeff.invertOffZero (symbol ω)) _ _
    change solvePlus ω (adjusted b z)-wR =
      solvePlus ω (adjusted b zR)-wR+solvePlus ω (adjusted b zE)
    rw [h,hAdd]
    abel
  have hw := hMain.1.add hInv
  have hwB : size (ρ'-σ) (w-wR) ≤ T+5*J*E+10*J*size ρ' zE := by
    rw [he]
    exact hw.2.trans ((add_le_add hMain.2 hInvB).trans_eq (by ring))
  have hYE : Mem (ρ'-σ) (w-wR) := he.symm ▸ hw.1
  have hY := band_centered_error hP hρ.le (by linarith) hA hA2 hwRmem hwR0 hwRLat hYE
  refine ⟨hY.1,hY.2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hwB (by norm_num)) le_rfl

end KAM.Supplement
