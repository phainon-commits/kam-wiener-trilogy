import KAM.Supplement.BandRetainedBound
import KAM.Supplement.BandRetainedPhase
import KAM.Supplement.BandSourceEnergy
import KAM.Supplement.BandInverse

/-! Two inversions after splitting a physical column at the actual
paired-jump lattice. The retained displacement includes the slow slope. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

theorem band_response_bound_exact {ω γ C : ℝ}
    (reg : Shell.Regime ω 2 γ C r) (P S U d : ℕ) (hP : 0 < P)
    (hS : 0 < S) {g R : X} (hR : proj S R=R) (hU : proj U R=R)
    {ρ c σ J K t B : ℝ} (hc : 0 < c) (hσ : σ=c/(P:ℝ))
    (hSep : 8*σ < ρ) (hρ : ρ ≤ 1) (hρS : 8*σ ≤ 1/(S:ℝ))
    (hInverse : ∀ {a M : ℝ} {X : Strip.Seq}, Energy a X M → ∀ back : Bool,
      let Z := Lattice.drop P (inverse back ω X)
      Mem (a-σ) Z ∧ size (a-σ) Z ≤ (2*Lattice.offCost c)*(P:ℝ)*M)
    (hCost : SingleCost ω σ J) (hJ : 0 ≤ J) (hK : 0 ≤ K) (ht : 0 < t)
    (hB₀ : 0 ≤ B)
    (hmargin : (U:ℝ) ≤ (1-(K+1)*t)*((d+1:ℕ):ℝ)*(P:ℝ))
    (hu : let u := axis ω r 0 g; Solution ω ρ (Jet.unpack r g) u)
    (hdd : let u := axis ω r 0 g; Mem ρ (D (D u)))
    (hB : size ρ (D (D (axis ω r 0 g))) ≤ B)
    (hD : size ρ (D (axis ω r 0 g)) ≤ K*t)
    {b : Strip.Seq} (hb : Mem ρ b) (hb₂ : size ρ b ≤ 2)
    (hb₀ : 1/2 ≤ ‖b 0‖) (hbi : conv (jacobi ω (axis ω r 0 g)) b = unit)
    {L : ℕ} (hL : 0 < L) :
    let u := axis ω r 0 g
    let Y := compose (Jet.unpack r R) u
    let X := conv (Newton.slope u) Y
    let M := size (2/(S:ℝ)) (Jet.unpack r R)
    let W := 4*(2*(d:ℝ)+1)*M
    let V := (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
      (M*(B*Real.exp (8*Real.pi*(4*c)*U/P)/(2*Real.pi*t^2*P)))
    let E := Real.exp (-2*Real.pi*(ρ-3*σ)*P)
    ∃ p : Profile.Phase, degree d p ∧
      Profile.phaseDisplacement P L p = (b 0) • flat ω (bandRetained P d X) ∧
      (∀ i : ℤ, ‖p.seq i‖ ≤ (2*Real.pi*L)*(2*J^2*W)) ∧
      (let Z := JacobiResponse ω u b Y-conv (Newton.slope u) (Profile.phaseDisplacement P L p)
       Mem (2*σ) Z ∧ size (2*σ) Z ≤
         6*(4*Lattice.offCost c*P*J*W+10*J^2*E*W+
           10*J*(4*Lattice.offCost c*P*M+J*V))+8*J^2*E*W) := by
  let u := axis ω r 0 g
  let F := Jet.unpack r R
  let Y := compose F u
  let A := Newton.slope u
  let X := conv A Y
  let Xr := bandRetained P d X
  let zR := solveMinus ω Xr
  let wR := (b 0) • flat ω Xr
  let M := size (2/(S:ℝ)) F
  let W := 4*(2*(d:ℝ)+1)*M
  let V := (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
    (M*(B*Real.exp (8*Real.pi*(4*c)*U/P)/(2*Real.pi*t^2*P)))
  let E := Real.exp (-2*Real.pi*(ρ-3*σ)*P)
  have hσ₀ : 0 < σ := hσ.symm ▸ (div_pos hc (Nat.cast_pos.mpr hP))
  have hρ₀ : 0 < ρ := by linarith
  have h4 : 4*σ-σ=3*σ := by ring
  have h3 : 3*σ-σ=2*σ := by ring
  have hur : RealSeq u := (Jet.unpack_real _ _).2
  have hAr : RealSeq A := unit_real.plus hur.differentiated
  have hA := mem_slope hu.deriv
  have hA₂ := slope_size hu.deriv hu.small
  have hbr : RealSeq b := (real_jacobi hur ω).inverted hρ₀.le
    ((hA.product (hA.translate_bound ω).1 hρ₀.le).1) hb hbi
  have hYr : RealSeq Y := (Jet.unpack_real _ _).2.composed hur hρ₀.le hu.mem
    ((force_of_proj r hR).1 _)
  have hXr : RealSeq X := hAr.times hYr
  have hEnergy := band_source_energy (shrink_solution hu (by linarith : 4*σ ≤ ρ)) hur
    (by linarith : 0 < 4*σ) hS (by linarith only [hρS] : 2*(4*σ) ≤ 1/(S:ℝ)) hR
  have hXEnergy : Energy (4*σ) X (2*M) := hEnergy.2
  have hSup := Jet.proj_support r U R
  rw [hU] at hSup
  have hLate : Mem (4*σ) (bandLateLattice P d X) ∧ size (4*σ) (bandLateLattice P d X) ≤ V := by
    have h := band_late_source hu hur hdd hP hSup
      (show 0 < 4*c by positivity)
      (by rw [show 2*(4*c)/(P:ℝ)=8*σ from by rw [hσ]; ring]; exact hSep)
      ht hK hB₀ hB hD hmargin
    have hM : size 0 F ≤ M := (((force_of_proj r hR).1 (2/(S:ℝ))).restrict
      (by positivity)).2
    dsimp only at h
    rw [mul_div_assoc (4:ℝ) c _,← hσ] at h
    have hsum : 0≤Profile.forceSeriesMass := tsum_nonneg fun _ => by positivity
    exact ⟨h.1,h.2.trans (by dsimp [V]; gcongr)⟩
  have hOff := hInverse hXEnergy true
  dsimp only at hOff
  have hFirst := band_retained_first reg P d hσ₀ (by linarith : σ < 4*σ)
    (by linarith : 4*σ≤1) hCost hLate.1 hOff.1 hOff.2
  dsimp only at hFirst
  rw [h4] at hFirst
  have hRet := band_retained_mass (d := d) hP hXEnergy
    (show 0 ≤ 2*M from mul_nonneg (by norm_num) (size_nonneg _ _))
  have hRetB : size (4*σ) Xr ≤ W := hRet.2.trans_eq (by dsimp [W]; ring)
  have hZ := band_inverse_cost reg hσ₀ (by linarith : σ<4*σ)
    (by linarith : 4*σ≤1) hCost hRet.1 true
  rw [h4] at hZ
  have hZB : size (3*σ) zR ≤ J*W := hZ.2.trans (mul_le_mul_of_nonneg_left hRetB hJ)
  have hW := band_inverse_cost reg hσ₀ (by linarith : σ<3*σ)
    (by linarith : 3*σ≤1) hCost hZ.1 false
  rw [h3] at hW
  have hwB := hW.1.scale (b 0)
  have hwR : Mem (2*σ) wR ∧ size (2*σ) wR ≤ 2*J^2*W := by
    refine ⟨hwB.1,hwB.2.trans_le ?_⟩
    have hh := hW.2.trans (mul_le_mul_of_nonneg_left hZB hJ)
    exact (mul_le_mul (hb.mean_bound.trans hb₂) hh (size_nonneg _ _) (by norm_num)).trans_eq (by ring)
  have hzProd := (hb.restrict (by linarith : 3*σ≤ρ)).1.product hZ.1 (by positivity)
  have hzProdB := hzProd.2.trans
    (mul_le_mul (((hb.restrict (by linarith : 3*σ≤ρ)).2).trans hb₂) hZB
      (size_nonneg _ _) (by norm_num))
  have hzEnergy : Energy (3*σ) (conv b zR) (2*(J*W)) :=
    ⟨(size_nonneg _ _).trans hzProdB, fun A =>
      (hzProd.1.energy.2 A).trans (by gcongr; exact size_nonneg _ _)⟩
  have hOff₂ := hInverse hzEnergy false
  dsimp only at hOff₂
  rw [h3] at hOff₂
  have hSecond := band_second_response reg hP (T := (2*Lattice.offCost c)*P*(2*(J*W)))
    (by linarith : 0<3*σ-σ)
    (by linarith : 3*σ≤ρ) hσ₀ (by linarith : 3*σ≤1) hCost hb hb₂ hb₀
    hA hA₂ hFirst.1 hZ.1
    (by
      rw [h3]
      change Mem (2*σ) (Lattice.drop P (inverse false ω (conv b zR)))
      exact hOff₂.1)
    (by
      rw [h3]
      change size (2*σ) (Lattice.drop P (inverse false ω (conv b zR))) ≤ _
      exact hOff₂.2)
  obtain ⟨p,hpd,hpe⟩ := band_retained_phase (ω := ω) hP (Nat.cast_pos.mpr hL) hXr hbr
  change Profile.phaseDisplacement P L p=wR at hpe
  refine ⟨p,hpd,hpe,?_,?_⟩
  · intro i
    have h : ‖wR (i*(P:ℤ))‖ ≤ size 0 wR := by
      simpa only [mass,weight_real,one_mul] using
        ((hwR.1.restrict (by positivity : 0≤2*σ)).1).coeff (i*(P:ℤ))
    rw [← hpe,Profile.phaseDisplacement_row hP,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    rw [hpe] at h
    exact ((div_le_iff₀ (by positivity : 0<2*Real.pi*(L:ℝ))).mp
      (h.trans (((hwR.1.restrict (by positivity : 0≤2*σ)).2).trans hwR.2))).trans_eq (by ring)
  · dsimp only at hSecond ⊢
    rw [h3] at hSecond
    rw [hpe]
    refine ⟨hSecond.1,hSecond.2.trans ?_⟩
    have hZEB := hFirst.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLate.2 hJ))
    have hExp : Real.exp (-2*Real.pi*(ρ-2*σ)*P) ≤ E := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (by linarith : ρ-3*σ ≤ ρ-2*σ)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ)≤0) Real.pi_pos.le)) (Nat.cast_nonneg P)
    have hFirstErr : size (3*σ) (solveMinus ω X-zR) ≤ 4*Lattice.offCost c*P*M+J*V :=
      hZEB.trans_eq (by ring)
    have hE₁ : Real.exp (-2*Real.pi*(ρ-3*σ)*P)*size ρ b*size (3*σ) zR ≤ E*2*(J*W) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb₂ (show 0≤E by positivity)) hZB
        (size_nonneg _ _) (by positivity)
    have hE₂ : Real.exp (-2*Real.pi*(ρ-2*σ)*P)*size ρ A*size (2*σ) wR ≤ E*2*(2*J^2*W) := by
      exact mul_le_mul (mul_le_mul hExp hA₂ (size_nonneg _ _) (by positivity)) hwR.2
        (size_nonneg _ _) (by positivity)
    calc
      _ ≤ 6*((2*Lattice.offCost c)*P*(2*(J*W))+5*J*(E*2*(J*W))+
           10*J*(4*Lattice.offCost c*P*M+J*V))+2*(E*2*(2*J^2*W)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE₁ (by positivity)))
            (mul_le_mul_of_nonneg_left hFirstErr (by positivity))) (by norm_num))
          (mul_le_mul_of_nonneg_left hE₂ (by norm_num))
      _ = _ := by ring

theorem band_response_bound {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j S U d : ℕ)
    (hWide : 8*sp.P j < sp.Q j) (hSize : (sp.P j:ℝ) ≤ High.M (sp.Q j))
    (hS : 0 < S) {g R : X} (hR : proj S R=R) (hU : proj U R=R)
    {ρ c σ J K t B : ℝ} (hc : 0 < c) (hσ : σ=c/(sp.P j:ℝ))
    (hSep : 8*σ < ρ) (hρ : ρ ≤ 1) (hρS : 8*σ ≤ 1/(S:ℝ))
    (hCost : SingleCost ω σ J) (hJ : 0 ≤ J) (hK : 0 ≤ K) (ht : 0 < t)
    (hB₀ : 0 ≤ B)
    (hmargin : (U:ℝ) ≤ (1-(K+1)*t)*((d+1:ℕ):ℝ)*(sp.P j:ℝ))
    (hu : let u := axis ω r 0 g; Solution ω ρ (Jet.unpack r g) u)
    (hdd : let u := axis ω r 0 g; Mem ρ (D (D u)))
    (hB : size ρ (D (D (axis ω r 0 g))) ≤ B)
    (hD : size ρ (D (axis ω r 0 g)) ≤ K*t)
    {b : Strip.Seq} (hb : Mem ρ b) (hb₂ : size ρ b ≤ 2)
    (hb₀ : 1/2 ≤ ‖b 0‖) (hbi : conv (jacobi ω (axis ω r 0 g)) b = unit)
    {L : ℕ} (hL : 0 < L) :
    let P := sp.P j
    let u := axis ω r 0 g
    let Y := compose (Jet.unpack r R) u
    let M := size (2/(S:ℝ)) (Jet.unpack r R)
    let W := 4*(2*(d:ℝ)+1)*M
    let V := (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
      (M*(B*Real.exp (8*Real.pi*(4*c)*U/P)/(2*Real.pi*t^2*P)))
    let E := Real.exp (-2*Real.pi*(ρ-3*σ)*P)
    ∃ p : Profile.Phase, degree d p ∧
      (∀ i : ℤ, ‖p.seq i‖ ≤ (2*Real.pi*L)*(2*J^2*W)) ∧
      (let Z := JacobiResponse ω u b Y-conv (Newton.slope u) (Profile.phaseDisplacement P L p)
       Mem (2*σ) Z ∧ size (2*σ) Z ≤
         6*(4*Lattice.offCost c*P*J*W+10*J^2*E*W+
           10*J*(4*Lattice.offCost c*P*M+J*V))+8*J^2*E*W) := by
  obtain ⟨p,hpd,_,hpRows,hErr⟩ := band_response_bound_exact reg (sp.P j) S U d
    (SparsePairs.den_pos hw _) hS hR hU hc hσ hSep hρ hρS
    (fun hX back => band_inverse_off sp j hWide hSize hc hσ.ge hX back)
    hCost hJ hK ht hB₀ hmargin hu hdd hB hD hb hb₂ hb₀ hbi hL
  exact ⟨p,hpd,hpRows,hErr⟩

end KAM.Supplement
