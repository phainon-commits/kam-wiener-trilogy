import KAM.III.RotationPath

/-! One Fourier increment. A global two-inversion budget propagates the
scaled curvature jets, while the sharper one-inverse budget controls
their increments at the slow scales. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

def rotationSourceConstant : ℝ := (1+8*rotationCurvatureConstant)*rotationEdgeConstant

def rotationPathValue (ω : ℝ) (f H : X) (L : ℕ) (k : ℕ) (t x : ℝ) : ℝ :=
  rotatedCurvatureJet ω (axis ω r 0 (f+t • H)) k x/(L:ℝ)^k

private theorem path_force_bound {C m : ℝ} {L : ℕ} {f : X} {z : ℂ}
    (hL : 0 < L) (hz : ‖z‖ = 1) (hm : 0 ≤ m)
    (hf : ‖f‖+m ≤ Shell.small 2 C r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f+t • (m • cosine L z hz)‖ ≤ Shell.small 2 C r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    cosine_norm hL z hz,abs_of_nonneg ht.1,abs_of_nonneg hm,mul_one]
  have hle : t*m ≤ m := mul_le_of_le_one_left hm ht.2
  linarith

theorem rotationSegment_transport {ω C J m D T : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f : X} (hp : proj L f = f)
    {z : ℂ} (hz : ‖z‖ = 1) (hm : 0 ≤ m) (hJ : 0 ≤ J)
    (hf : ‖f‖+m ≤ Shell.small 2 C r)
    (hCost : SingleCost ω ((1/128:ℝ)/L) J)
    (hStart : ∀ k ≤ 2, ∀ x,
      |rotationPathValue ω f (m • cosine L z hz) L k 0 x| ≤ D)
    (hSmall : 7*(L:ℝ)*(rotationVelocityConstant*m*(L:ℝ)^(-r)*J^2) < 1)
    (hTarget : D+(L:ℝ)^2*((1+8*rotationCurvatureConstant)*
        (rotationEdgeConstant*m*(L:ℝ)^(-r)*J)) ≤
      (1-7*(L:ℝ)*(rotationVelocityConstant*m*(L:ℝ)^(-r)*J^2))*T) :
    ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω f (m • cosine L z hz) L k t x| ≤ T := by
  classical
  let H := m • cosine L z hz
  let U := fun t : ℝ => axis ω r 0 (f+t • H)
  let Z := fun (k : Fin 3) => rotationPathValue ω f H L k
  let S : ℝ := L
  let W := rotationVelocityConstant*m*S^(-r)*J^2
  let E := rotationEdgeConstant*m*S^(-r)*J
  let B := rotationCurvatureConstant
  have hS : 0 < S := Nat.cast_pos.mpr hL
  have hW : 0 ≤ W := by dsimp [W,rotationVelocityConstant]; positivity
  have hE : 0 ≤ E := by dsimp [E,rotationEdgeConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B,rotationCurvatureConstant,scaledCurvatureBound]; norm_num
  have hH : proj L H = H := by dsimp [H]; rw [map_smul,cosine_proj hL z hz]
  have hP (t : ℝ) : proj L (f+t • H) = f+t • H := by rw [map_add,map_smul,hp,hH]
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := path_force_bound hL hz hm hf t ht
  have hVel (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    physical_velocity_data hw h hL (hF t ht) (hP t) hz hm hJ hCost
  let w (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then (hVel t ht).choose else 0
  have hVel' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hVel t ht).choose_spec
  have hVel'' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t = (hVel t ht).choose := dif_pos ht
  have hB' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) (k : ℕ) (hk : k ≤ 3) :
      |scaledCurvatureJet S (fun n => evalJet (slope (U t)) n x) k| ≤ B :=
    physical_curvature_jet_bound hw h hL (hF t ht) (hP t) x hk
  have hcont (k : Fin 3) : ContinuousOn (fun p : ℝ × ℝ => Z k p.1 p.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have hx := curvature_axis_continuous hw h hL hp hH hF k
    let s := fun p : ℝ × ℝ => (p.1,p.2+ω)
    have hs : Continuous s := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hp' : MapsTo s (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (Icc (0:ℝ) 1 ×ˢ Set.univ) :=
      fun p h => ⟨h.1,by simp⟩
    have hsub : (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ⊆ (Icc (0:ℝ) 1 ×ˢ Set.univ) :=
      fun _ h => ⟨h.1,by simp⟩
    exact ((hx.comp hs.continuousOn hp').sub (hx.mono hsub)).div_const _
  have hperiod (i : Fin 3) (t : ℝ) : Function.Periodic (Z i t) 1 :=
    fun x => congrArg (fun a : ℝ => a/(L:ℝ)^(i:ℕ)) (rotatedCurvatureJet_periodic ω (U t) i x)
  have hcoarse (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : |Z i t x| ≤ 2*S*B := by
    have hi : (i:ℕ) ≤ 3 := by omega
    have hbShift := hB' t ht (x+ω) i hi
    have hb₀ := hB' t ht x i hi
    let a := fun y => scaledCurvatureJet S (fun n => evalJet (slope (U t)) n y) i
    have he : Z i t x = S*(a (x+ω)-a x) := by
      unfold Z rotationPathValue rotatedCurvatureJet physicalCurvatureJet
      dsimp [a,scaledCurvatureJet,S,U]
      rw [pow_succ]
      field_simp
    rw [he,abs_mul,abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hbShift hb₀)) hS.le).trans_eq (by ring)
  let V := fun (_ : Fin 3) (t x : ℝ) => -evalJet (w t) 0 x
  have hline (Q : ℝ) (hQ : ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ x, |Z i t x| ≤ Q)
      (i : Fin 3) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (x : ℝ) :
      ∃ d, |d| ≤ S^2*((1+8*B)*E)+(7*S*W)*Q ∧
        HasDerivAt (fun t' => Z i t' (x+V i t x*(t'-t))) d t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    obtain ⟨hwM,hcol,hwB,heB⟩ := hVel' t ht'
    rw [← hVel'' t ht'] at hwM hcol hwB heB
    have hi : (i:ℕ) ≤ 2 := by omega
    have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ i t ht' x)
    let a := scaledCurvatureJet S (fun n => evalJet (slope (U t)) n (x+ω))
    let e := rotationScaledJet S (fun n => evalJet (w t) n (x+ω)-evalJet (w t) n x)
    let wₛ := rotationScaledJet S (fun n => evalJet (w t) n x)
    let zₛ := rotationScaledJet S (fun n => rotatedCurvatureJet ω (U t) n x)
    refine ⟨S^2*scaledRotationSource a e i+S*scaledRotationCoupling wₛ zₛ i,?_,?_⟩
    · exact scaledRotation_transport_bnd hS.le hB hE hW hQ0
        (fun k hk => hB' t ht' (x+ω) k hk)
        (fun k hk => heB x k hk)
        (fun k hk => hwB x k (hk.trans (by norm_num)))
        (fun k hk => hQ ⟨k,by omega⟩ t ht' x) hi
    · have hL' := physical_rotation_line hw h hL hp hH t (hF t ht') hwM hcol x (V i t x) hi
      simpa [V,Z,rotationPathValue,S,a,e,wₛ,zₛ,U] using hL'
  have ht := transport_abs_coupled (Z := Z) (V := V) (K := 7*S*W)
    (B := S^2*((1+8*B)*E)) (coarse := 2*S*B) (by positivity) hSmall (by positivity)
    hcont hperiod (fun i x => hStart i (by omega) x) hcoarse hline hTarget
  intro k hk t ht' x
  exact ht ⟨k,by omega⟩ t ht' x

theorem rotationSegment_increment {ω C J m T : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L)
    {f : X} (hp : proj L f = f) {z : ℂ} (hz : ‖z‖ = 1) (hm : 0 ≤ m)
    (hJ : 0 ≤ J) (hf : ‖f‖+m ≤ Shell.small 2 C r)
    (hCost : SingleCost ω ((1/128:ℝ)/L) J)
    (hTrack : ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω f (m • cosine L z hz) L k t x| ≤ T)
    {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    |rotationPathValue ω f (m • cosine L z hz) L k 1 x-
      rotationPathValue ω f (m • cosine L z hz) L k 0 x| ≤
      (L:ℝ)^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*(L:ℝ)^(-r)*J)) +
        (8*(L:ℝ)*(rotationVelocityConstant*m*(L:ℝ)^(-r)*J^2))*T := by
  let H := m • cosine L z hz
  let S : ℝ := L
  let g := fun t => rotationPathValue ω f H L k t x
  let W := rotationVelocityConstant*m*S^(-r)*J^2
  let E := rotationEdgeConstant*m*S^(-r)*J
  let B := rotationCurvatureConstant
  let D := S^2*((1+8*B)*E)+(8*S*W)*T
  have hS : 0 < S := Nat.cast_pos.mpr hL
  have hW : 0 ≤ W := by dsimp [W,rotationVelocityConstant]; positivity
  have hE : 0 ≤ E := by dsimp [E,rotationEdgeConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B,rotationCurvatureConstant,scaledCurvatureBound]; norm_num
  have hT : 0 ≤ T := (abs_nonneg _).trans (hTrack 0 (by norm_num) 0 (by simp) x)
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ d, ‖d‖ ≤ D ∧ HasDerivWithinAt g d (Icc (0:ℝ) 1) t := by
    have hF := path_force_bound hL hz hm hf t ht
    have hH : proj L H = H := by dsimp [H]; rw [map_smul,cosine_proj hL z hz]
    have hP : proj L (f+t • H) = f+t • H := by rw [map_add,map_smul,hp,hH]
    obtain ⟨w,hwM,hcol,hwB,heB⟩ := physical_velocity_data hw h hL hF hP hz hm hJ hCost
    let U := axis ω r 0 (f+t • H)
    let bShift := scaledCurvatureJet S (fun n => evalJet (slope U) n (x+ω))
    let e := rotationScaledJet S (fun n => evalJet w n (x+ω)-evalJet w n x)
    let zₛ := rotationScaledJet S (fun n => rotatedCurvatureJet ω U n x)
    let wₛ := rotationScaledJet S (fun n => evalJet w n x)
    have hi : k ≤ 2 := hk.trans (by norm_num)
    let d := evalJet w 0 x*S*zₛ (k+1) + S^2*scaledRotationSource bShift e k +
      S*scaledRotationCoupling wₛ zₛ k
    refine ⟨d,?_,?_⟩
    · have ht₀ := scaledRotation_transport_bnd hS.le hB hE hW hT
        (fun j hj => physical_curvature_jet_bound hw h hL hF hP (x+ω) hj)
        (fun j hj => heB x j hj) (fun j hj => hwB x j (hj.trans (by norm_num)))
        (fun j hj => hTrack j hj t ht x) hi
      have ht₁ : |evalJet w 0 x| ≤ W := by simpa [rotationScaledJet] using hwB x 0 (by norm_num)
      have ht₂ : |zₛ (k+1)| ≤ T := hTrack _ (by omega) t ht x
      rw [Real.norm_eq_abs]
      unfold d
      rw [add_assoc]
      have hprod : |evalJet w 0 x*S*zₛ (k+1)| ≤ W*S*T := by
        rw [abs_mul,abs_mul,abs_of_pos hS]
        exact mul_le_mul (mul_le_mul_of_nonneg_right ht₁ hS.le) ht₂ (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add hprod ht₀).trans_eq (by dsimp [D]; ring))
    · have hh := physical_rotation_line hw h hL hp hH t hF hwM hcol x 0 hi
      simpa [g,rotationPathValue,d,S,U,bShift,e,zₛ,wₛ] using hh.hasDerivWithinAt (s := Icc (0:ℝ) 1)
  classical
  choose dg hdg hD using hg
  let d (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then dg t ht else 0
  have hnorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖d t‖ ≤ D := by
    simpa only [d,dif_pos ht] using hdg t ht
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt g (d t) (Icc (0:ℝ) 1) t := by
    simpa only [d,dif_pos ht] using hD t ht
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hnorm
    (x := 0) (by simp) (y := 1) (by simp)
  simpa [g,Real.norm_eq_abs] using hh

end KAM.III



