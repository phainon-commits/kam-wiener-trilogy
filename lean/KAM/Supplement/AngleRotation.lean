import KAM.Supplement.AngleRotationBase
import KAM.III.RotationSegment
import KAM.III.RotationGlobal
import KAM.III.RotationTheorem

/-! True rotation interpolation in the near-cell regime. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

private theorem path_force_boundR {C m : ℝ} {L : ℕ} {f : X} {z : ℂ}
    (hL : 0 < L) (hz : ‖z‖ = 1) (hm : 0 ≤ m)
    (hf : ‖f‖+m ≤ Shell.small 2 C r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f+t • (m • cosine L z hz)‖ ≤ Shell.small 2 C r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    cosine_norm hL z hz,abs_of_nonneg ht.1,abs_of_nonneg hm,mul_one]
  have hle : t*m ≤ m := mul_le_of_le_one_left hm ht.2
  linarith

theorem rotationSegment_transportR {η : ℝ} {ω C J m D T : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L) {f : X} (hp : proj L f = f)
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
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := path_force_boundR hL hz hm hf t ht
  have hVel (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    physical_velocity_dataR hw h hL (hF t ht) (hP t) hz hm hJ hCost
  let w (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then (hVel t ht).choose else 0
  have hVel' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hVel t ht).choose_spec
  have hVel'' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t = (hVel t ht).choose := dif_pos ht
  have hB' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) (k : ℕ) (hk : k ≤ 3) :
      |scaledCurvatureJet S (fun n => evalJet (slope (U t)) n x) k| ≤ B :=
    physical_curvature_jet_boundR hw h hL (hF t ht) (hP t) x hk
  have hcont (k : Fin 3) : ContinuousOn (fun p : ℝ × ℝ => Z k p.1 p.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have hx := curvature_axis_continuousR hw h hL hp hH hF k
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
    · have hL' := physical_rotation_lineR hw h hL hp hH t (hF t ht') hwM hcol x (V i t x) hi
      simpa [V,Z,rotationPathValue,S,a,e,wₛ,zₛ,U] using hL'
  have ht := transport_abs_coupled (Z := Z) (V := V) (K := 7*S*W)
    (B := S^2*((1+8*B)*E)) (coarse := 2*S*B) (by positivity) hSmall (by positivity)
    hcont hperiod (fun i x => hStart i (by omega) x) hcoarse hline hTarget
  intro k hk t ht' x
  exact ht ⟨k,by omega⟩ t ht' x

theorem rotationSegment_incrementR {η : ℝ} {ω C J m T : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {L : ℕ} (hL : 0 < L)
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
    have hF := path_force_boundR hL hz hm hf t ht
    have hH : proj L H = H := by dsimp [H]; rw [map_smul,cosine_proj hL z hz]
    have hP : proj L (f+t • H) = f+t • H := by rw [map_add,map_smul,hp,hH]
    obtain ⟨w,hwM,hcol,hwB,heB⟩ := physical_velocity_dataR hw h hL hF hP hz hm hJ hCost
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
        (fun j hj => physical_curvature_jet_boundR hw h hL hF hP (x+ω) hj)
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
    · have hh := physical_rotation_lineR hw h hL hp hH t hF hwM hcol x 0 hi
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

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

private theorem rotationTrack_from_startR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    (hStart : ∀ k ≤ 2, ∀ x,
      |rotatedCurvatureJet ω (axisPrefix ω f j) k x / (((j+1:ℕ):ℝ)^k)| ≤
        4*rotationGlobalConstant C*‖proj j f‖) :
    ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω (proj j f) (prefixMass f j • cosine (j+1) z hz) (j+1) k t x| ≤
        4*rotationGlobalConstant C*‖proj (j+1) f‖ := by
  let S : ℝ := (j+1:ℕ)
  let G := globalInverseConstant C
  let K := rotationGlobalConstant C
  let m := prefixMass f j
  let J := G*S^2
  let T := 4*K*‖proj (j+1) f‖
  let D := 4*K*‖proj j f‖
  have hG : 0 < G := by have hC := h.positive; dsimp [G,globalInverseConstant]; positivity
  have hK : 0 < K := rotationGlobalConstant_pos h.positive
  have hS₁ : 1 ≤ S := Nat.one_le_cast.mpr (Nat.succ_pos j)
  have hS := zero_lt_one.trans_le hS₁
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hm : 0 ≤ m := prefixMass_nn f j
  have hF : ‖proj j f‖+m ≤ Shell.small 2 C r := by
    dsimp [m,prefixMass]; rw [add_sub_cancel]; exact (Wiener.proj_norm _ _).trans hf
  have hT : T ≤ 1 := (mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _) (by positivity)).trans hsmall
  have hT' : T = D+4*K*m := by dsimp [T,D,m,prefixMass]; ring
  have hmK : K*m ≤ 1/4 := by
    have hx : m ≤ ‖proj (j+1) f‖ := sub_le_self _ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hx hK.le]
  have hC₁ : 0 ≤ rotationSourceConstant*G := by
    dsimp [rotationSourceConstant,rotationEdgeConstant,rotationCurvatureConstant,scaledCurvatureBound]
    positivity
  have hC₂ : 0 ≤ 7*rotationVelocityConstant*G^2 := by dsimp [rotationVelocityConstant]; positivity
  have hsource : S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) ≤ K*m := by
    have he : S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) =
        (rotationSourceConstant*G)*m*S^(4-r) := by
      dsimp [rotationSourceConstant,J]
      rw [sub_eq_add_neg,Real.rpow_add hS,show S^(4:ℝ)=S^4 by norm_num [Real.rpow_natCast]]
      ring
    rw [he]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hS₁ (by norm_num [r]))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K,rotationGlobalConstant,G] at *; linarith) hm)
  have hcoupling : 7*S*(rotationVelocityConstant*m*S^(-r)*J^2) ≤ K*m := by
    have he : 7*S*(rotationVelocityConstant*m*S^(-r)*J^2) =
        (7*rotationVelocityConstant*G^2)*m*S^(5-r) := by
      dsimp [J]
      rw [sub_eq_add_neg,Real.rpow_add hS,show S^(5:ℝ)=S^5 by norm_num [Real.rpow_natCast]]
      ring
    rw [he]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hS₁ (by norm_num [r]))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K,rotationGlobalConstant,G] at *; linarith) hm)
  have hTarget : D+S^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*J)) ≤
      (1-7*S*(rotationVelocityConstant*m*S^(-r)*J^2))*T := by
    have hT0 : 0 ≤ T := by dsimp [T]; positivity
    have ht := mul_le_mul hcoupling hT (by positivity : 0 ≤ T) (by positivity : 0 ≤ K*m)
    simp only [mul_one] at ht
    rw [sub_mul,one_mul]
    linarith [hT',mul_nonneg hK.le hm]
  apply rotationSegment_transportR hw h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hm hJ
    hF (globalInverseR h (Nat.succ_pos j))
  · intro k hk x
    simpa [rotationPathValue,axisPrefix,D] using hStart k hk x
  · exact hcoupling.trans_lt (hmK.trans_lt (by norm_num))
  · exact hTarget

theorem rotationPrefix_globalR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    |rotatedCurvatureJet ω (axisPrefix ω f j) k x / (((j+1:ℕ):ℝ)^k)| ≤
      4*rotationGlobalConstant C*‖proj j f‖ := by
  induction j generalizing x k with
  | zero =>
    have h0 : proj 0 f = 0 := by
      apply Subtype.ext
      apply lp.ext
      funext i
      have hzero : i.natAbs ≤ 0 → i = 0 := by omega
      by_cases hi : i.natAbs ≤ 0
      · have := hzero hi
        subst i
        simp [Wiener.proj_apply,f.property.1]
      · simp [Wiener.proj_apply,hi]
    have haxis : axisPrefix ω f 0 = 0 := by
      unfold axisPrefix axis
      rw [h0,Shell.actual_zero hw, map_zero]
    have hA (y : ℝ) (n : ℕ) : evalJet (Newton.slope (0:Strip.Seq)) n y = if n=0 then 1 else 0 := by
      unfold evalJet Newton.slope
      rw [show D (0:Strip.Seq)=0 from map_zero (Coeff.diagonal mode),add_zero]
      by_cases hn : n=0
      · subst n
        simp only [fourierJet_zero,eval_unit,Complex.one_re,ite_true]
      · have he : fourierJet n unit = 0 := by
          funext k
          by_cases hk' : k=0 <;> simp [hk',hn,fourierJet,Coeff.diagonal_apply,unit,spike,mode,zero_pow]
        rw [he,if_neg hn]
        simp [eval]
    have hp : physicalCurvatureJet (0:Strip.Seq) k (x+ω) =
        physicalCurvatureJet (0:Strip.Seq) k x := by
      unfold physicalCurvatureJet
      simp_rw [hA]
    simp [haxis,h0,rotatedCurvatureJet,hp]
  | succ j ih =>
    obtain ⟨z,hz,he⟩ := increment_formula j f
    have ht := rotationTrack_from_startR hw h hf hsmall j hz (fun k hk x => ih hk x)
      k hk 1 (by simp) x
    rw [rotationPathValue,one_smul,← show proj (j+1) f =
      proj j f+prefixMass f j • cosine (j+1) z hz from he] at ht
    have hS₁ : (0:ℝ) < ((j+1:ℕ):ℝ)^k := by positivity
    have hS₂ : (((j+1:ℕ):ℝ)^k) ≤ (((j+1+1:ℕ):ℝ)^k) := by gcongr; omega
    simp only [abs_div,abs_of_pos hS₁] at ht
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (((j+1+1:ℕ):ℝ)^k))]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hS₁ hS₂).trans ht

theorem rotationPrefix_trackR {η : ℝ} {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 η C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ k ≤ 2, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |rotationPathValue ω (proj j f) (prefixMass f j • cosine (j+1) z hz) (j+1) k t x| ≤ 1 := by
  intro k hk t ht x
  exact (rotationTrack_from_startR hw h hf hsmall j hz
    (fun k hk x => rotationPrefix_globalR hw h hf hsmall j hk x) k hk t ht x).trans
    ((mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
      (by have hK := rotationGlobalConstant_pos h.positive; positivity)).trans hsmall)

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

private theorem slowInverse_posR : 0 < slowInverseConstant := by
  unfold slowInverseConstant
  exact mul_pos (mul_pos (prefixSingleFactor_pos (by norm_num) (by norm_num))
    (Real.sqrt_pos_of_pos spacingConstant_pos)) (by positivity)

private theorem rotationPrefix_high_stepR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j n : ℕ) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (hlow : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ ((n+1:ℕ):ℝ))
    (hhigh : ((n+1:ℕ):ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    |rotatedCurvatureJet ω (axisPrefix ω f (n+1)) k x-
      rotatedCurvatureJet ω (axisPrefix ω f n) k x| ≤
      rotationHighConstant*((n+1:ℕ):ℝ)^((k:ℝ)+3-r)*prefixMass f n := by
  obtain ⟨z,hz,he⟩ := increment_formula n f
  let S : ℝ := (n+1:ℕ)
  let m := prefixMass f n
  let G := slowInverseConstant
  have hm := prefixMass_nn f n
  have hS : 0 < S := by dsimp [S]; positivity
  have hG : 0 ≤ G := slowInverse_posR.le
  have hF : ‖proj n f‖+m ≤ Shell.small 2 C r := by
    dsimp [m,prefixMass]; rw [add_sub_cancel]; exact (Wiener.proj_norm _ _).trans hf
  have hcost : SingleCost ω ((1/128:ℝ)/(n+1:ℕ)) (G*S) :=
    h.slowInverse j (Nat.succ_pos n) hlow hhigh
  have ht := rotationSegment_incrementR hw hReg (Nat.succ_pos n) (proj_embed (Nat.le_succ _) f)
    hz hm (mul_nonneg hG hS.le) hF hcost (rotationPrefix_trackR hw hReg hf hsmall n hz) hk x
  have heq : (S:ℝ)^2*((1+8*rotationCurvatureConstant)*(rotationEdgeConstant*m*S^(-r)*(G*S))) +
      (8*S*(rotationVelocityConstant*m*S^(-r)*(G*S)^2))*1 =
      rotationHighConstant*S^(3-r)*m := by
    unfold rotationHighConstant rotationSourceConstant
    rw [sub_eq_add_neg,Real.rpow_add hS,show S^(3:ℝ)=S^3 by norm_num [Real.rpow_natCast]]
    dsimp [G]
    ring
  have ht' : |(rotatedCurvatureJet ω (axisPrefix ω f (n+1)) k x-
      rotatedCurvatureJet ω (axisPrefix ω f n) k x)/S^k| ≤ rotationHighConstant*S^(3-r)*m := by
    have hforce : proj n f+(1:ℝ) • (prefixMass f n • cosine (n+1) z hz) = proj (n+1) f := by
      rw [one_smul]
      exact he.symm
    have hfirst : rotationPathValue ω (proj n f) (prefixMass f n • cosine (n+1) z hz) (n+1) k 1 x =
        rotatedCurvatureJet ω (axisPrefix ω f (n+1)) k x/S^k := by
      rw [rotationPathValue,hforce]
      rfl
    have hzero : rotationPathValue ω (proj n f) (prefixMass f n • cosine (n+1) z hz) (n+1) k 0 x =
        rotatedCurvatureJet ω (axisPrefix ω f n) k x/S^k := by
      rw [rotationPathValue,zero_smul,add_zero]
      rfl
    rw [hfirst,hzero,← sub_div] at ht
    exact ht.trans_eq heq
  rw [abs_div,abs_of_pos (pow_pos hS _)] at ht'
  refine ((div_le_iff₀ (pow_pos hS _)).mp ht').trans_eq ?_
  rw [show (k:ℝ)+3-r = (3-r)+(k:ℝ) by ring,Real.rpow_add hS,Real.rpow_natCast]
  ring

private theorem integer_rotation_telescopeR {F : ℝ → ℝ} {ω M : ℝ}
    (h : ∀ x, |F (x+ω)-F x| ≤ M) (l : ℤ) (x : ℝ) :
    |F (x+(l:ℝ)*ω)-F x| ≤ |(l:ℝ)| *M := by
  have hNat (n : ℕ) (y : ℝ) : |F (y+(n:ℝ)*ω)-F y| ≤ (n:ℝ)*M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (abs_sub_le _ _ _).trans ((add_le_add (h (y+(n:ℝ)*ω)) ih).trans_eq (by ring))
  rcases l with n|n
  · simpa using hNat n x
  · have he : (Int.negSucc n:ℝ) = -((n:ℝ)+1) := by norm_cast
    rw [he,abs_neg,abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity),neg_mul,← sub_eq_add_neg]
    have ht := hNat (n+1) (x-((n:ℝ)+1)*ω)
    rw [Nat.cast_add,Nat.cast_one,sub_add_cancel,abs_sub_comm] at ht
    exact ht

theorem paper_rotation_oneR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    |rotatedCurvatureJet ω (axisPrefix ω f H) k x-
      rotatedCurvatureJet ω (axisPrefix ω f N) k x| ≤
      rotationHighConstant*R^((k:ℝ)+3-r)*‖f‖ := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) _).trans_le hR
  have hK : 0 ≤ rotationHighConstant := by
    unfold rotationHighConstant rotationSourceConstant rotationEdgeConstant rotationVelocityConstant
      rotationCurvatureConstant scaledCurvatureBound
    have hG := slowInverse_posR
    positivity
  let g := fun n => rotatedCurvatureJet ω (axisPrefix ω f n) k x
  let s := (k:ℝ)+3-r
  let D := rotationHighConstant*R^s
  have hs : s ≤ 0 := by dsimp [s,r]; linarith [show (k:ℝ) ≤ 1 by exact_mod_cast hk]
  have hT {n : ℕ} (hn : N ≤ n) (hnH : n ≤ H) :
      |g n-g N| ≤ D*(‖proj n f‖-‖proj N f‖) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hR' : R ≤ ((n+1:ℕ):ℝ) := by
        push_cast
        linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
      have hS : ((n+1:ℕ):ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ) := (Nat.cast_le.mpr hnH).trans hH
      have ht := rotationPrefix_high_stepR h hReg j n hf hsmall (hR.trans hR') hS hk x
      have hpow := Real.rpow_le_rpow_of_nonpos hR0 hR' hs
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) (prefixMass_nn f n)
      have hi := ih ((Nat.le_succ _).trans hnH)
      exact (abs_sub_le _ _ _).trans
        ((add_le_add (ht.trans hb) hi).trans_eq (by dsimp [D,prefixMass]; ring))
  exact (hT hNH le_rfl).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)) (by dsimp [D]; positivity))

theorem paper_rotationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 1) (l : ℤ) (x : ℝ) :
    let F := fun y => physicalCurvatureJet (axisPrefix ω f H) k y -
      physicalCurvatureJet (axisPrefix ω f N) k y
    |F (x+(l:ℝ)*ω)-F x| ≤
      |(l:ℝ)| *rotationHighConstant*‖f‖*R^((k:ℝ)+3-r) := by
  dsimp only
  let F := fun y => physicalCurvatureJet (axisPrefix ω f H) k y -
    physicalCurvatureJet (axisPrefix ω f N) k y
  have hF (y : ℝ) : |F (y+ω)-F y| ≤ rotationHighConstant*R^((k:ℝ)+3-r)*‖f‖ := by
    have ht := paper_rotation_oneR h hReg j hR hN hH hNH hf hsmall hk y
    have he : F (y+ω)-F y = rotatedCurvatureJet ω (axisPrefix ω f H) k y -
        rotatedCurvatureJet ω (axisPrefix ω f N) k y := by
      unfold F rotatedCurvatureJet
      ring
    rwa [he]
  exact (integer_rotation_telescopeR hF l x).trans_eq (by ring)

theorem paper_rotation_physicalR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (hReg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (l : ℤ) (x : ℝ) :
    let F := fun y => logCurvature (axisPrefix ω f H) y-logCurvature (axisPrefix ω f N) y
    let G := fun y => F (y+(l:ℝ)*ω)-F y
    |G x| ≤ |(l:ℝ)| *rotationHighConstant*‖f‖*R^(3-r) ∧
    |deriv G x| ≤ |(l:ℝ)| *rotationHighConstant*‖f‖*R^(4-r) := by
  let U := axisPrefix ω f H
  let V := axisPrefix ω f N
  have hu := (finite_prefix hReg hw le_rfl (hN₀.trans_le hNH)
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl H) f)).1
  have hv := (finite_prefix hReg hw le_rfl hN₀
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl N) f)).1
  have huρ : 0 < (1/32:ℝ)/H := by
    have := hN₀.trans_le hNH
    positivity
  have hvρ : 0 < (1/32:ℝ)/N := by positivity
  have hu₀ : physicalCurvatureJet U 0 = logCurvature U :=
    funext (physicalCurvatureJet_zero hu.deriv huρ.le)
  have hv₀ : physicalCurvatureJet V 0 = logCurvature V :=
    funext (physicalCurvatureJet_zero hv.deriv hvρ.le)
  have hu₁ (y : ℝ) : HasDerivAt (logCurvature U) (physicalCurvatureJet U 1 y) y := by
    rw [← hu₀]
    exact physicalCurvatureJet_hasDeriv huρ hu.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hu huρ.le y)) (by norm_num)
  have hv₁ (y : ℝ) : HasDerivAt (logCurvature V) (physicalCurvatureJet V 1 y) y := by
    rw [← hv₀]
    exact physicalCurvatureJet_hasDeriv hvρ hv.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hv hvρ.le y)) (by norm_num)
  let F := fun y => logCurvature U y-logCurvature V y
  let F₁ := fun y => physicalCurvatureJet U 1 y-physicalCurvatureJet V 1 y
  have hF₁ (y : ℝ) : HasDerivAt F (F₁ y) y := (hu₁ y).sub (hv₁ y)
  have hG := ((hF₁ (x+(l:ℝ)*ω)).comp x ((hasDerivAt_id x).add_const ((l:ℝ)*ω))).sub (hF₁ x)
  simp only [id_eq,mul_one] at hG
  change |F (x+(l:ℝ)*ω)-F x| ≤ _ ∧ |deriv (fun y => F (y+(l:ℝ)*ω)-F y) x| ≤ _
  have hG' : HasDerivAt (fun y => F (y+(l:ℝ)*ω)-F y) (F₁ (x+(l:ℝ)*ω)-F₁ x) x := hG
  rw [hG'.deriv]
  have h₀ := paper_rotationR h hReg j hR hN hH hNH hf hsmall (k := 0) (by norm_num) l x
  have h₁ := paper_rotationR h hReg j hR hN hH hNH hf hsmall (k := 1) (by norm_num) l x
  change |physicalCurvatureJet U 0 (x+(l:ℝ)*ω)-physicalCurvatureJet V 0 (x+(l:ℝ)*ω)-
    (physicalCurvatureJet U 0 x-physicalCurvatureJet V 0 x)| ≤ _ at h₀
  rw [hu₀,hv₀] at h₀
  constructor
  · simpa [F] using h₀
  · norm_num at h₁
    exact h₁

end KAM.III
