import KAM.III.RotationTheorem
import KAM.III.PairQuietRotationTail

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

private theorem slowInverse_pos : 0 < slowInverseConstant := by
  unfold slowInverseConstant
  exact mul_pos (mul_pos (prefixSingleFactor_pos (by norm_num) (by norm_num))
    (Real.sqrt_pos_of_pos spacingConstant_pos)) (by positivity)

private theorem rotationPrefix_high_step {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j n : ℕ) (hq : (blocks j).loud=false) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (hlow : ((blocks j).P.curr:ℝ)^(0.27:ℝ) ≤ ((n+1:ℕ):ℝ))
    (hhigh : ((n+1:ℕ):ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ))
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
  have hG : 0 ≤ G := slowInverse_pos.le
  have hF : ‖proj n f‖+m ≤ Shell.small 2 C r := by
    dsimp [m,prefixMass]; rw [add_sub_cancel]; exact (Wiener.proj_norm _ _).trans hf
  have hcost : SingleCost ω ((1/128:ℝ)/(n+1:ℕ)) (G*S) :=
    h.quiet_slowInverse j hq (Nat.succ_pos n) hlow hhigh
  have ht := rotationSegment_increment hw hReg (Nat.succ_pos n) (proj_embed (Nat.le_succ _) f)
    hz hm (mul_nonneg hG hS.le) hF hcost (rotationPrefix_track hw hReg hf hsmall n hz) hk x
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

theorem quiet_rotation_one {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {R : ℝ} {N H : ℕ}
    (hR : ((blocks j).P.curr:ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    |rotatedCurvatureJet ω (axisPrefix ω f H) k x-
      rotatedCurvatureJet ω (axisPrefix ω f N) k x| ≤
      rotationHighConstant*R^((k:ℝ)+3-r)*‖f‖ := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)) _).trans_le hR
  have hK : 0 ≤ rotationHighConstant := by
    unfold rotationHighConstant rotationSourceConstant rotationEdgeConstant rotationVelocityConstant
      rotationCurvatureConstant scaledCurvatureBound
    have hG := slowInverse_pos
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
      have hS : ((n+1:ℕ):ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ) := (Nat.cast_le.mpr hnH).trans hH
      have ht := rotationPrefix_high_step h hReg j n hq hf hsmall (hR.trans hR') hS hk x
      have hpow := Real.rpow_le_rpow_of_nonpos hR0 hR' hs
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) (prefixMass_nn f n)
      have hi := ih ((Nat.le_succ _).trans hnH)
      exact (abs_sub_le _ _ _).trans
        ((add_le_add (ht.trans hb) hi).trans_eq (by dsimp [D,prefixMass]; ring))
  exact (hT hNH le_rfl).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)) (by dsimp [D]; positivity))

private theorem integer_rotation_telescope {F : ℝ → ℝ} {ω M : ℝ}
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

theorem quiet_rotation {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {R : ℝ} {N H : ℕ}
    (hR : ((blocks j).P.curr:ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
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
    have ht := quiet_rotation_one h hReg j hq hR hN hH hNH hf hsmall hk y
    have he : F (y+ω)-F y = rotatedCurvatureJet ω (axisPrefix ω f H) k y -
        rotatedCurvatureJet ω (axisPrefix ω f N) k y := by
      unfold F rotatedCurvatureJet
      ring
    rwa [he]
  exact (integer_rotation_telescope hF l x).trans_eq (by ring)


theorem quiet_rotation_physical {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {R : ℝ} {N H : ℕ}
    (hR : ((blocks j).P.curr:ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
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
  have h₀ := quiet_rotation h hReg j hq hR hN hH hNH hf hsmall (k := 0) (by norm_num) l x
  have h₁ := quiet_rotation h hReg j hq hR hN hH hNH hf hsmall (k := 1) (by norm_num) l x
  change |physicalCurvatureJet U 0 (x+(l:ℝ)*ω)-physicalCurvatureJet V 0 (x+(l:ℝ)*ω)-
    (physicalCurvatureJet U 0 x-physicalCurvatureJet V 0 x)| ≤ _ at h₀
  rw [hu₀,hv₀] at h₀
  constructor
  · simpa [F] using h₀
  · norm_num at h₁
    exact h₁

end KAM.III.History


