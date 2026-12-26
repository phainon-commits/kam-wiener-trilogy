import KAM.III.ProfileInverseJets
import KAM.I.JetMean
import KAM.I.FourierRebuild

/-! The genuine smooth pullback force of the preliminary displacement. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.III.History.LoudPhase Set
open scoped ContDiff

def preliminaryLift (a ε : ℝ) (D : ℕ) (x : ℝ) :=
  x+a*smoothSaw ε ((D:ℝ)*x)

theorem preliminary_force_data :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ {ε : ℝ} {a : ℝ} {rot : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1/2) {D : ℕ} (_hD : 0 < D) (p : ℤ),
      |a| *(D:ℝ)*A*ε⁻¹^25 ≤ 1/2 →
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Function.Periodic F 1 ∧
        (∫ y in (0:ℝ)..1, (F y : ℝ))=0 ∧
        (∀ m ≤ (24:ℕ), ∀ y : ℝ, |iteratedDeriv m F y| ≤
          C*|a| *ε⁻¹^(m+2)*((D:ℝ)*rot-(p:ℝ))^2) ∧
        (∀ x : ℝ,
          preliminaryLift a ε D (x+rot)+preliminaryLift a ε D (x-rot)-
              2*preliminaryLift a ε D x =
            F ((D:ℝ)*preliminaryLift a ε D x)) := by
  obtain ⟨A,hA,hSaw⟩ := smoothSaw_jet_budget 25
  obtain ⟨C₀,hC₀,hDiff⟩ := ramp_coboundary_jet_budget 24
  obtain ⟨B,hB,hInv⟩ := bounded_inverse_lift_jets 24
  let C := (24:ℕ).factorial*C₀*B^24
  refine ⟨A,C,hA,by unfold C; positivity,?_⟩
  intro ε a rot hε hε₁ D hD p ha
  let d := (D:ℝ)*rot-(p:ℝ)
  let f (y : ℝ) := (a*(D:ℝ))*smoothSaw ε y
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hs : ContDiff ℝ ∞ (smoothSaw ε) := smoothSaw_smooth hε ⊤
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hs
  have hfper : Function.Periodic f 1 := fun x => by unfold f; rw [smoothSaw_periodic]
  have hεR : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 (hε₁.trans (by norm_num))
  have hSmall (n : ℕ) (hn : n ≤ 25) (y : ℝ) : |iteratedDeriv n f y| ≤ 1/2 := by
    unfold f
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_mul,abs_of_pos hD₀]
    refine (mul_le_mul_of_nonneg_left (hSaw ε hε hε₁ n hn y) (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hεR hn)
      (show 0 ≤ |a| *(D:ℝ)*A by positivity)
    rw [← mul_assoc]
    exact H.trans ha
  have hf' (y : ℝ) : |deriv f y| ≤ 1/2 := by
    simpa only [iteratedDeriv_one] using hSmall 1 (by norm_num) y
  obtain ⟨e,he,hgper,_,hg⟩ := smooth_inverse_of_displacement hf hfper hf'
  let g : ℝ → ℝ := e
  have hgr : Function.RightInverse g (fun y => y+f y) := he
  have hgl (y : ℝ) : g (y+f y)=y := by
    obtain ⟨z,hz⟩ := e.surjective y
    change g z=y at hz
    rw [← hz,he]
  have hgB := hInv hf hg hgr (fun n hn y => hSmall n (by omega) y)
  let R := symmetricDifference d (smoothSaw ε)
  let F := fun y => a*R (g y)
  have hRsm : ContDiff ℝ ∞ R := symmetricDifference_smooth hs
  have Hsm : ContDiff ℝ ∞ F := contDiff_const.mul (hRsm.comp hg)
  have hRper : Function.Periodic R 1 := by
    intro x
    unfold R symmetricDifference
    rw [show x+1+d=x+d+1 by ring,show x+1-d=x-d+1 by ring,
      smoothSaw_periodic,smoothSaw_periodic,smoothSaw_periodic]
  have hFper : Function.Periodic F 1 := by intro x; unfold F g; rw [hgper,hRper]
  have hFid (y : ℝ) : F (y+f y) = a*R y := by unfold F; rw [hgl y]
  have hMean : (∫ y in (0:ℝ)..1, F y)=0 := by
    have hPeriodD : Function.Periodic (deriv f) 1 := by
      intro x
      rw [← deriv_comp_add_const,show (fun y => f (y+1))=f from funext hfper]
    have hm := Jet.force_mean d hf.continuous (hf.continuous_deriv (by norm_num)) hfper
      hPeriodD (fun x => (hf.differentiable (by norm_num) x).hasDerivAt)
      ((continuous_const : Continuous (fun _ : ℝ => (D:ℝ))).mul Hsm.continuous)
      (fun x => by change (D:ℝ)*F (x+1)=(D:ℝ)*F x; rw [hFper]) (by
        intro x
        change (D:ℝ)*F (x+f x)=f (x+d)+f (x-d)-2*f x
        rw [hFid]
        unfold f R symmetricDifference
        ring)
    change (∫ y in (0:ℝ)..1, (D:ℝ)*F y)=0 at hm
    rw [intervalIntegral.integral_const_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left hD₀.ne'
  refine ⟨F,Hsm,hFper,hMean,?_,?_⟩
  · intro m hm y
    have hRC (n : ℕ) (hn : n ≤ m) :
        |iteratedDeriv n R (g y)| ≤ C₀*ε⁻¹^(m+2)*d^2 :=
      (hDiff ε hε hε₁ d n (hn.trans hm) (g y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hεR (by omega)) (zero_le_one.trans hC₀)) (sq_nonneg _))
    have H := real_comp_jet_bound hRsm hg y hRC (fun n hn hn' => hgB n hn (hn'.trans hm) y)
    unfold F
    rw [iteratedDeriv_const_mul_field,abs_mul]
    refine (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans ?_
    have hNm : (m.factorial:ℝ) ≤ ((24:ℕ).factorial:ℝ) := by
      apply Nat.cast_le.mpr
      interval_cases m <;> decide
    have hBm := pow_le_pow_right₀ hB hm
    have H' := mul_le_mul hNm hBm (by positivity) (by positivity : (0:ℝ)≤(24:ℕ).factorial)
    unfold C
    convert mul_le_mul_of_nonneg_left H'
      (show 0 ≤ |a| *C₀*ε⁻¹^(m+2)*d^2 by positivity) using 1 <;> ring
  · intro x
    have he : (D:ℝ)*preliminaryLift a ε D x=(D:ℝ)*x+f ((D:ℝ)*x) := by
      unfold preliminaryLift f
      ring
    rw [he,hFid]
    have hPlus : smoothSaw ε ((D:ℝ)*(x+rot))=smoothSaw ε ((D:ℝ)*x+d) := by
      rw [show (D:ℝ)*(x+rot)=(D:ℝ)*x+d+(p:ℝ) by unfold d; ring]
      simpa only [zsmul_one] using (smoothSaw_periodic ε).zsmul p ((D:ℝ)*x+d)
    have hMinus : smoothSaw ε ((D:ℝ)*(x-rot))=smoothSaw ε ((D:ℝ)*x-d) := by
      rw [show (D:ℝ)*(x-rot)=(D:ℝ)*x-d+((-p:ℤ):ℝ) by unfold d; push_cast; ring]
      simpa only [zsmul_one] using (smoothSaw_periodic ε).zsmul (-p) ((D:ℝ)*x-d)
    unfold preliminaryLift R symmetricDifference
    rw [hPlus,hMinus]
    ring

end KAM.III.Profile
