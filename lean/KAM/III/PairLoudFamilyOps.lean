import KAM.III.PairLoudBendProfile

noncomputable section
namespace KAM.III.History.Loud
open Filter

universe u
variable {ι : Type*} {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ScalarPower.const_profile {l : Filter ι} {U f : ι → ℝ} {a : ℝ}
    (hf : ScalarPower l U f a) : ProfilePower l U (fun i (_ : E) => f i) a := by
  intro n
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,h.mono fun i hi => ⟨contDiff_const,fun j _ x => ?_⟩⟩
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hi
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact (abs_nonneg _).trans hi

theorem ProfilePower.direction_family {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E}
    {a b : ℝ} (hU : ∀ᶠ i in l, 0 < U i) (hf : ProfilePower l U f a)
    (hv : ScalarPower l U (fun i => ‖v i‖) b) :
    ProfilePower l U (fun i x => fderiv ℝ (f i) x (v i)) (a+b) := by
  have hV := ((ScalarPower.constant (l:=l) (U:=U) 1).const_profile (E:=E)).scalar_vector hU hv
  have H := hf.fderivative.clm_apply hU hV
  simpa only [one_smul,zero_add] using H

theorem ProfilePower.neg {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {a : ℝ}
    (hf : ProfilePower l U f a) : ProfilePower l U (fun i => -f i) a := by
  intro n
  obtain ⟨C,hC,h⟩ := hf n
  exact ⟨C,hC,h.mono fun _ hi => hi.neg⟩

theorem ProfilePower.eq_of_fun {l : Filter ι} {U : ι → ℝ} {f g : ι → E → F} {a : ℝ}
    (hf : ProfilePower l U f a) (h : ∀ᶠ i in l, ∀ x, f i x=g i x) :
    ProfilePower l U g a := by
  intro n
  obtain ⟨C,hC,hf⟩ := hf n
  exact ⟨C,hC,(hf.and h).mono fun i hi => funext hi.2 ▸ hi.1⟩

theorem ProfilePower.derivative {l : Filter ι} {U : ι → ℝ} {f : ι → ℝ → F} {a : ℝ}
    (hf : ProfilePower l U f a) : ProfilePower l U (fun i => deriv (f i)) a := by
  intro n
  obtain ⟨B,hB,h⟩ := hf (n+1)
  refine ⟨B,hB,h.mono fun i hi => ?_⟩
  simpa only [fderiv_apply_one_eq_deriv, norm_one, mul_one] using hi.direction (1:ℝ)

variable [CompleteSpace F]

theorem ProfilePower.variable_step {l : Filter ι} {U : ι → ℝ} {f : ι → E → F}
    {v : ι → E → E} {w : ι → E} {a b c d : ℝ} (hU : Tendsto U l atTop)
    (hf : ProfilePower l U f a) (hv : ProfilePower l U v b)
    (hw : ScalarPower l U (fun i => ‖w i‖) c) (hb : b < 0) (hc : c < 0)
    (hd : max b c ≤ d) :
    ProfilePower l U (fun i x => f i (x+w i+v i x)-f i x) (a+d) := by
  have hbig := hU.eventually (eventually_ge_atTop (1:ℝ))
  have H₁ := (hf.variable_shift hU hv hb w).weaken hbig
    (show a+b ≤ a+d by linarith only [(le_max_left b c).trans hd])
  have H₂ := (hf.fixed_step hU hw hc).weaken hbig
    (show a+c ≤ a+d by linarith only [(le_max_right b c).trans hd])
  convert H₁.add H₂ using 1
  funext i x
  simp only [Pi.add_apply,profileStep]
  abel

theorem ProfilePower.fixed_jump {l : Filter ι} {U : ι → ℝ}
    {f : ι → E → F} {w : ι → E} {a b : ℝ} (hU : Tendsto U l atTop)
    (hf : ProfilePower l U f a) (hw : ScalarPower l U (fun i => ‖w i‖) b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+w i)-f i (x-w i)) (a+b) := by
  have hw' : ScalarPower l U (fun i => ‖-w i‖) b := by simpa only [norm_neg] using hw
  convert (hf.fixed_step hU hw hb).sub (hf.fixed_step hU hw' hb) using 1
  funext i x
  simp only [profileStep,Pi.sub_apply,sub_eq_add_neg]
  abel

end KAM.III.History.Loud
