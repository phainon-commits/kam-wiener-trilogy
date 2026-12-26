import KAM.III.PairCubicLaw
import KAM.III.PairQuietPoisson
import KAM.I.JetMean

/-! From a constructed real lift to the unique genuine physical response. -/
noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Profile Filter
open Wiener (X proj)

def displacementMean (H : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, H x-x
def normalize (H : ℝ → ℝ) (x : ℝ) : ℝ := H (x-displacementMean H)

theorem normalize_solution {ω : ℝ} {F H : ℝ → ℝ} (hc : Continuous H)
    (hp : ∀ x, H (x+1)=H x+1)
    (he : ∀ x, H (x+ω)+H (x-ω)-2*H x=F (H x)) :
    LiftSolution ω F (normalize H) := by
  have hC : Continuous fun x => H x-x := hc.sub continuous_id
  have hP : Function.Periodic (fun x => H x-x) 1 := by
    intro x
    dsimp only
    rw [hp]
    ring
  refine ⟨hc.comp (continuous_id.sub continuous_const),?_,?_,?_⟩
  · intro x
    unfold normalize
    rw [show x+1-displacementMean H=x-displacementMean H+1 by ring,hp]
  · intro x
    unfold normalize
    rw [show x+ω-displacementMean H=x-displacementMean H+ω by ring,
      show x-ω-displacementMean H=x-displacementMean H-ω by ring,he]
  · have hfun : (fun x => normalize H x-x) =
        fun x => (H (x-displacementMean H)-(x-displacementMean H))-displacementMean H := by
      funext x
      unfold normalize
      ring
    have hCS : Continuous fun x => H (x-displacementMean H)-(x-displacementMean H) :=
      hC.comp (continuous_id.sub continuous_const)
    rw [hfun,intervalIntegral.integral_sub (hCS.intervalIntegrable _ _)
      ((continuous_const : Continuous fun _ : ℝ => displacementMean H).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const,sub_zero,one_smul]
    simp_rw [sub_eq_add_neg _ (displacementMean H)]
    rw [mean_shift hC hP]
    simp [displacementMean]

theorem full_axis {ω τ γ C r : ℝ} {f : X} (a : Assumptions ω τ γ r 0)
    (h : Shell.Regime ω τ γ C r) (hf : ‖f‖ ≤ Shell.small τ C r) :
    Solution ω 0 (Jet.unpack r f) (axis ω r 0 f) := by
  let t := Shell.small τ C r
  let x := t⁻¹ • f
  have ht : 0 < t := Shell.small_pos τ h.positive r
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = t⁻¹ • f by rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using hf)
  have hz : Shell.RealParameter τ C r (t:ℂ) :=
    ⟨rfl,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]⟩
  have hd := Shell.from_unit r x hx
  obtain ⟨u,hu⟩ := h.endpoint hd hz
  have hR : 0 ≤ r-2*τ := by linarith only [h.smooth]
  obtain ⟨hU,hReal⟩ := h.equation hd hz hR hu
  have hF : (t:ℂ) • Jet.unpack r x = Jet.unpack r f := by
    rw [← Shell.real_scalar,show t • x=f from smul_inv_smul₀ ht.ne' f]
  change Solution ω 0 ((t:ℂ) • Jet.unpack r x) u at hU
  rw [hF] at hU
  have hm : Wiener.Mem (Wiener.weight 0) u := by
    change Summable (fun i => Wiener.weight 0 i*‖u i‖)
    simpa [Wiener.weight] using hU.mem.abs_summable le_rfl
  have ha := Shell.actual_identify a.irr le_rfl hU hReal hm
  rw [axis,ha]
  exact hU

theorem genuine_lift {ω C : ℝ} {f : X} (a : Assumptions ω 2 1 r 0)
    (reg : Shell.Regime ω 2 1 C r) (hf : ‖f‖ ≤ Shell.small 2 C r)
    {H : ℝ → ℝ} (hc : Continuous H) (hp : ∀ x, H (x+1)=H x+1)
    (he : ∀ x, H (x+ω)+H (x-ω)-2*H x=Shell.realForce (Jet.unpack r f) (H x)) :
    normalize H = Shell.realLift (axis ω r 0 f) := by
  have hS := full_axis a reg hf
  exact LiftSolution.unique a.irr (Shell.axis_solution hS (Jet.unpack_real _ _).2)
    (Shell.axis_increasing hS).1 (normalize_solution hc hp he)

theorem wave_phase_periodic {H : ℝ → ℝ} (hp : ∀ x, H (x+1)=H x+1) (L : ℤ) :
    Function.Periodic (fun x : ℝ => wave L (H x)) 1 := by
  intro x
  dsimp only
  rw [hp,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]

theorem normalize_coeff {H : ℝ → ℝ} (hp : ∀ x, H (x+1)=H x+1) (L i : ℤ) :
    ‖unitCoeff (fun x : ℝ => wave L (normalize H x)) i‖ =
      ‖unitCoeff (fun x : ℝ => wave L (H x)) i‖ := by
  unfold normalize
  simp_rw [sub_eq_add_neg]
  rw [coeff_shift_periodic (wave_phase_periodic hp _) (-displacementMean H),norm_mul,wave_real,one_mul]

theorem genuine_coeff {ω C : ℝ} {f : X} (a : Assumptions ω 2 1 r 0)
    (reg : Shell.Regime ω 2 1 C r) (hf : ‖f‖ ≤ Shell.small 2 C r)
    {H : ℝ → ℝ} (hc : Continuous H) (hp : ∀ x, H (x+1)=H x+1)
    (he : ∀ x, H (x+ω)+H (x-ω)-2*H x=Shell.realForce (Jet.unpack r f) (H x))
    (L i : ℤ) :
    ‖carrier L (axis ω r 0 f) i‖ = ‖unitCoeff (fun x : ℝ => wave L (H x)) i‖ := by
  have hS := full_axis a reg hf
  have hG := genuine_lift a reg hf hc hp he
  have hh := (mem_carrier hS.mem le_rfl L).fourier le_rfl i
  simp_rw [Profile.wave_conjugate] at hh
  change unitCoeff (fun x : ℝ => eval (carrier L (axis ω r 0 f)) x) i = _ at hh
  have hF : (fun x : ℝ => eval (carrier L (axis ω r 0 f)) x) =
      fun x : ℝ => wave L (normalize H x) := by
    funext x
    have hReal : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
    rw [hG,Shell.axis_embedding hReal,eval_carrier hS.mem _ (by simp)]
  rw [hF] at hh
  rw [← hh,normalize_coeff hp]

end KAM.III.History.Loud
