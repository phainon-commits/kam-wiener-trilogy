import KAM.II.PureOscillatory
import KAM.I.FourierRebuild

noncomputable section
namespace KAM.II.Pure
open I I.Strip MeasureTheory Set
open scoped ComplexConjugate

def oscillatoryConst : ℝ := Real.pi + (2+Real.pi)/‖mode 1‖

theorem oscillatoryConst_pos : 0 < oscillatoryConst := by
  unfold oscillatoryConst
  positivity

/-- Integrating the square modulus against the indicator of one arc
converts the local second-derivative estimate into a global Fourier mass lower bound. -/
theorem arc_mass (a b μ K : ℝ) (hab : a < b) (hμ : 0 < μ) (hK : 0 ≤ K)
    (ψ d dd : ℝ → ℝ) (hψ : ∀ x, HasDerivAt ψ (d x) x)
    (hd : ∀ x, HasDerivAt d (dd x) x) (hdd : Continuous dd)
    (hcurv : ∀ x, |dd x| ≤ K) (hl : ∀ x ∈ Icc a b, μ^2 ≤ dd x)
    (hp : Function.Periodic (fun x => Packet.waveR (ψ x)) 1) :
    Summable (fun j : ℤ => ‖Packet.packetFourier ψ j‖) ∧
      (b-a)*μ/oscillatoryConst ≤ ∑' j : ℤ, ‖Packet.packetFourier ψ j‖ := by
  let E : ℝ → ℂ := fun x => Packet.waveR (ψ x)
  let F := Packet.packetFourier ψ
  have hE : Continuous E := continuous_iff_continuousAt.mpr
    (fun x => (Packet.waveR_deriv (hψ x)).continuousAt)
  have hS := (Packet.phase_residue_bound ψ d dd K 1 0 (by decide) hK
    hψ hd hdd hcurv hp).1
  have hs : Summable (fun j : ℤ => ‖F j‖) := by simpa [F] using hS
  have hm : Mem 0 F := by
    change Summable (fun j : ℤ => Strip.weight 0 j * ‖F j‖)
    simpa [Strip.weight] using hs
  have hE₀ : I.Smooth.coeff E = F := by
    funext j
    unfold I.Smooth.coeff E F Packet.packetFourier
    simp only [mul_comm]
  have hEX (x : ℝ) : eval F x = E x := by
    have hmE : Mem 0 (I.Smooth.coeff E) := hE₀.symm ▸ hm
    simpa only [hE₀] using I.Smooth.rebuild hE hp hmE x
  have hwave (x : ℝ) : ‖E x‖ = 1 := Packet.waveR_norm _
  have hbound (j : ℤ) :
      ‖∫ x in a..b, wave (-j) x*E x‖ ≤ oscillatoryConst/μ := by
    let p : ℝ → ℝ := fun x => ψ x-(j:ℝ)*x
    have hp' (x : ℝ) : HasDerivAt p (d x-(j:ℝ)) x := by
      simpa only [p,Pi.sub_apply,mul_one] using! (hψ x).sub ((hasDerivAt_id' x).const_mul (j:ℝ))
    have hd' (x : ℝ) : HasDerivAt (fun x => d x-(j:ℝ)) (dd x) x := (hd x).sub_const _
    have h := phase_arc a b μ hab.le hμ p (fun x => d x-(j:ℝ)) dd hp' hd' hdd hl
    have he (x : ℝ) : Packet.waveR (p x) = wave (-j) x*E x := by
      unfold p E
      rw [sub_eq_add_neg,Packet.waveR_add,← neg_mul,← Int.cast_neg,Packet.waveR_cast_mul,mul_comm]
    simpa only [he,oscillatoryConst] using h
  let A (j : ℤ) (x : ℝ) : ℂ := conj (F j) * (wave (-j) x*E x)
  have hc (j : ℤ) : Continuous (A j) :=
    continuous_const.mul ((wave_continuous (-j)).mul hE)
  have hsum : HasSum (fun j => ∫ x in a..b, A j x) (∫ _x in a..b, (1:ℂ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => ‖F j‖) (fun j => (hc j).aestronglyMeasurable)
    · intro j
      exact .of_forall (fun x _ => by simp [A,wave_real,hwave])
    · exact .of_forall (fun _ _ => hs)
    · exact intervalIntegrable_const
    · refine .of_forall ?_
      intro x _
      have h := (hm.terms (z := x) (by simp)).of_norm.hasSum
      change HasSum (fun j : ℤ => F j*wave j x) (eval F x) at h
      rw [hEX x] at h
      have h' := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum h
      have h'' := h'.mul_right (E x)
      change HasSum (fun j : ℤ => conj (F j*wave j x)*E x) (conj (E x)*E x) at h''
      have hOne : conj (E x)*E x = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hwave]
        norm_num
      simpa only [A, map_mul, ← wave_flip _ (Complex.conj_ofReal x),
        hOne,mul_assoc] using h''
  have hn (j : ℤ) : ‖∫ x in a..b, A j x‖ ≤ (oscillatoryConst/μ)*‖F j‖ := by
    unfold A
    rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_conj,mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
  have hDom := hs.mul_left (oscillatoryConst/μ)
  have hLn := hDom.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  have hM : (b-a) ≤ (oscillatoryConst/μ)*(∑' j, ‖F j‖) := by
    calc
      _ = ‖∫ _x in a..b, (1:ℂ)‖ := by
        rw [intervalIntegral.integral_const,Complex.real_smul,mul_one]
        rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
      _ = ‖∑' j, ∫ x in a..b, A j x‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' j, ‖∫ x in a..b, A j x‖ := norm_tsum_le_tsum_norm hLn
      _ ≤ _ := by rw [← tsum_mul_left]; exact hLn.tsum_le_tsum hn hDom
  refine ⟨hs,(div_le_iff₀ oscillatoryConst_pos).2 ?_⟩
  have hh : b-a ≤ oscillatoryConst*(∑' j, ‖F j‖)/μ :=
    hM.trans_eq (by ring)
  exact ((le_div_iff₀ hμ).1 hh).trans_eq (mul_comm _ _)

end KAM.II.Pure



