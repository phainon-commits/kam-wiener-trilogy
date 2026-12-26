import KAM.III.PairLoudDescend
import KAM.III.PairLoudCertificate

noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X)

theorem force_sequence_to_Wiener {ω r : ℝ} {u d F : ℝ → ℝ} {a : Seq} {A : ℝ}
    (hr : 0 ≤ r) (hu : Continuous u) (hd : Continuous d) (hdu : ∀ x, HasDerivAt u (d x) x)
    (hp : Function.Periodic u 1) (hdp : Function.Periodic d 1)
    (hF : Continuous F) (hFp : Function.Periodic F 1)
    (he : ∀ x, F (x+u x) = u (x+ω)+u (x-ω)-2*u x)
    (hmem : Wiener.Mem (Wiener.weight r) a) (hsize : Wiener.size (Wiener.weight r) a ≤ A)
    (hfit : ∀ x : ℝ, eval a x = (F x:ℂ)) :
    ∃ f : X, ‖f‖ ≤ A ∧ Shell.realForce (Jet.unpack r f)=F := by
  have h₀ : Strip.Mem 0 a := by
    unfold Strip.Mem Strip.mass
    refine hmem.of_nonneg_of_le (fun x => mul_nonneg (Strip.weight_pos 0 x).le (norm_nonneg _)) (fun x => ?_)
    rw [Strip.weight_real,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one hr x)
  have hreal : RealSeq a := h₀.real_of_eval le_rfl (fun x => by rw [hfit]; rfl)
  have hmean := Jet.force_mean ω hu hd hp hdp hdu hF hFp he
  have hzero : a 0=0 := by
    rw [← h₀.integral_eval le_rfl]
    simp_rw [hfit]
    rw [intervalIntegral.integral_ofReal,hmean,Complex.ofReal_zero]
  obtain ⟨f,hf⟩ := Shell.to_real hmem hreal hzero
  refine ⟨f,?_,?_⟩
  · rwa [Jet.unpack_norm r f,hf]
  · funext x
    unfold Shell.realForce
    rw [hf,hfit,Complex.ofReal_re]

end KAM.III.History.Loud
