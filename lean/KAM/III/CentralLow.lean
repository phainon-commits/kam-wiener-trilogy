import KAM.III.BandJets
import KAM.III.RelativeBand
import KAM.III.CentralBase
import KAM.III.Positive
import KAM.II.TransferPhase
import KAM.II.TransferResidue

/-! The first part of the central window, for the actual nonlinear lift. -/
noncomputable section
namespace KAM.III
open I I.Strip II II.Packet KAM.III.Positive
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω C : ℝ} {hw : Irrational ω} {L N P : ℕ} {F u : Strip.Seq}

theorem central_sum (hP : 0 < P) (hu : Mem 0 u) (L : ℕ) :
    centralMass P L u ≤ ∑' j : ℤ, ‖u (row P 0 j)‖ := by
  let v := fun i : ℤ => if i%(P:ℤ)=(0:ℤ)%(P:ℤ) then ‖u i‖ else 0
  have hv (i) : 0 ≤ v i := by unfold v; split <;> positivity
  have ht : Summable v := Summable.of_nonneg_of_le hv
    (fun i => by unfold v; split <;> simp) (hu.abs_summable le_rfl)
  unfold centralMass row
  rw [← tsum_residue P hP 0 (fun i => ‖u i‖)]
  refine le_trans ?_ (ht.sum_le_tsum (central P L) (fun i _ => hv i))
  apply Finset.sum_le_sum
  intro i hi
  rw [Int.zero_emod,if_pos (Int.emod_eq_zero_of_dvd (central_mem.mp hi).2)]

theorem carrier_coefficient (hu : Mem 0 u) (hr : RealSeq u) (L : ℕ) (i : ℤ) :
    carrier (L:ℤ) u i = coefficient (Shell.realLift u) (fun _ => 1) L i := by
  rw [← (mem_carrier hu le_rfl (L:ℤ)).fourier le_rfl,coefficient]
  apply intervalIntegral.integral_congr
  intro x _
  change eval (carrier (L:ℤ) u) x * conj (wave i x) = integrand _ _ _ _ x
  rw [integrand,Complex.ofReal_one,one_mul,wave_flip i (Complex.conj_ofReal x)]
  congr 1
  rw [eval_carrier hu _ (by simp),waveR,Complex.ofReal_mul,Complex.ofReal_natCast,
    Shell.axis_embedding hr]
  unfold wave mode
  congr 1
  push_cast
  ring

theorem on_axis {ρ : ℝ} (hu : Newton.Solution ω ρ F u) (hρ : 0 ≤ ρ) :
    Newton.Solution ω 0 F u :=
  ⟨hu.normalized,(hu.mem.restrict hρ).1,(hu.deriv.restrict hρ).1,
    (hu.deriv.restrict hρ).2.trans hu.small,fun z hz => hu.exact_eq z (hz.trans hρ)⟩

theorem low_field (hp : 0 < P) (hL : (L:ℝ) ≤ (P:ℝ)^(1.505-b₀))
    (hu : Newton.Solution ω 0 F u) (hr : RealSeq u)
    (hd : Mem 0 (Transfer.second u)) (hC : 0 ≤ C)
    (hb : size 0 (Transfer.second u) ≤ C * (P:ℝ)^(0.495:ℝ)) :
    centralMass P L (carrier (L:ℤ) u) ≤ 1+(1536+90*unitSlope*C)*residualScale P := by
  have hc := mem_carrier hu.mem le_rfl (L:ℤ)
  refine (central_sum hp hc L).trans ?_
  simp_rw [carrier_coefficient hu.mem hr]
  refine constant_amplitude_low (dd := fun x => (eval (Transfer.second u) x).re)
    (Shell.axis_lift_deriv hu) ?_ ?_ hp hL hC ?_
  · intro x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (Shell.deriv_at_axis hu.deriv hd x)).const_add 1
  · intro x
    simp only [Shell.realLift,Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
    ring
  · intro x
    exact (Complex.abs_re_le_norm _).trans ((hd.eval_bound (by simp)).trans hb)

theorem low_central (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hp : h.P j ≤ L) (hq : L ≤ h.Q j)
    (hL : (L:ℝ) ≤ (h.P j:ℝ)^(1.505-b₀)) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (ht : ‖f‖ ≤ 1) (he : proj L f = f) :
    centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      1+(1536+90*unitSlope*Bands.D 2)*residualScale (h.P j) := by
  have hp₀ : 0 < h.P j := SparsePairs.den_pos hw _
  have hl := hp₀.trans_le hp
  have ha := (Bands.two_lift h reg j hf hq).1
  rw [he] at ha
  obtain ⟨hv,hv'⟩ := ha.1.restrict (Relative.width_pos hl).le
  have hu := (finite_prefix reg hw (le_refl (0:ℝ)) hl hf he).1
  refine low_field hp₀ hL (on_axis hu (by positivity)) (Jet.unpack_real _ _).2 hv
    (Bands.D_pos _).le ?_
  exact (hv'.trans ha.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)

end KAM.III
