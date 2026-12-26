import KAM.III.PairLoudBasicScales
import KAM.III.PairQuietFinal
import KAM.III.PairQuietLaws
import KAM.III.RationalSignedPair

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Lattice Filter

theorem Realization.quiet_near_realized {ω C R : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (hR : 1 ≤ R) : QuietNearLaw ω C R := by
  obtain ⟨Kχ,hKχ,hχB,hχD,hχLip⟩ := rationalCutoff_analytic_data
  let a := rational_near_parameters quietEndpointCost R Kχ
  have hReady := blocks_P_tendsto.eventually
    (rational_near_ready_late quietEndpointCost R Kχ quiet_endpoint_ge)
  have hLate := blocks_P_tendsto.eventually (eventually_gt_atTop (1:ℝ))
  unfold QuietNearLaw
  filter_upwards [quiet_labels_eventually,hReady,hLate] with j hl ⟨ready⟩ hp hquiet
  dsimp only
  intro L ell F ξ J B scale _ actual src
  have hL := rational_pair_carrier_bounds scale hp
  have hInterval {U₀ : Seq} (hsrc : Cells.SlowSource ω (blocks j).P.curr C U₀) :
      RationalIntervalLaw U₀ (keep (blocks j).U.curr ξ) B
        (blocks j).P.curr (blocks j).U.curr L a.M rationalCutoff := by
    intro ν z s w γ n₀ u v data
    obtain ⟨f,heq,hf,hf₁,hsmall,ht₀⟩ := hsrc
    subst U₀
    exact quiet_rationalIntervalValue_bound h reg j hquiet hf hf₁ hsmall ht₀ actual.physical
      (Nat.cast_nonneg L) hL.2.1 ready.M_lo ready.interval_e ready.interval_c₀ ready.interval_c₁
      ready.interval_t₀ ready.interval_t₁ ready.interval_late ready.interval_late₁ ready.interval_ret
      hKχ ready.interval_var rationalCutoff (fun _ => rationalCutoff_zero) (fun _ => rationalCutoff_one)
      hχB hχLip data
  exact rational_signed_pair scale actual hp (Loud.Block.P_le_twice_square (blocks j)) ready
    (zero_le_one.trans hR) hKχ hχB hχD (hl hquiet) (hInterval src)

/-- The quiet history uses the rational comparison for its actual prehistory. -/
theorem Realization.quiet_certificate {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) : QuietCertificate hw :=
  h.quiet_certificate_with_near reg (fun _ => h.quiet_near_realized reg)

end KAM.III.History
