import KAM.III.RationalSignedPair
import KAM.III.RationalActualLabels

noncomputable section
namespace KAM.III
open Classical Filter KAM.I KAM.I.Strip

theorem rational_near_law {ω C K Creg : ℝ} {hw : Irrational ω}
    (d : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    Cells.NearLaw d C K Creg := by
  obtain ⟨Kχ,hKχ,hχB,hχD,hχLip⟩ := rationalCutoff_analytic_data
  let a := rational_near_parameters C K Kχ
  have hReady := (Flow.next_top d).eventually (rational_near_ready_late C K Kχ hC)
  have hP := (Flow.next_top d).eventually (eventually_gt_atTop (1:ℝ))
  unfold Cells.NearLaw
  filter_upwards [hReady,hP] with j hR hp
  intro L ell t u v Jt Jd scale actual slow
  let ready : RationalNearReady (d.P (j+1)) C K Kχ a := Classical.choice hR
  have hU₂ : (d.P (j+1):ℝ) ≤ 2*(d.U (j+1):ℝ)^2 := by exact_mod_cast (d.P_bounds (j+1)).2
  have hlaw : RationalLabelLaw (d.P (j+1)) (d.U (j+1)) :=
    fun _ hq => rational_actual_small_label d j ready.labels hq scale.mesh_lo
  have hL' := (rational_pair_carrier_bounds scale hp).2.1
  obtain ⟨F,hu,hf,hf₁,hs,ht⟩ := slow
  subst u
  have hlaw' : RationalIntervalLaw (axisPrefix ω F ⌊(d.P (j+1):ℝ)^(0.49999:ℝ)⌋₊)
      v Jd (d.P (j+1)) (d.U (j+1)) L a.M rationalCutoff := by
    intro ν z s w γ n₀ a₀ b₀ data
    exact rationalIntervalValue_bound d reg j hf hf₁ hs ht actual.physical
      (Nat.cast_nonneg L) hL' ready.M_lo ready.interval_e ready.interval_c₀ ready.interval_c₁
      ready.interval_t₀ ready.interval_t₁ ready.interval_late ready.interval_late₁ ready.interval_ret
      hKχ ready.interval_var rationalCutoff (fun _ => rationalCutoff_zero) (fun _ => rationalCutoff_one)
      hχB hχLip data
  exact rational_signed_pair scale actual hp hU₂ ready (zero_le_one.trans hK) hKχ hχB hχD hlaw hlaw'

end KAM.III