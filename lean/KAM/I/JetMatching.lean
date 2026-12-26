import KAM.I.JetNonresonance

/-! Recover formal recurrences by testing a real analytic solution on the
positive radius. Only nonzero Fourier coordinates of the equation are used. -/
open Filter Topology
namespace KAM.I.Jet
open Strip
variable {n : ℕ} {F G : Family} {a b : Coeffs} {i : ℤ}

theorem Expansion.coordinate_limit (h : Expansion 0 (n+1) F a) (i : ℤ) :
    Tendsto (fun t => F t i) (𝓝[>] 0) (𝓝 (a 0 i)) := by
  cases h with
  | @step _ _ U _ _ hU he =>
    obtain ⟨B,hB⟩ := hU.bounded
    have ht : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).mul_const B)
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    have hp : 0 < t := ht
    obtain ⟨hm,hb⟩ := hB t hp (le_of_lt ht')
    rw [dist_eq_norm,he t hp (le_of_lt ht'),Pi.add_apply,add_sub_cancel_left,
      Pi.smul_apply,norm_smul,norm_z hp]
    exact mul_le_mul_of_nonneg_left (by simpa [mass] using (hm.coeff i).trans hb) hp.le

theorem Expansion.coordinate_match (h : Expansion 0 n F a) (h' : Expansion 0 n G b)
    {d : ℂ} (he : ∀ t, 0 < t → t ≤ 1 → d * F t i = G t i)
    (j : ℕ) (hj : j < n) : d * a j i = b j i := by
  induction n generalizing F G a b j with
  | zero => omega
  | succ n ih =>
    have he0 : d * a 0 i = b 0 i := by
      apply tendsto_nhds_unique ((h.coordinate_limit i).const_mul d)
      apply (h'.coordinate_limit i).congr'
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
      exact (he t ht (le_of_lt ht')).symm
    cases j with
    | zero => exact he0
    | succ j =>
      cases h with
      | @step _ _ R _ _ hr er =>
        cases h' with
        | @step _ _ S _ _ hs es =>
          refine ih hr hs ?_ j (by omega)
          intro t ht ht'
          have hh := he t ht ht'
          rw [er t ht ht',es t ht ht',Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
            smul_eq_mul,smul_eq_mul,mul_add,he0,add_right_inj,mul_left_comm] at hh
          exact mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0) hh

theorem Expansion.to_recurrence {ω : ℝ} {s : Finset ℤ} {f : Seq}
    (h : Expansion 0 (n+1) F a) (ha : a 0 = 0) (hf : Supported s f)
    (he : ∀ t, 0 < t → t ≤ 1 → ∀ k, k ≠ 0 →
      delta ω (F t) k = (t:ℂ) * Strip.compose f (F t) k) :
    Recurrence ω s f n a := by
  have hc := h.drop.compose le_rfl ha hf
  cases h with
  | @step _ _ R _ _ hr er =>
    refine ⟨ha,?_⟩
    intro j hj k hk
    apply hr.coordinate_match hc (d := divisor ω k) (i := k) _ j hj
    intro t ht ht'
    have h := he t ht ht' k hk
    rw [delta_coeff,er t ht ht',ha,zero_add,Pi.smul_apply,smul_eq_mul,mul_left_comm] at h
    rw [er t ht ht',ha,zero_add]
    exact mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0) h

theorem Expansion.centered (h : Expansion 0 (n+1) F a)
    (he : ∀ t, 0 < t → t ≤ 1 → F t 0 = 0) (j : ℕ) (hj : j ≤ n) : a j 0 = 0 := by
  have h0 := h.coordinate_match (expansion_zero 0 (n+1)) (i := 0) (d := 1)
    (fun t ht ht' => by rw [one_mul,he t ht ht']; rfl) j (Nat.lt_succ_of_le hj)
  simpa using h0

end KAM.I.Jet
