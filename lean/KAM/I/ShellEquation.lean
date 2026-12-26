import KAM.I.ShellSummable
import KAM.I.WienerProject

/-! The equation persists in the real limit, including for a non-polynomial force. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open scoped ComplexConjugate

variable {ω τ γ C r p : ℝ} {f v : Strip.Seq} {z : ℂ}

theorem cut_eval_limit (hf : Mem 0 f) {x : ℝ} {X : ℕ → ℝ} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => eval (cut (n+1) f) (X n)) atTop (𝓝 (eval f x)) := by
  have h (n : ℕ) (i : ℤ) :
      |(i:ℝ)| ≤ level n ↔ i ∈ Wiener.indices (2^n) := by
    rw [Wiener.mem_indices,level]
    have h₀ : |i| ≤ (2:ℤ)^n ↔ i.natAbs ≤ 2^n := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Iff.rfl
    exact_mod_cast h₀
  have he (n : ℕ) : eval (cut (n+1) f) (X n) =
      ∑ i ∈ Wiener.indices (2^n), f i * wave i (X n) := by
    rw [eval,tsum_eq_sum (s := Wiener.indices (2^n))]
    · exact Finset.sum_congr rfl fun i hi => by simp [cut,h n i,hi]
    intro i hi
    simp [cut,h n i,hi]
  have hp : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hj := Wiener.indices_cofinal.comp hp
  have hu := tendstoUniformly_tsum (f := fun i (y : ℝ) => f i * wave i y)
    (hf.abs_summable le_rfl) (fun i y => by simp [wave_real])
  have ht := (hf.continuous_eval le_rfl).continuousAt.tendsto.comp hx
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hj.eventually (Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)),
    Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with n hn hm
  have h₁ := hn (X n)
  rw [he]
  exact (dist_triangle _ (eval f (X n)) _).trans_lt
    ((add_lt_add (dist_comm _ _ |>.trans_lt h₁) hm).trans_eq (by ring))

theorem Regime.equation (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (hp : 0 ≤ p) (hv : Converges p (branch ω τ C r f z) v) :
    Solution ω 0 (z • f) v ∧ RealSeq v := by
  let U := fun n => branch ω τ C r f z (n+1)
  have hu n := (h.next d hz n).1.solution
  have hr (n) : RealSeq (U n) :=
    (h.at_level d (hz.allowed (n+1))).2 (Complex.conj_eq_iff_im.mpr hz.1)
  have ht (k) : Tendsto (fun n => U n k) atTop (𝓝 (v k)) :=
    (hv.coeff hp k).comp (tendsto_add_atTop_nat 1)
  have hreal : RealSeq v := fun i =>
    tendsto_nhds_unique (ht (-i)) ((continuous_star.continuousAt.tendsto.comp (ht i)).congr
      (fun n => (hr n i).symm))
  have hder := closed_bound (ρ := 0) (u := fun n => D (U n)) (f := D v)
    (fun k => (ht k).const_mul (mode k))
    (fun n => ((hu n).deriv.restrict (radius_pos (level_pos n)).le).1)
    (fun n => ((hu n).deriv.restrict (radius_pos (level_pos n)).le).2.trans (hu n).small)
  refine ⟨⟨?_,(real_cost hp hv.1).1,hder.1,hder.2,?_⟩,hreal⟩
  · exact tendsto_nhds_unique (ht 0) (tendsto_const_nhds.congr
      (fun n => (hu n).normalized.symm))
  intro w hw
  have hl (q : ℂ) (hq : q.im = 0) : Tendsto (fun n => Newton.lift (U n) q)
      atTop (𝓝 (Newton.lift v q)) := by
    have hq' : (q.re:ℂ) = q := by apply Complex.ext <;> simp [hq]
    have hh := (hv.eval_real hp q.re).comp (tendsto_add_atTop_nat 1)
    rw [hq'] at hh
    exact hh.const_add q
  have hw₀ := abs_nonpos_iff.mp hw
  have hl₀ := hl w hw₀
  have ha (u : Strip.Seq) (hur : RealSeq u) :
      ((Newton.lift u w).re:ℂ) = Newton.lift u w := by
    have hw' : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hw₀]
    have h₁ := hur.eval_real w.re
    rw [hw'] at h₁
    rw [Newton.lift,Complex.add_re,Complex.ofReal_add,hw',h₁]
  have hf := (real_cost (by linarith [h.smooth,h.tau]) d.mem).1
  have hb := cut_eval_limit hf (Complex.continuous_re.continuousAt.tendsto.comp hl₀)
  change Tendsto (fun n => eval (cut (n+1) f) ((Newton.lift (U n) w).re:ℂ))
    atTop (𝓝 (eval f ((Newton.lift v w).re:ℂ))) at hb
  simp_rw [fun n => ha (U n) (hr n),ha v hreal] at hb
  rw [Flux.defect,eval_scale]
  have hh := (((hl (w+ω) (by simp [hw₀])).add (hl (w-ω) (by simp [hw₀]))).sub
    (hl₀.const_mul 2)).sub (hb.const_mul z)
  apply tendsto_nhds_unique hh
  apply tendsto_const_nhds.congr
  intro n
  have he := (hu n).exact_eq w (hw.trans (radius_pos (level_pos n)).le)
  rw [Flux.defect,eval_scale] at he
  exact he.symm

end KAM.I.Shell
