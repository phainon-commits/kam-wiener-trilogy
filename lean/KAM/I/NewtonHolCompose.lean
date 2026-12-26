import KAM.I.NewtonHol

/-! Exponentials and composition on an open set of complex parameters. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {S : Set ℂ} {r s M N : ℝ} {f g : ℂ → Strip.Seq}

theorem Hol.scale (hf : Hol S f) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c S) :
    Hol S (fun z => c z • f z) := fun k => hc.mul (hf k)

theorem Bound.const_scale (hf : Bound S r M f) (c : ℂ) :
    Bound S r (‖c‖ * M) (fun z => c • f z) := by
  intro z hz
  obtain ⟨h,h'⟩ := hf z hz
  have hh := h.scale c
  exact ⟨hh.1,hh.2.trans_le (mul_le_mul_of_nonneg_left h' (norm_nonneg _))⟩

theorem Bound.power (hf : Bound S r M f) (hr : 0 ≤ r) (n : ℕ) :
    Bound S r (M^n) (fun z => Strip.power (f z) n) := by
  intro z hz
  obtain ⟨h,h'⟩ := hf z hz
  have hh := h.power_bound hr n
  exact ⟨hh.1,hh.2.trans (pow_le_pow_left₀ (size_nonneg _ _) h' n)⟩

theorem Hol.powers (hf : Hol S f) (ho : IsOpen S) (hr : 0 < r) (h : Bound S r M f)
    (n : ℕ) : Hol S (fun z => power (f z) n) := by
  induction n with
  | zero => exact fun k => differentiableOn_const _
  | succ n ih => exact ih.convolve hf ho hr (h.power hr.le n) h

theorem Hol.exponential (hf : Hol S f) (ho : IsOpen S) (hr : 0 < r)
    (h : Bound S r M f) : Hol S (fun z => expSeq (f z)) := by
  intro i
  have h₁ (n : ℕ) : Hol S (fun z => expTerm (f z) n) :=
    (hf.powers ho hr h n).scale (differentiableOn_const _)
  apply Complex.differentiableOn_tsum_of_summable_norm
    (NormedSpace.expSeries_div_hasSum_exp M).summable (fun n => h₁ n i) ho
  intro n z hz
  have h₂ := ((h.power hr.le n).const_scale ((n.factorial:ℂ)⁻¹)).uniform hr.le z hz i
  rw [norm_inv, Complex.norm_natCast, inv_mul_eq_div] at h₂
  exact h₂

theorem Bound.exponential (h : Bound S r M f) (hr : 0 ≤ r) :
    Bound S r (Real.exp M) (fun z => expSeq (f z)) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := h z hz
  have hh := h₁.exp_bound hr
  exact ⟨hh.1,hh.2.trans (Real.exp_le_exp.mpr h₂)⟩

theorem Hol.comp_term (hf : Hol S f) (hg : Hol S g) (ho : IsOpen S) (hr : 0 < r)
    (hs : r ≤ s) (h₁ : Bound S s M f) (h₂ : Bound S r N g) (k : ℤ) :
    Hol S (fun z => compTerm (f z) (g z) k) := by
  have h₃ : Hol S (fun z => spike k (f z k)) := by
    intro i
    by_cases hi : i = k
    · simpa [spike,hi] using hf k
    · simp [spike,hi,differentiableOn_const]
  have h₄ : Bound S r M (fun z => spike k (f z k)) := by
    intro z hz
    refine ⟨mem_spike _ _ _,?_⟩
    rw [size_spike]
    exact (((h₁.narrow hs) z hz).1.coeff k).trans (((h₁.narrow hs) z hz).2)
  have h₅ := h₂.const_scale (mode k)
  have h₆ := (hg.scale (differentiableOn_const (mode k))).exponential ho hr h₅
  exact h₃.convolve h₆ ho hr h₄ (h₅.exponential hr.le)

theorem Hol.composed (hf : Hol S f) (hg : Hol S g) (ho : IsOpen S) (hr : 0 < r)
    (h₁ : Bound S s M f) (h₂ : Bound S r N g) (hn : 0 ≤ N) (hs : r + N < s) :
    Hol S (fun z => compose (f z) (g z)) := by
  have ht := hf.comp_term hg ho hr (by linarith : r ≤ s) h₁ h₂
  intro i
  apply Complex.differentiableOn_tsum_of_summable_norm
    ((inverse_weight_sum (sub_pos.mpr hs)).mul_right M) (fun k => ht k i) ho
  intro k z hz
  obtain ⟨hm,hb⟩ := (h₂ z hz).1.comp_term hr.le (f z) k
  have hh := ((hm.restrict hr.le).1.coeff i).trans ((hm.restrict hr.le).2.trans hb)
  rw [mass,weight_real,one_mul] at hh
  refine hh.trans ?_
  rw [← div_eq_inv_mul, le_div_iff₀' (weight_pos _ _), mass, ← mul_assoc,
    ← weight_split]
  refine le_trans ?_ (((h₁ z hz).1.coeff k).trans (h₁ z hz).2)
  exact mul_le_mul_of_nonneg_right (weight_mono (by linarith [(h₂ z hz).2]) k) (norm_nonneg _)

end KAM.I.Newton
