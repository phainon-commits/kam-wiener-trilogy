import KAM.I.JetCriteria

/-! Sharpness as a uniform estimate, including nonintegral exponents. -/
noncomputable section
namespace KAM.I.Jet
open Strip Filter Topology
open Wiener (X)

def UniformRows (τ s : ℝ) (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ, Irrational ω → 0 < gamma ω τ →
    ∃ Q, RowResult ω (2*τ+n+s) s n Q ∧
      polyNorm Q ≤ C*((gamma ω τ)⁻¹)^(2*(n+1))

def SharpRows (τ s : ℝ) (n : ℕ) : Prop :=
  Tendsto (fun m : ℕ => gamma (nearZero m) τ) atTop (𝓝 0) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
      Irrational (nearZero m) ∧ 0 < gamma (nearZero m) τ ∧
      ∃ Q, RowResult (nearZero m) (2*τ+n+s) s n Q ∧
        c*((gamma (nearZero m) τ)⁻¹)^(2*(n+1)) ≤ polyNorm Q ∧
        polyNorm Q ≤ C*((gamma (nearZero m) τ)⁻¹)^(2*(n+1))

variable {τ s p : ℝ} {n : ℕ}

theorem UniformRows.sharp (u : UniformRows τ s n) (hτ : 1 ≤ τ) (hs : 0 ≤ s) :
    SharpRows τ s n := by
  obtain ⟨C,hC,h⟩ := u
  have ht : 0 ≤ τ := zero_le_one.trans hτ
  obtain ⟨hl,c,hc,hf⟩ := sharp_polyNorm τ (2*τ+n+s) hτ (by positivity) n
  refine ⟨hl,c,C,hc,hC,fun m hm => ?_⟩
  obtain ⟨hw,hg,hh⟩ := hf m hm
  obtain ⟨Q,hQ,hB⟩ := h _ hw hg
  exact ⟨hw,hg,Q,hQ,hh s hs Q hQ.1 hQ.2.1,hB⟩

theorem SharpRows.obstruction (h : SharpRows τ s n) (hp : p < ↑(2*(n+1):ℕ)) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, Irrational (nearZero m) ∧ 0 < gamma (nearZero m) τ ∧
      ∃ Q, RowResult (nearZero m) (2*τ+n+s) s n Q ∧
        B*((gamma (nearZero m) τ)⁻¹)^p < polyNorm Q := by
  obtain ⟨hl,c,_,hc,_,hf⟩ := h
  let e : ℕ := 2*(n+1)
  have ht : Tendsto (fun m : ℕ => B*(gamma (nearZero m) τ)^((e:ℝ)-p)) atTop (𝓝 0) := by
    simpa [e] using (hl.rpow_const_nhds_zero (sub_pos.mpr hp)).const_mul B
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hc)] with m hm hB
  obtain ⟨hw,hg,Q,hQ,hlow,_⟩ := hf m hm
  let g := gamma (nearZero m) τ
  have hg' : 0 < g := hg
  refine ⟨hw,hg,Q,hQ,lt_of_eq_of_lt ?_
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right hB (show 0 < (g⁻¹)^e by positivity)) hlow)⟩
  change B*(g⁻¹)^p = B*g^((e:ℝ)-p)*(g⁻¹)^e
  rw [Real.rpow_sub hg',Real.rpow_natCast,Real.inv_rpow hg'.le,inv_pow]
  field_simp

end KAM.I.Jet
