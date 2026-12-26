import KAM.I.ScalarSharp
import KAM.I.FormalSharp

/-! Uniform lower bounds for the positive-frequency row along a sequence
whose optimal arithmetic constants tend to zero. -/
noncomputable section
namespace KAM.I.Strip
open Filter Topology

theorem nearZero_small {τ : ℝ} (hτ : 1 ≤ τ) :
    Tendsto (fun m : ℕ => gamma (nearZero m) τ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => 4 * Real.pi / m) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact le_trans (by positivity) (nearZero_gamma hm hτ).1
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (nearZero_gamma hm hτ).2

def cosineRow (ω : ℝ) (b : ℕ) : ℝ :=
  ‖∑ t ∈ Coeff.Packet.positiveTerms 1 b,
     t.weight (fun k => (chord ω k^2)⁻¹) (fun _ => (1/2 : ℝ))‖

theorem cosineRow_sharp (b : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m →
      c * ((gamma (nearZero m) τ)⁻¹)^(2*(b+1)) ≤ cosineRow (nearZero m) b := by
  let D := 8*Real.pi*(↑(b+1:ℕ):ℝ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨((D^2)⁻¹*(1/2))^(b+1)/(b.factorial:ℝ),by positivity,?_⟩
  intro m hm
  let g := gamma (nearZero m) τ
  let d : ℕ → ℝ := fun q => chord (nearZero m) q
  have hq (q : ℕ) (hq : q ≤ b+1) : d q ≤ D*g := by
    apply (nearZero_upper m q hm).trans
    have h := (nearZero_gamma hm hτ).1
    apply le_trans _ (mul_le_mul_of_nonneg_left h hd.le)
    apply le_trans (b := 4 * Real.pi * (↑(b+1:ℕ):ℝ) / m) (by gcongr)
    unfold D
    field_simp
    norm_num
  have hp (q : ℕ) (hq : 0 < q) : 0 < d q :=
    chord_pos (nearZero_irrational hm) (by exact_mod_cast hq.ne')
  apply le_trans _ (Coeff.one_cosine_star_sharp d b (D*g) (hp _ one_pos)
    (hp _ (Nat.succ_pos _)) (hq _ (by omega)) (hq _ le_rfl))
  change _ * (g⁻¹)^(2*(b+1)) ≤ _
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, ← inv_pow, mul_pow D, mul_inv]
  apply le_of_eq
  ring

end KAM.I.Strip
