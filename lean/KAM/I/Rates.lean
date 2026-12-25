import KAM.I.Vanishing
import Mathlib.Analysis.Asymptotics.Theta

/-! Paper I, Corollary on fractional rates. The analytic and arithmetic
parts are separated by a precise two-sided comparison hypothesis. -/

open Filter Topology Asymptotics
noncomputable section
namespace KAM.I.Envelope

variable {K : ℕ → ℝ} {n : ℕ} {δ t C : ℝ} {R : ℝ → ℝ}

def scale (n : ℕ) (K : ℕ → ℝ) (t : ℝ) : ℝ := t^(n+1) * D n K t
def power (n : ℕ) (δ t : ℝ) : ℝ := t ^ (((n+1:ℕ):ℝ) + δ)

theorem power_eq (n : ℕ) (δ : ℝ) (ht : 0 < t) :
    power n δ t = t^(n+1) * t^δ := by
  rw [power, Real.rpow_add ht, Real.rpow_natCast]

theorem Weight.ratio_le (h : Weight K) (hb : BddAbove (Set.range (H n K))) (ht : 0 < t) :
    ‖scale n K t‖ ≤ C * ‖power n δ t‖ ↔ rate n K δ t ≤ C := by
  have hp := h.D_nonneg hb t
  rw [power_eq n δ ht, scale, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), rate,
    div_le_iff₀ (by positivity), mul_left_comm C, mul_le_mul_iff_right₀ (by positivity)]

theorem Weight.bigO (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    scale n K =O[𝓝[>] 0] power n δ ↔ BddAbove (Set.range (Z n K δ)) := by
  rw [isBigO_iff, ← h.bounded_rate_iff hb h0 h1]
  apply exists_congr
  intro C
  apply eventually_congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.ratio_le hb ht

theorem littleO_rate (n : ℕ) (K : ℕ → ℝ) (δ : ℝ) :
    scale n K =o[𝓝[>] 0] power n δ ↔ Tendsto (rate n K δ) (𝓝[>] 0) (𝓝 0) := by
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, power n δ t = 0 → scale n K t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => ((Real.rpow_pos_of_pos (show 0 < t from ht) _).ne' he).elim
  rw [isLittleO_iff_tendsto' hn]
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [power_eq n δ ht', scale, rate, mul_div_mul_left _ _ (by positivity)]

/-- A two-sided bound, with no prescribed values of its comparison constants,
determines every fractional big-O rate of the response. -/
theorem Weight.response_bigO (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hR : R =Θ[𝓝[>] 0] scale n K) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    R =O[𝓝[>] 0] power n δ ↔ BddAbove (Set.range (Z n K δ)) := by
  rw [← h.bigO hb h0 h1]
  exact ⟨hR.2.trans, hR.1.trans⟩

theorem Weight.response_littleO (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hR : R =Θ[𝓝[>] 0] scale n K) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    R =o[𝓝[>] 0] power n δ ↔ Tendsto (Z n K δ) atTop (𝓝 0) := by
  rw [← h.vanishing_iff hb h0 h1, ← littleO_rate]
  exact ⟨hR.2.trans_isLittleO, hR.1.trans_isLittleO⟩

theorem Weight.no_next_littleO (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hR : R =Θ[𝓝[>] 0] scale n K) (hk : 0 < K 1) :
    ¬ R =o[𝓝[>] 0] power n 1 := by
  intro he
  exact h.endpoint hb hk ((littleO_rate n K 1).mp (hR.2.trans_isLittleO he))

end KAM.I.Envelope
