import KAM.I.Rates
import KAM.I.Diophantine

/-! Fractional and endpoint rates in the actual small-divisor scale. -/
noncomputable section
namespace KAM.I.Envelope
open Strip (K K_pos K_weight gamma H_eq_K)
open Filter Topology Asymptotics

variable {n : ℕ} {ω A δ : ℝ} {R S : ℝ → ℝ}

theorem theta_of_bounds {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : ∀ t, 0 < t → 0 ≤ S t)
    (h : ∀ t, 0 < t → t ≤ c → a*S t ≤ R t ∧ R t ≤ b*S t) :
    R =Θ[𝓝[>] 0] S := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ c :=
    eventually_mem_nhdsWithin.and ((eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds)
  constructor
  · rw [isBigO_iff]
    refine ⟨b,?_⟩
    filter_upwards [he] with t ht
    obtain ⟨hl,hu⟩ := h t ht.1 ht.2
    have hp := (mul_nonneg ha.le (hs t ht.1)).trans hl
    simpa only [Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (hs t ht.1)] using hu
  · rw [isBigO_iff]
    refine ⟨a⁻¹,?_⟩
    filter_upwards [he] with t ht
    have hl := (h t ht.1 ht.2).1
    have hp := (mul_nonneg ha.le (hs t ht.1)).trans hl
    simp only [Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (hs t ht.1)]
    exact (le_inv_mul_iff₀ ha).mpr hl

theorem Z_eq_K (n : ℕ) (ω A δ : ℝ) : Z n (K ω A) δ = K ω (A-n-δ) := by
  funext q
  rw [Z,H_eq_K]
  by_cases hq : q = 0
  · simp [hq]
  have hp : 0 < (q:ℝ) := by positivity
  rw [Strip.K_ratio,Strip.K_ratio,Real.rpow_sub hp (A-n) δ,div_div_eq_mul_div,div_mul_eq_mul_div]

theorem fractional_bigO (hw : Irrational ω)
    (hb : BddAbove (Set.range (H n (K ω A))))
    (h : R =Θ[𝓝[>] 0] scale n (K ω A)) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    R =O[𝓝[>] 0] power n δ ↔ 0 < gamma ω ((A-n-δ)/2) := by
  rw [(K_weight ω A).response_bigO hb h hδ h₁,Z_eq_K,← Strip.K_bdd_iff hw]
  ring_nf

theorem fractional_littleO (hb : BddAbove (Set.range (H n (K ω A))))
    (h : R =Θ[𝓝[>] 0] scale n (K ω A)) (hδ : 0 ≤ δ) (h₁ : δ < 1) :
    R =o[𝓝[>] 0] power n δ ↔ Tendsto (K ω (A-n-δ)) atTop (𝓝 0) := by
  rw [(K_weight ω A).response_littleO hb h hδ h₁,Z_eq_K]

theorem endpoint_bounded (hb : BddAbove (Set.range (H n (K ω A))))
    (h : R =Θ[𝓝[>] 0] scale n (K ω A)) :
    R =O[𝓝[>] 0] power n 1 ↔ BddAbove (Set.range (H (n+1) (K ω A))) := by
  rw [(K_weight ω A).response_bigO hb h zero_le_one le_rfl,Z_eq_K,H_eq_K]
  push_cast
  ring_nf

theorem endpoint_obstruction (hw : Irrational ω)
    (hb : BddAbove (Set.range (H n (K ω A))))
    (h : R =Θ[𝓝[>] 0] scale n (K ω A)) :
    ¬ R =o[𝓝[>] 0] power n 1 :=
  (K_weight ω A).no_next_littleO hb h (K_pos hw A one_pos)

end KAM.I.Envelope
