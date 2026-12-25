import KAM.I.Envelope

/-! Moving the coefficient-tail cutoff by a fixed multiple. -/
namespace KAM.I.Grid
open Envelope

variable {n j l L : ℕ} {K : ℕ → ℝ} {t V : ℝ}

noncomputable def beyond (j : ℕ) (K : ℕ → ℝ) (L : ℕ) :=
  ⨆ q : ℕ, if L < q then H j K q else 0

theorem tail_nonneg (h : Weight K) (hb : BddAbove (Set.range (H n K))) (t : ℝ) :
    0 ≤ tail n K t := by
  simpa [tail] using le_ciSup (h.bddTail hb t) 0

theorem mode_lift (ht : 0 < t) (h : Weight K) (hj : j ≤ n) (hl : 0 < l)
    (hV : 0 < V) {q : ℕ} (he : K q ≤ V*K (l*q)) (hc : 1 < t*↑(l*q)) :
    t^(j+1)*H j K q ≤ V*(t^(n+1)*H n K (l*q)) := by
  have hq : (q:ℝ) ≤ ↑(l*q) := by exact_mod_cast Nat.le_mul_of_pos_left q hl
  have hk := h.nonneg (l*q)
  have hk' := h.nonneg q
  calc
    _ = t*(t*q)^j*K q := by rw [H, mul_pow]; ring
    _ ≤ t*(t*↑(l*q))^j*(V*K (l*q)) := by gcongr
    _ ≤ t*(t*↑(l*q))^n*(V*K (l*q)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le hj) ht.le
    _ = _ := by rw [H, mul_pow]; ring

theorem beyond_le (ht : 0 < t) (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hj : j ≤ n) (hl : 0 < l) (hV : 0 < V)
    (he : ∀ q, L < q → K q ≤ V*K (l*q)) (hc : 1 ≤ t*↑(l*L)) :
    t^(j+1)*beyond j K L ≤ V*(t^(n+1)*tail n K t) := by
  have hn := tail_nonneg h hb t
  unfold beyond
  apply scaled_sup_le (by positivity)
  intro q
  change t^(j+1)*(if L < q then H j K q else 0) ≤ _
  split_ifs with hq
  · have hlt : 1 < t*↑(l*q) := by
      apply lt_of_le_of_lt hc
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hq hl) ht
    exact (mode_lift ht h hj hl hV (he q hq) hlt).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.le_tail hb hlt)
        (by positivity)) hV.le)
  · rw [mul_zero]
    positivity

end KAM.I.Grid
