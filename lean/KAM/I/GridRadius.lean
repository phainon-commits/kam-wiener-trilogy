import KAM.I.GridEnvelope

/-! Conditional assembly of the full-ball estimates from the analytic and
homogeneous coefficient inputs. -/
namespace KAM.I.Grid
open Envelope
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The radius and all comparison constants are fixed before the cutoff,
the particular polynomial fit, the Taylor polynomial and the test frequency.
Here n is the derivative loss, so the polynomial degree is n+1. -/
theorem radius_estimates {n : ℕ} {F : X → Y} {x : X} {K : ℕ → ℝ}
    {A J c C V a b S : ℝ}
    (h : Weight K) (hp : ∀ q, 0 < q → 0 < K q) (hb : BddAbove (Set.range (H n K)))
    (hx : ‖x‖ ≤ 1) (ray : RayData (n+1) F x)
    (hA : 0 < A) (hJ : 0 < J) (hC : 0 < C) (hc : 0 < c)
    (hV : 0 < V) (ha : 0 < a) (hb' : 0 < b) (hS : 0 < S) :
    ∃ ε r U W : ℝ, 0 < ε ∧ 0 < r ∧ 0 < U ∧ 0 < W ∧
      ∀ t, 0 < t → t ≤ r → LargeTests (n+1) F x K A J c C t →
      ∀ (P T : X → Y), DegreeLE (n+1) P → DegreeLE (n+1) T →
      (∀ y, ‖y‖ ≤ t → ‖F y - P y‖ ≤ S*(t*M (n+1) K t)) →
      ∀ (l L : ℕ), 0 < l → 1 ≤ t*↑(l*L) → (∀ q, L < q → K q ≤ V*K (l*q)) →
      ∀ d : X → ℕ → Y, (∀ f z, T (z • f) - P (z • f) = row (n+1+1) (d f) z) →
      (∀ f, d f 0 = 0) →
      (∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n → ‖d f (j+1)‖ ≤ b*beyond j K L) →
      (∀ q : ℕ, 1 < t*q → ∃ f, ‖f‖ ≤ 1 ∧ a*H n K q ≤ ‖d f (n+1)‖) →
      (ε*(t*M (n+1) K t) ≤ bestError (n+1) F t ∧ bestError (n+1) F t ≤ S*(t*M (n+1) K t)) ∧
      (U*(t^(n+1)*D n K t) ≤ ballError F T t ∧ ballError F T t ≤ W*(t^(n+1)*D n K t)) := by
  obtain ⟨B,hB⟩ := h.bdd hb
  obtain ⟨ε,r,hε,hr,hm⟩ := minimax (B := B)
    (fun q hq => ⟨hp q hq,hB (Set.mem_range_self q)⟩) hx ray hA hJ hC hc
  have hex := extractCost_pos (n+1)
  refine ⟨ε,r,ε/(1+ε+S)*min 1 (a/extractCost (n+1)),
    (1+S)*max 1 (((n+1:ℝ)+1)*(b*V)),hε,hr,by positivity,by positivity,?_⟩
  intro t ht ht' htest P T hP hT hfit l L hl htL he d hd hz hu hlo
  have hw := weight_eq_M (n+1) h hp (h.bdd hb) ht
  rw [← hw] at hfit
  obtain ⟨hbest,htay⟩ := hm t ht ht' htest P S hS.le hP hfit
  rw [hw] at hbest htay
  obtain ⟨htl,htu⟩ := htay T hT
  have hbl := tail_lower ht ha hT hP hd hlo
  have hbu := tail_upper ht h hb hl hV he htL hb' hd hz hu
  exact ⟨hbest, radius_compare ht h hb (by positivity) (by positivity)
    (by positivity) (by positivity) htl htu hbl hbu⟩

end KAM.I.Grid
