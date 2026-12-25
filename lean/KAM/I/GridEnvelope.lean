import KAM.I.GridBridge
import KAM.I.GridChoice
import KAM.I.GridCut
import KAM.I.GridTail

/-! From the estimates on the individual homogeneous parts to the radius formula. -/
namespace KAM.I.Grid
open Envelope

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {n l L : ℕ} {K : ℕ → ℝ} {t V a b : ℝ} {T P : X → Y} {c : X → ℕ → Y}

theorem weight_eq_M (m : ℕ) (h : Weight K) (hp : ∀ q, 0 < q → 0 < K q)
    (hb : BddAbove (Set.range K)) (ht : 0 < t) :
    weight m K t = M m K t := by
  obtain ⟨B,hB⟩ := hb
  exact weight_eq_iSup m (B := B) (fun q hq => ⟨hp q hq, hB (Set.mem_range_self q)⟩) h.zero ht

theorem tail_upper (ht : 0 < t) (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hl : 0 < l) (hV : 0 < V) (he : ∀ q, L < q → K q ≤ V*K (l*q))
    (hc : 1 ≤ t*↑(l*L)) (hb' : 0 < b)
    (hr : ∀ f z, T (z • f) - P (z • f) = row (n+1+1) (c f) z)
    (hz : ∀ f, c f 0 = 0)
    (hu : ∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n → ‖c f (j+1)‖ ≤ b*beyond j K L) :
    ballError T P t ≤ ((n+1:ℝ)+1)*(b*V)*(t^(n+1)*tail n K t) := by
  rw [mul_assoc ((n+1:ℝ)+1), ← Nat.cast_succ, mul_assoc b]
  apply tail_sum hr ht
  intro f hf j hj
  cases j with
  | zero =>
    have hn := tail_nonneg h hb t
    rw [hz,norm_zero,mul_zero]
    positivity
  | succ j =>
    have hj' := Nat.le_of_succ_le_succ hj
    calc
      _ ≤ t^(j+1)*(b*beyond j K L) := mul_le_mul_of_nonneg_left (hu f hf j hj') (by positivity)
      _ = b*(t^(j+1)*beyond j K L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (beyond_le ht h hb hj' hl hV he hc) hb'.le

theorem tail_lower (ht : 0 < t) (ha : 0 < a)
    (hT : DegreeLE (n+1) T) (hP : DegreeLE (n+1) P)
    (hr : ∀ f z, T (z • f) - P (z • f) = row (n+1+1) (c f) z)
    (hl : ∀ q : ℕ, 1 < t*q → ∃ f, ‖f‖ ≤ 1 ∧ a*H n K q ≤ ‖c f (n+1)‖) :
    a/extractCost (n+1)*(t^(n+1)*tail n K t) ≤ ballError T P t := by
  have hex := extractCost_pos (n+1)
  have he : 0 ≤ ballError T P t := (norm_nonneg (T 0 - P 0)).trans
    (le_csSup (error_bdd (hT.bounded t) hP) ⟨0,by simpa using ht.le,rfl⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ hex, mul_comm (ballError T P t), ← mul_assoc]
  unfold tail
  apply scaled_sup_le (by positivity)
  intro q
  change a*t^(n+1)*(if 1 < t*q then H n K q else 0) ≤ _
  split_ifs with hq
  · obtain ⟨f,hf,hf'⟩ := hl q hq
    rw [mul_comm a, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ t^(n+1))).trans
      (tail_extract hT hP hr ht f hf (n+1) le_rfl)
  · rw [mul_zero]
    positivity

theorem radius_compare {R B C E U W : ℝ} (ht : 0 < t)
    (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hE : 0 < E) (hU : 0 < U) (hW : 0 < W) (hC : 0 < C)
    (hlo : E*max (t*M (n+1) K t) B ≤ R)
    (hhi : R ≤ C*max (t*M (n+1) K t) B)
    (hbl : U*(t^(n+1)*tail n K t) ≤ B)
    (hbu : B ≤ W*(t^(n+1)*tail n K t)) :
    E*min 1 U*(t^(n+1)*D n K t) ≤ R ∧ R ≤ C*max 1 W*(t^(n+1)*D n K t) := by
  let x := t*M (n+1) K t
  let y := t^(n+1)*tail n K t
  have hx : 0 ≤ x := by
    apply mul_nonneg ht.le
    simpa [cut,h.zero] using h.le_M (m := n+1) (h.bdd hb) ht.le 0
  have hy : 0 ≤ y := mul_nonneg (by positivity) (tail_nonneg h hb t)
  rw [h.split hb ht, mul_assoc E, mul_assoc C]
  constructor
  · apply le_trans _ hlo
    apply mul_le_mul_of_nonneg_left _ hE.le
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ min 1 U)]
    exact max_le_max (mul_le_of_le_one_left hx (min_le_left _ _))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hy).trans hbl)
  · apply hhi.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ max 1 W)]
    exact max_le_max (le_mul_of_one_le_left hx (le_max_left _ _))
      (hbu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))

end KAM.I.Grid
