import KAM.I.GridBest
import KAM.I.GridWeight
import KAM.I.GridLower
import KAM.I.GridRay

/-! The two branches are combined before choosing an approximant. -/
namespace KAM.I.Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Only the large frequencies satisfying the half-supremum test need quotient data. -/
def LargeTests (m : ℕ) (F : X → Y) (a : X) (K : ℕ → ℝ) (A D c C t : ℝ) : Prop :=
  ∀ q : ℕ, 2*m < q → weight m K t/2 < K q * min 1 (t*q)^m →
    ∃ b : X, ‖b‖ ≤ 1 ∧ Nonempty (QuotientData m F a b (A*q) (D*min (q:ℝ) (1/t)) c C (K q))

theorem full_lower {m : ℕ} {F : X → Y} {a : X} {K : ℕ → ℝ} {B A D C c : ℝ}
    (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B)
    (ha : ‖a‖ ≤ 1) (s : RayData m F a)
    (hA : 0 < A) (hD : 0 < D) (hC : 0 < C) (hc : 0 < c) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ t, 0 < t → t ≤ r → LargeTests m F a K A D c C t →
      ∀ (P : X → Y) (M : ℝ), DegreeLE m P → (∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) →
        ε*t*weight m K t ≤ M := by
  obtain ⟨δ,r,hδ,hr,hray⟩ := ray_uniform ha s
  obtain ⟨d,hd,hmix⟩ := uniform_lower (X := X) (Y := Y) m hA hD hC hc
  have hb := (hK 1 one_pos).1.trans_le (hK 1 one_pos).2
  let V := 2*B*(2*(m:ℝ))^m
  have hv : 0 ≤ V := by unfold V; positivity
  let ε := min (d/2) (δ/(V+1))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,r,hε,hr,?_⟩
  intro t ht ht' hl
  obtain ⟨q,hq,hhalf⟩ := weight_choose m hK ht
  rcases le_or_gt q (2*m) with hsmall | hlarge
  · have hv' : ε * V ≤ δ := by
      have h : ε * (V+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < V+1)).mp (min_le_right _ _)
      linarith
    intro P M hp hM
    calc
      _ ≤ ε*t*(V*t^m) := mul_le_mul_of_nonneg_left
        (weight_small hK ht hq hsmall hhalf) (by positivity)
      _ = ε*V*t^(m+1) := by ring
      _ ≤ δ*t^(m+1) := mul_le_mul_of_nonneg_right hv' (by positivity)
      _ ≤ M := hray t P M ht ht' hp hM
  · obtain ⟨b,hb',⟨data⟩⟩ := hl q hlarge hhalf
    intro P M hp hM
    have hpos := weight_pos m hK ht
    calc
      _ ≤ d/2*t*weight m K t := by gcongr; exact min_le_left _ _
      _ = d*t*(weight m K t/2) := by ring
      _ ≤ d*t*(K q * min 1 (t*q)^m) := mul_le_mul_of_nonneg_left hhalf.le (by positivity)
      _ = d*t*K q * min 1 (t*q)^m := by ring
      _ ≤ M := hmix t q (K q) F P a b M ht (by positivity) (hK q hq).1.le ha hb' data hp hM

theorem comparison {R B W ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hlo : ε*W ≤ R) (hB : B ≤ R+C*W) (hR : R ≤ B+C*W) :
    ε/(1+ε+C)*max W B ≤ R ∧ R ≤ (1+C)*max W B := by
  have hr : 0 ≤ R := (mul_nonneg hε.le hW).trans hlo
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+ε+C)]
    rcases le_total W B with h|h
    · rw [max_eq_right h]
      linarith [mul_le_mul_of_nonneg_left hB hε.le, mul_le_mul_of_nonneg_left hlo hC]
    · rw [max_eq_left h]
      linarith [mul_nonneg hr hε.le, mul_nonneg hr hC]
  · rw [add_mul, one_mul]
    exact hR.trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hC))

/-- The fitted polynomial may depend on the radius. No uniform bound on the
coefficients of a competing polynomial is assumed. -/
theorem minimax {m : ℕ} {F : X → Y} {a : X} {K : ℕ → ℝ} {B A D C c : ℝ}
    (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B)
    (ha : ‖a‖ ≤ 1) (s : RayData m F a)
    (hA : 0 < A) (hD : 0 < D) (hC : 0 < C) (hc : 0 < c) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ t, 0 < t → t ≤ r → LargeTests m F a K A D c C t →
      ∀ (P : X → Y) (H : ℝ), 0 ≤ H → DegreeLE m P →
      (∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ H*(t*weight m K t)) →
      (ε*(t*weight m K t) ≤ bestError m F t ∧ bestError m F t ≤ H*(t*weight m K t)) ∧
      ∀ T : X → Y, DegreeLE m T →
        ε/(1+ε+H)*max (t*weight m K t) (ballError T P t) ≤ ballError F T t ∧
        ballError F T t ≤ (1+H)*max (t*weight m K t) (ballError T P t) := by
  obtain ⟨ε,r,hε,hr,hlo⟩ := full_lower hK ha s hA hD hC hc
  refine ⟨ε,r,hε,hr,?_⟩
  intro t ht ht' hl P H hH hp he
  have hl' := hlo t ht ht' hl
  rw [← mul_assoc ε]
  refine ⟨best_sandwich ht.le hp he hl',?_⟩
  intro T hT
  have hR := hl' T (ballError F T t) hT
    (fun x hx => le_csSup (error_bdd (fit_bdd hp he) hT) ⟨x,hx,rfl⟩)
  rw [mul_assoc] at hR
  have htri := triangle ht.le hp hT he
  exact comparison hε hH (mul_pos ht (weight_pos m hK ht)).le hR htri.1 htri.2

end KAM.I.Grid
