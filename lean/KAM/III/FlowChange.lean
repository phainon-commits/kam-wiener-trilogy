import KAM.III.FlowEquation

/-! Second-order gain for the change of the edge remainders. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}

theorem point_diff (hx : Mem ρ ξ) (hy : Mem ρ ζ) (hz : z ∈ tube ρ) :
    ‖eval ξ z-eval ζ z‖ ≤ size ρ (ξ-ζ) := by
  rw [← hx.eval_sub hy hz]
  exact (hx.sub hy).1.eval_bound hz

theorem lift_diff (hx : Box ρ R ξ) (hy : Box ρ R ζ) (hz : z ∈ tube ρ) :
    ‖Newton.lift ξ z-Newton.lift ζ z‖ ≤ size ρ (ξ-ζ) := by
  rw [Newton.lift,Newton.lift,add_sub_add_left_eq_sub]
  exact point_diff hx.mem hy.mem hz

theorem Box.edge_pt (x : Box ρ R ξ) (hz : z ∈ tube ρ) :
    ‖eval (edge ω ξ) z‖ ≤ 2*R :=
  ((edge_mem ω x.mem).1.eval_bound hz).trans ((edge_mem ω x.mem).2.trans
    (mul_le_mul_of_nonneg_left x.bound (by norm_num)))

theorem Anchor.rem_cost (a : Anchor ω F u R M N) (x : Box ρ R ξ)
    (hx : size ρ (edge ω ξ) ≤ B) (hz : z ∈ tube ρ) :
    ‖forwardRem ω u ξ z‖ ≤ M*B^2 ∧ ‖backwardRem ω u ξ z‖ ≤ M*B^2 := by
  exact ⟨a.smooth.rem_bound (x.lift (shift_tube hz ω))
    (by rw [norm_neg]; exact x.edge_pt hz)
    (by rw [norm_neg]; exact ((edge_mem ω x.mem).1.eval_bound hz).trans hx),
    a.smooth.rem_bound (x.lift (back_tube hz ω)) (x.edge_pt (back_tube hz ω))
      (((edge_mem ω x.mem).1.eval_bound (back_tube hz ω)).trans hx)⟩

def remBill (M N B X E : ℝ) := 3*M*B*E+N*B^2*X

theorem Anchor.rem_diff (a : Anchor ω F u R M N) (x : Box ρ R ξ) (y : Box ρ R ζ)
    (hx : size ρ (edge ω ξ) ≤ B) (hy : size ρ (edge ω ζ) ≤ B) (hz : z ∈ tube ρ) :
    let L := remBill M N B (size ρ (ξ-ζ)) (size ρ (edge ω ξ-edge ω ζ))
    ‖forwardRem ω u ξ z-forwardRem ω u ζ z‖ ≤ L ∧
    ‖backwardRem ω u ξ z-backwardRem ω u ζ z‖ ≤ L := by
  have h₁ := a.smooth.rem_change (B := B) (x.lift (shift_tube hz ω)) (y.lift (shift_tube hz ω))
    (show ‖-eval (edge ω ξ) z‖ ≤ 2*R by rw [norm_neg]; exact x.edge_pt hz)
    (show ‖-eval (edge ω ζ) z‖ ≤ 2*R by rw [norm_neg]; exact y.edge_pt hz)
    (by rw [norm_neg]; exact ((edge_mem ω x.mem).1.eval_bound hz).trans hx)
    (by rw [norm_neg]; exact ((edge_mem ω y.mem).1.eval_bound hz).trans hy)
  have ht := back_tube hz ω
  have h₂ := a.smooth.rem_change (B := B) (x.lift ht) (y.lift ht)
    (x.edge_pt ht) (y.edge_pt ht)
    (((edge_mem ω x.mem).1.eval_bound ht).trans hx)
    (((edge_mem ω y.mem).1.eval_bound ht).trans hy)
  have hM := a.smooth.nn
  have hN := a.smooth.pos
  have hB := (size_nonneg ..).trans hx
  have he {z} (hz : z ∈ tube ρ) := point_diff (edge_mem ω x.mem).1 (edge_mem ω y.mem).1 hz
  rw [neg_sub_neg,norm_sub_rev (eval (edge ω ζ) z)] at h₁
  exact ⟨h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (he hz) (by positivity))
      (mul_le_mul_of_nonneg_left (lift_diff x y (shift_tube hz ω)) (by positivity))),
    h₂.trans (add_le_add (mul_le_mul_of_nonneg_left (he ht) (by positivity))
      (mul_le_mul_of_nonneg_left (lift_diff x y ht) (by positivity)))⟩

def sourceBill (M N B G W X E : ℝ) :=
  M*X*(G+M*B^2+M*B^2)+2*(W+remBill M N B X E+remBill M N B X E)

theorem product_bound {a b c d : ℂ} {A U V D : ℝ}
    (h₁ : ‖a-b‖ ≤ A) (h₂ : ‖c‖ ≤ U) (h₃ : ‖b‖ ≤ V) (h₄ : ‖c-d‖ ≤ D) :
    ‖a*c-b*d‖ ≤ A*U+V*D := by
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul h₃ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₃))

theorem Path.source_change {H J : ℂ → ℂ} {G W : ℝ}
    (p : Path ω F u ξ v ρ R H) (q : Path ω F u ζ w ρ R J) (a : Anchor ω F u R M N)
    (hx : size ρ (edge ω ξ) ≤ B) (hy : size ρ (edge ω ζ) ≤ B)
    (hz : z ∈ tube ρ) (hH : ‖H z‖ ≤ G) (hJ : ‖H z-J z‖ ≤ W) :
    ‖eval (source ω u ξ-source ω u ζ) z‖ ≤
      sourceBill M N B G W (size ρ (ξ-ζ)) (size ρ (edge ω ξ-edge ω ζ)) := by
  have x := p.box
  have y := q.box
  rw [(a.source_mem x).eval_sub (a.source_mem y) hz,p.identity a hz,q.identity a hz]
  obtain ⟨ha,hb⟩ := a.rem_cost x hx hz
  obtain ⟨hc,hd⟩ := a.rem_diff x y hx hy hz
  obtain ⟨hm,hk,_⟩ := a.slope_bound y
  refine product_bound ((point_diff (a.slope_bound x).1 hm hz).trans (a.slope_change x y))
    ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hH ha)) hb))
    ((hm.eval_bound hz).trans hk) ?_
  rw [add_sub_add_comm,add_sub_add_comm (H z)]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hJ hc)) hd)

end KAM.III.Flow
