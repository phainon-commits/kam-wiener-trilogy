import KAM.III.FlowAlgebra

/-! Motion of the edge coefficient at a fixed slow prefix. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


structure Anchor (ω : ℝ) (F u : Strip.Seq) (R M N : ℝ) : Prop where
  pos : 0 < R
  mem : Mem (8*R) u
  deriv : Mem (8*R) (D u)
  small : size (8*R) (D u) ≤ 1/16
  second : Mem (8*R) (D (D u))
  d2 : size (8*R) (D (D u)) ≤ M
  third : Mem (8*R) (D (D (D u)))
  d3 : size (8*R) (D (D (D u))) ≤ N
  eqn : ∀ z ∈ tube (2*R), defect (ω:ℂ) (eval F) (lift u) z = 0

structure Box (ρ R : ℝ) (ξ : Strip.Seq) : Prop where
  nn : 0 ≤ ρ
  le : ρ ≤ R
  mem : Mem ρ ξ
  bound : size ρ ξ ≤ R

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}

theorem Anchor.smooth (a : Anchor ω F u R M N) :
    C3 (eval u) (eval (D u)) (eval (D (D u))) (eval (D (D (D u)))) R M N := by
  have h (z) (hz : z ∈ tube (4*R)) : |z.im| < 8*R :=
    lt_of_le_of_lt hz (by linarith [a.pos])
  exact ⟨fun _ hz => a.mem.hasDeriv (h _ hz),fun _ hz => a.deriv.hasDeriv (h _ hz),
    fun _ hz => a.second.hasDeriv (h _ hz),(size_nonneg _ _).trans a.d2,
    (size_nonneg _ _).trans a.d3,fun _ hz => (a.second.eval_bound (h _ hz).le).trans a.d2,
    fun _ hz => (a.third.eval_bound (h _ hz).le).trans a.d3⟩

theorem Box.gap (x : Box ρ R ξ) : ρ+R ≤ 8*R := by linarith [x.nn,x.le]
theorem Box.lift (x : Box ρ R ξ) (hz : z ∈ tube ρ) : Newton.lift ξ z ∈ tube (2*R) := by
  rw [two_mul]
  exact tube_add (show z ∈ tube R from le_trans hz x.le) ((x.mem.eval_bound hz).trans x.bound)

theorem Anchor.cost (a : Anchor ω F u R M N) (x : Box ρ R ξ) :
    Mem ρ (compose (D u) ξ) ∧ size ρ (compose (D u) ξ) ≤ 1/16 := by
  obtain ⟨h,h'⟩ := a.deriv.restrict x.gap
  obtain ⟨k,k'⟩ := compose_on_ball x.nn h x.mem x.bound
  exact ⟨k,k'.trans (h'.trans a.small)⟩

theorem Anchor.slope_bound (a : Anchor ω F u R M N) (x : Box ρ R ξ) :
    Mem ρ (slope u ξ) ∧ size ρ (slope u ξ) ≤ 2 ∧ size ρ (slope u ξ-unit) ≤ 1/16 := by
  obtain ⟨h,k⟩ := a.cost x
  obtain ⟨h₁,h₂⟩ := (unit_mem ρ).add h
  exact ⟨h₁,h₂.trans (by rw [unit_size]; linarith),by rwa [slope,add_sub_cancel_left]⟩

theorem Anchor.slope_change (a : Anchor ω F u R M N) (x : Box ρ R ξ) (y : Box ρ R ζ) :
    size ρ (slope u ξ-slope u ζ) ≤ M * size ρ (ξ-ζ) := by
  obtain ⟨h,h'⟩ := a.second.restrict x.gap
  rw [slope,slope,add_sub_add_left_eq_sub]
  exact (compose_diff x.mem y.mem x.nn x.bound y.bound (a.deriv.restrict x.gap).1 h).trans
    (mul_le_mul_of_nonneg_right (h'.trans a.d2) (size_nonneg ..))

theorem Anchor.pair_bound (a : Anchor ω F u R M N) (x : Box ρ R ξ) :
    Mem ρ (pair ω u ξ) ∧ size ρ (pair ω u ξ-unit) ≤ 1/4 ∧ size ρ (pair ω u ξ) ≤ 4 := by
  obtain ⟨h,k,l⟩ := a.slope_bound x
  obtain ⟨ht,ht'⟩ := h.translate_bound ω
  obtain ⟨hp,hp'⟩ := h.product ht x.nn
  rw [ht'] at hp'
  exact ⟨hp,pair_small x.nn ω h k l,hp'.trans ((mul_self_le_mul_self (size_nonneg ..) k).trans_eq
    (by norm_num))⟩

theorem Anchor.pair_change (a : Anchor ω F u R M N) (x : Box ρ R ξ) (y : Box ρ R ζ) :
    size ρ (pair ω u ξ-pair ω u ζ) ≤ 4*(M*size ρ (ξ-ζ)) := by
  obtain ⟨h,k,_⟩ := a.slope_bound x
  obtain ⟨i,l,_⟩ := a.slope_bound y
  exact (pair_dist x.nn ω h i k l).trans
    (mul_le_mul_of_nonneg_left (a.slope_change x y) (by norm_num))

theorem Anchor.current_mem (a : Anchor ω F u R M N) (x : Box ρ R ξ) :
    Mem ρ (current ω u ξ) :=
  ((a.pair_bound x).1.product (edge_mem ω x.mem).1 x.nn).1

theorem Anchor.source_mem (a : Anchor ω F u R M N) (x : Box ρ R ξ) :
    Mem ρ (source ω u ξ) := by
  have h := a.current_mem x
  exact (h.sub (h.translate_bound (-ω)).1).1

theorem Anchor.current_change (a : Anchor ω F u R M N) (x : Box ρ R ξ) (y : Box ρ R ζ)
    (hy : size ρ (edge ω ξ) ≤ B) :
    size ρ (current ω u ξ - current ω u ζ - (edge ω ξ-edge ω ζ)) ≤
       4*(M*size ρ (ξ-ζ))*B+1/4*size ρ (edge ω ξ-edge ω ζ) := by
  have h (η) (t : Box ρ R η) :
      current ω u η - edge ω η = conv (pair ω u η-unit) (edge ω η) := by
    rw [(a.pair_bound t).1.sub_conv (unit_mem ρ) (edge_mem ω t.mem).1 t.nn,show
      conv unit (edge ω η) = edge ω η by exact unit_conv _]
    rfl
  obtain ⟨h₁,h₂,_⟩ := a.pair_bound x
  obtain ⟨h₃,h₄,_⟩ := a.pair_bound y
  rw [sub_sub_sub_comm,h _ x,h _ y]
  have e := size_diff_prod x.nn (h₁.sub (unit_mem ρ)).1 (edge_mem ω x.mem).1
    (h₃.sub (unit_mem ρ)).1 (edge_mem ω y.mem).1
  rw [sub_sub_sub_cancel_right] at e
  exact e.trans (add_le_add (mul_le_mul (a.pair_change x y) hy (size_nonneg ..)
    ((size_nonneg ..).trans (a.pair_change x y)))
    (mul_le_mul_of_nonneg_right h₄ (size_nonneg ..)))

end KAM.III.Flow
