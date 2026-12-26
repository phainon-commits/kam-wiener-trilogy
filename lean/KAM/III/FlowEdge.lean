import KAM.III.FlowBootstrap

/-! Closing the provisional edge bound along the finite input segment. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


theorem limit_pos {p : ℝ} (hp : 0 < p) (ht : 0 < t) : 0 < limit p t :=
  mul_pos (mul_pos costEdge_pos hp) (mul_pos ht
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _))

theorem Stage.start (s : Stage h C t j K L) (hf : ‖f‖ ≤ t) :
    Link ω t K L (proj K f) 0 := by
  have hu := Relative.prefix_solution s.reg hw (s.force_small hf) s.Kpos
  refine ⟨(Wiener.proj_norm ..).trans hf,proj_embed s.lo _,mem_zero _,
    by rw [size_zero]; exact (radius_pos s.Kpos).le,fun i => by simp,?_⟩
  rw [Relative.IsChart,Relative.prefixLift,Wiener.proj_idem,zero_add]
  exact compose_zero (by positivity : 0 ≤ (1/32:ℝ)/K) hu.mem

theorem Stage.edge (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    budgetEdge ω L ξ ≤ limit (h.P (j+1)) t := by
  let p := (h.P (j+1):ℝ)
  have hp : 0 < p := s.valid.hp
  let Γ := High.gamma p t
  have hΓ : 0 ≤ Γ := s.valid.hΓ
  let Q := fun y a : ℝ => ∃ ζ, Link ω t K L (partialInput K f y) ζ ∧ budgetEdge ω L ζ = a
  have h₁ : Q 1 (budgetEdge ω L ξ) := ⟨ξ,by rw [part_one]; exact x,rfl⟩
  have h₀ : Q 0 0 := by
    refine ⟨0,by rw [part_zero]; exact s.start x.low,?_⟩
    have he : Flow.edge ω 0 = 0 := by funext i; simp [Flow.edge,translate]
    rw [budgetEdge,he,size_zero]
  let d := 2*(movement*p^2*Γ)
  have hd : 0 ≤ d := by unfold d; have := movement_pos; positivity
  refine continue_bound (limit_pos hp s.ht) hd h₀ ?_ ?_ h₁
  · intro y hy
    obtain ⟨ζ,hζ⟩ := s.new ((part_norm K f hy).trans x.low) (part_high s.lo x.finite y)
    exact ⟨_,ζ,hζ,rfl⟩
  intro y z a b _ hyz _ hya hzb
  obtain ⟨η,ha,rfl⟩ := hya
  obtain ⟨ζ,hb,rfl⟩ := hzb
  have hs : proj K (partialInput K f z) = proj K (partialInput K f y) := by rw [part_low,part_low]
  have haway := away_sub hs s.Kl
  have hc := part_step K hp x.low hyz
  have htriangle := edge_triangle s hb ha
  constructor
  · have hm := movement_pos
    refine htriangle.trans (add_le_add_left ((s.rough hb ha hs s.Hpos haway).trans ?_) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [d,Γ,p]; ring)
  intro hya hzb
  have hm := costEdge_pos
  refine htriangle.trans (add_le_add_left ((s.check hb ha hs s.Hpos haway hzb hya).1.trans ?_) _)
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
    (by dsimp [limit,costEdge,p]; ring)

theorem Stage.compare (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let u := Relative.prefixLift ω f K
    size (radius L) (Flow.edge ω ξ-Flow.edge ω ζ) ≤ costEdge*(h.P (j+1):ℝ)*unitStep S f g ∧
    ∀ z ∈ tube (radius L), ‖eval (source ω u ξ-source ω u ζ) z‖ ≤ costSource*unitStep S f g := by
  have ht := limit_pos s.valid.hp s.ht
  exact s.check x y he hs ha ((s.edge x).trans (by linarith)) ((s.edge y).trans (by linarith))

end KAM.III.Flow
