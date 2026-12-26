import KAM.III.FlowPrice

/-! Summing analytic increments at the scale of their own physical input. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}


def topCost := loss 5 r c₁ * priceCost
def offFactor := 4 * loss 4 (r-1) c₁ * priceCost * costOff

theorem topCost_pos : 0 < topCost :=
  mul_pos (loss_pos _ (by norm_num [r]) c₁_pos) priceCost_pos
theorem offFactor_pos : 0 < offFactor := by
  have h₁ := loss_pos 4 (by norm_num [r] : 0 ≤ r-1) c₁_pos
  have h₂ := priceCost_pos
  have h₃ := costOff_pos
  unfold offFactor; positivity

theorem Stage.step_low (s : Stage h C t j K L) (hn : K ≤ n) :
    High.H (h.P (j+1)) ≤ ((n+1:ℕ):ℝ) := by
  rw [Nat.cast_succ]
  exact s.Kl.trans (add_le_add_left (Nat.cast_le.mpr hn) _)

theorem nested (f : X) (hn : K ≤ n) : proj K (proj (n+1) f) = proj K (proj n f) := by
  rw [proj_nested (hn.trans (Nat.le_succ n)),proj_nested hn]

theorem Stage.moment (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (F : Strip.Seq → Strip.Seq) (hz : F 0 = 0) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ n : ℕ, K ≤ n → n+1 ≤ L →
      ∀ η δ, Link ω t K (n+1) (proj (n+1) f) η → Link ω t K (n+1) (proj n f) δ →
        let u := F η-F δ
        Mem (2*reach (n+1)) u ∧
        size (2*reach (n+1)) u ≤ A*unitStep ((n+1:ℕ):ℝ) (proj (n+1) f) (proj n f)) :
    Control 5 (h.U (j+1)) (reach L) (F ξ)
      (topCost*A*High.gamma (h.P (j+1)) t) := by
  let p := (h.P (j+1):ℝ)
  have hU' : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq := zero_lt_one.trans_le s.Hpos
  have ht := topCost_pos
  rw [High.gamma,show topCost*A*(t*(High.H p)^(-r)) = topCost*A*(High.H p)^(-r)*t by ring]
  refine s.telescope x (F := F) (by positivity) (by rw [hz]; exact Bound.zero _)
    (fun _ _ _ hb hle => hb.weaken hle) (bound_step (scaled_pos hU')) ?_
  intro n hn hl η δ hη hδ
  obtain ⟨hu,hv⟩ := hF n hn hl η δ hη hδ
  have hr : reach L + c₁/((n+1:ℕ):ℝ) ≤ 2*reach (n+1) := by
    rw [two_mul]
    exact add_le_add_left (reach_anti (Nat.succ_pos n) hl) _
  have ha := from_strip hU' (Nat.cast_pos.mpr (Nat.succ_pos n)) c₁_pos
    (by norm_num [r] : ((5:ℕ):ℝ) ≤ r) hr hu hv
  exact ha.weaken (regular_step hU' hq (half_U h (j+1)) (s.step_low hn)
    (loss_pos _ (by norm_num [r]) c₁_pos).le hA (bill_nn f n))

theorem restrict_base {a : ℝ} {v : Strip.Seq} (hn : 0 < n)
    (h : Mem (radius n) v) (hb : size (radius n) v ≤ a) :
    Mem (2*reach n) v ∧ size (2*reach n) v ≤ a := by
  have hr : 2*reach n ≤ radius n := by rw [radius_eq]; linarith [reach_pos hn]
  exact ⟨(h.restrict hr).1,(h.restrict hr).2.trans hb⟩

theorem Stage.chart_moment (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    Control 5 (h.U (j+1)) (reach L) ξ
      (topCost*(movement*(h.P (j+1):ℝ)^2)*High.gamma (h.P (j+1)) t) := by
  have h₀ := movement_pos
  refine s.moment x id rfl (by positivity) ?_
  intro n hn hl η δ hη hδ
  have hr := (s.earlier (hn.trans (Nat.le_succ _)) hl).charts hη hδ (nested f hn)
    (Nat.one_le_cast.mpr (Nat.succ_pos _)) (prefix_away f n)
  have ht := Nat.succ_pos n
  have hd : radius (n+1) ≤ Slow.width (n+1) :=
    (le_add_of_nonneg_right (radius_pos ht).le).trans (radius_le ht)
  have hm := (hη.mem.sub hδ.mem).1.restrict hd
  exact restrict_base ht hm.1 (hm.2.trans hr)

theorem Stage.edge_moment (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    Control 5 (h.U (j+1)) (reach L) (Flow.edge ω ξ)
      (topCost*(costEdge*(h.P (j+1):ℝ))*High.gamma (h.P (j+1)) t) := by
  have h₀ := costEdge_pos
  refine s.moment x (Flow.edge ω) (by funext i; simp [Flow.edge,translate]) (by positivity) ?_
  intro n hn hl η δ hη hδ
  have st := s.earlier (hn.trans (Nat.le_succ _)) hl
  have hr := (st.compare hη hδ (nested f hn) (Nat.one_le_cast.mpr (Nat.succ_pos _))
    (prefix_away f n)).1
  have hm := ((edge_mem ω (hη.box st).mem).1.sub (edge_mem ω (hδ.box st).mem).1).1
  exact restrict_base (Nat.succ_pos n) hm hr

end KAM.III.Flow
