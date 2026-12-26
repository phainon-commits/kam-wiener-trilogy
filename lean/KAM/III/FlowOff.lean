import KAM.III.FlowEnvelope

/-! The fourth scaled Wiener moment of the full off-lattice current. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}


theorem current_zero (ω : ℝ) (u : Strip.Seq) : current ω u 0 = 0 := by
  funext i
  simp [current,edge,translate,conv]

theorem source_zero (ω : ℝ) (u : Strip.Seq) : source ω u 0 = 0 := by
  funext i
  simp [source,current_zero,translate]

theorem Stage.current_moment (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    Control 5 (h.U (j+1)) (reach L) (current ω (Relative.prefixLift ω f K) ξ)
      (topCost*(costCurrent*(h.P (j+1):ℝ))*High.gamma (h.P (j+1)) t) := by
  have h₀ := costCurrent_pos
  refine s.moment x (current ω (Relative.prefixLift ω f K)) (current_zero ..) (by positivity) ?_
  intro n hn hl η δ hη hδ
  have st := s.earlier (hn.trans (Nat.le_succ _)) hl
  have hr := st.full_current hη hδ (nested f hn) (Nat.one_le_cast.mpr (Nat.succ_pos _))
    (prefix_away f n)
  have hh : Relative.prefixLift ω (proj (n+1) f) K = Relative.prefixLift ω f K := by
    rw [Relative.prefixLift,proj_nested (hn.trans (Nat.le_succ _)),Relative.prefixLift]
  rw [hh] at hr
  exact restrict_base (Nat.succ_pos n) hr.1 hr.2

theorem Stage.off_moment (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (hu : 8*h.U (j+1) < h.P (j+1)) :
    let Z := current ω (Relative.prefixLift ω f K) ξ
    Control 4 (h.U (j+1)) (reach L) ((Lattice.off (h.U (j+1))).indicator Z)
      (offFactor*(h.U (j+1):ℝ)*High.gamma (h.P (j+1)) t) := by
  let p := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let F := fun η => (Lattice.off U).indicator (current ω (Relative.prefixLift ω f K) η)
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq := zero_lt_one.trans_le s.Hpos
  have ht := offFactor_pos
  change Control 4 U (reach L) (F ξ) (offFactor*(U:ℝ)*High.gamma p t)
  rw [High.gamma,show offFactor*(U:ℝ)*(t*(High.H p)^(-r)) =
    offFactor*U*(High.H p)^(-r)*t by ring]
  refine s.telescope x (F := F) (by positivity)
    (by simp only [F,current_zero,Set.indicator_zero']; exact Bound.zero _)
    (fun _ _ _ hb hle => hb.weaken hle) (bound_step (scaled_pos hU)) ?_
  intro n hn hl η δ hη hδ
  have st := s.earlier (hn.trans (Nat.le_succ _)) hl
  have hr := st.off_current hη hδ (nested f hn) (Nat.one_le_cast.mpr (Nat.succ_pos _))
    (prefix_away f n) hu
  have hh : Relative.prefixLift ω (proj (n+1) f) K = Relative.prefixLift ω f K := by
    rw [Relative.prefixLift,proj_nested (hn.trans (Nat.le_succ _)),Relative.prefixLift]
  rw [hh] at hr
  unfold F
  rw [← Set.indicator_sub']
  have he : reach L + c₁/((n+1:ℕ):ℝ) ≤ 2*reach (n+1) := by
    rw [two_mul]
    exact add_le_add_left (reach_anti (Nat.succ_pos n) hl) _
  have ha := from_strip hU (Nat.cast_pos.mpr (Nat.succ_pos n)) c₁_pos
    (by norm_num [r] : ((4:ℕ):ℝ) ≤ r-1) he hr.1 hr.2
  exact ha.weaken (extra_step hU hq (half_U h (j+1)) (s.step_low hn)
    (loss_pos _ (by norm_num [r]) c₁_pos).le costOff_pos.le (bill_nn f n))

end KAM.III.Flow
