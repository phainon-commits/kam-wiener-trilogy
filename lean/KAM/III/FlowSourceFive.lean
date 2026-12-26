import KAM.III.FlowOff
import KAM.III.PairQuietCauchy

/-! Fifth derivative of the exact flux difference by a Cauchy estimate at each input level. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

open History (flowWidth flowWidth_pos flowWidth_anti eval_jet_strip_bound)

def fieldBound (ρ : ℝ) (f : Strip.Seq) (a : ℝ) :=
  Mem ρ f ∧ ∀ z ∈ tube ρ, ‖eval f z‖ ≤ a

theorem field_step {ρ : ℝ} (u v : Strip.Seq) (b c : ℝ) (hu : fieldBound ρ (u-v) b)
    (hv : fieldBound ρ v c) : fieldBound ρ u (b+c) := by
  have hm := (hu.1.add hv.1).1
  rw [sub_add_cancel] at hm
  refine ⟨hm,fun z hz => ?_⟩
  have he := hu.1.eval_add hv.1 hz
  rw [sub_add_cancel] at he
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hu.2 _ hz) (hv.2 _ hz))

def sourceFiveCost := (65536:ℝ)^5*costSource
theorem sourceFiveCost_pos : 0 < sourceFiveCost :=
  mul_pos (by norm_num) costSource_pos

theorem Stage.source_five (s : Stage h C t j K L) (x : Link ω t K L f ξ) :
    let p := (h.P (j+1):ℝ)
    let u := Relative.prefixLift ω f K
    fieldBound (flowWidth L) (Slow.jet 5 (source ω u ξ))
      (sourceFiveCost * (High.H p)^5 * High.gamma p t) := by
  intro p u
  have hp := zero_lt_one.trans_le s.big
  have hq := zero_lt_one.trans_le s.Hpos
  have ha := sourceFiveCost_pos
  rw [High.gamma, show sourceFiveCost*(High.H p)^5*(t*(High.H p)^(-r)) =
    sourceFiveCost*(High.H p)^5*(High.H p)^(-r)*t by ring]
  refine s.telescope x (F:=fun δ => Slow.jet 5 (source ω u δ)) (R:=fieldBound (flowWidth L))
    (by positivity) ?_ (fun _ _ _ hb hle => ⟨hb.1,fun z hz => (hb.2 z hz).trans hle⟩)
    field_step ?_
  · rw [source_zero,map_zero]
    exact ⟨mem_zero _,by simp [eval]⟩
  intro n hn hl η δ hη hδ
  have st := s.earlier (hn.trans (Nat.le_succ _)) hl
  have he := (st.compare hη hδ (nested f hn)
    (Nat.one_le_cast.mpr (Nat.succ_pos n)) (prefix_away f n)).2
  have a := st.anchor hη.low
  have hm := ((a.source_mem (hη.box st)).sub (a.source_mem (hδ.box st))).1
  have hh : Relative.prefixLift ω (proj (n+1) f) K = u := by
    rw [Relative.prefixLift,proj_nested (hn.trans (Nat.le_succ _))]
    rfl
  have ht := Nat.succ_pos n
  have hr := eval_jet_strip_bound ht hm he (by decide : 5 ≤ 7)
  rw [hh] at hr
  rw [← map_sub]
  have hv := flowWidth_anti ht hl
  refine ⟨(hr.1.restrict hv).1,fun z hz => (hr.2 z (le_trans hz hv)).trans ?_⟩
  have h₀ := Real.rpow_le_rpow_of_nonpos hq (s.step_low hn)
    (by norm_num [r] : (5:ℝ)+ -r ≤ 0)
  rw [Real.rpow_add (Nat.cast_pos.mpr ht), Real.rpow_add hq,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast] at h₀
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ ha.le) (bill_nn f n)
  simp only [unitStep,sourceFiveCost,bill] at h₁ ⊢
  rw [mul_pow]
  linarith only [h₁]

end KAM.III.Flow
