import KAM.Supplement.ExtendEarly
import KAM.III.FlowPass
import KAM.III.FlowParts
import KAM.III.FlowRoom

import KAM.Supplement.ExtendEntry
import KAM.Supplement.ExtendLattice
import KAM.III.FlowCurrent
import KAM.III.FlowLayers
import KAM.III.FlowBasic
import KAM.III.FlowEnvelope
import KAM.III.FlowOff
import KAM.III.FlowSourceFive
import KAM.III.FlowInputs

/-! Exact strip transport of the current and its moments. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}

theorem StageR.full_current (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let u := Relative.prefixLift ω f K
    let Z := current ω u ξ-current ω u ζ
    Mem (radius L) Z ∧
    size (radius L) Z ≤ costCurrent*(h.P (j+1):ℝ)*unitStep S f g := by
  let p := (h.P (j+1):ℝ)
  let u := Relative.prefixLift ω f K
  let B := window movement drive p t
  let w := unitStep S f g
  let ρ := radius L
  have hB : 0 ≤ B := s.valid.hB
  have hp : 0 < p := s.valid.hp
  have hw : 0 ≤ w := step_nn hs f g
  have a := s.anchor x.low
  have a₁ := x.boxR s
  have a₂ := y.boxR s
  have hX := ((x.mem.sub y.mem).1.restrict ((le_add_of_nonneg_right a₁.nn).trans
    (radius_le s.Lpos))).2.trans (s.charts x y he hs ha)
  have hm := s.valid.hM
  have h₀ : size ρ (pair ω u ξ-pair ω u ζ)*size ρ (Flow.edge ω ξ) ≤ p*w := by
    have hk : size ρ (Flow.edge ω ξ) ≤ B := (s.edge x).trans
      (by rw [show B = 2*limit p t from window_eq p t]; linarith [limit_pos hp s.ht])
    have h₁ := (a.pair_change a₁ a₂).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX hm) (by norm_num))
    have h₂ := mul_le_mul h₁ hk (size_nonneg ..) ((size_nonneg ..).trans h₁)
    have h₃ := mul_le_of_le_one_left (mul_nonneg hp.le hw) s.valid.drift
    exact h₂.trans (le_trans (le_of_eq (by unfold B w p; ring :
      4*(rate (h.P (j+1))*(movement*(h.P (j+1):ℝ)^2*unitStep S f g))*B =
        4*rate (h.P (j+1))*movement*(h.P (j+1):ℝ)*window movement drive (h.P (j+1)) t*(p*w))) h₃)
  have h₄ := (s.compare x y he hs ha).1
  have h₅ := mul_le_mul (a.pair_bound a₂).2.2 h₄ (size_nonneg ..) (by norm_num)
  have hm := size_diff_prod a₁.nn (a.pair_bound a₁).1 (edge_mem ω a₁.mem).1
    (a.pair_bound a₂).1 (edge_mem ω a₂.mem).1
  exact ⟨((a.current_mem a₁).sub (a.current_mem a₂)).1,
    hm.trans ((add_le_add h₀ h₅).trans_eq (by unfold costCurrent p w; ring))⟩

theorem StageR.off_current (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) (hu : 8*h.U (j+1) < h.P (j+1)) :
    let u := Relative.prefixLift ω f K
    let Z := (Lattice.off (h.U (j+1))).indicator (current ω u ξ-current ω u ζ)
    Mem (2*reach L) Z ∧ size (2*reach L) Z ≤
      costOff*((h.U (j+1):ℝ)+L)*unitStep S f g := by
  let U := h.U (j+1)
  have hu' : 0 < U := ReadyPairs.den_pos hw _
  let w : Window ω (U-1) := ⟨CF.pair hw (h.index (j+1)),show U ≤ 8*(U-1+1) by omega,
    show 8*(U-1+1) < h.P (j+1) by rw [Nat.sub_add_cancel hu']; exact hu,hw,_,rfl⟩
  have hb : 8*(w.P:ℝ) ≤ w.Q := by exact_mod_cast hu.le
  have a := s.anchor x.low
  have hm := ((a.source_mem (x.boxR s)).sub (a.source_mem (y.boxR s))).1
  have ht := energy_open (radius_pos s.Lpos) (fun _ _ hr => (hm.restrict hr.le).1)
    (fun z hz => (s.compare x y he hs ha).2 z hz.le)
  have hZ := Lattice.off_currentR h hb
    (den_mono hw (h.index_mono (Nat.zero_le (j+1)))) s.Lpos s.hi c₁_pos
    (show c₁/L ≤ 2*reach L from by change reach L ≤ _; linarith [reach_pos s.Lpos])
    ht (source_sub ..)
  rw [show radius L-2*reach L = 2*reach L by rw [radius_eq]; ring] at hZ
  exact ⟨hZ.1,hZ.2.trans_eq (by change Lattice.offCost c₁*((U:ℝ)+L)*_ = _; unfold costOff U; ring)⟩

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}

theorem StageR.earlier (s : StageR h C t j K L) (hn : K ≤ n) (hL : n ≤ L) :
    StageR h C t j K n := by
  refine ⟨s.reg,s.ht,s.small,s.one,s.spare,s.split,hn,(Nat.cast_le.mpr hL).trans s.hi,?_,s.valid⟩
  exact fun i hi => (s.guard i hi).trans (weight_mono (radius_anti (s.Kpos.trans_le hn) hL) _)

theorem StageR.unique (s : StageR h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L f ζ) :
    ξ = ζ := by
  have hh := s.charts x y rfl (le_refl (1:ℝ)) (by rw [sub_self]; intro i; simp)
  simp only [unitStep,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp ((x.mem.sub y.mem).1.size_eq_zero hh)

theorem StageR.telescope (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    {F : Strip.Seq → Strip.Seq} {R : Strip.Seq → ℝ → Prop} {a : ℝ}
    (ha : 0 ≤ a) (hz : R (F 0) 0)
    (hm : ∀ u b c, R u b → b ≤ c → R u c)
    (hadd : ∀ u v b c, R (u-v) b → R v c → R u (b+c))
    (hs : ∀ n : ℕ, K ≤ n → n+1 ≤ L →
      ∀ η δ, Link ω t K (n+1) (proj (n+1) f) η → Link ω t K (n+1) (proj n f) δ →
        R (F η-F δ) (a*bill f n)) :
    R (F ξ) (a*t) := by
  have ht (n : ℕ) (hk : K ≤ n) (hn : n ≤ L)
      (η : Strip.Seq) (he : Link ω t K n (proj n f) η) :
      R (F η) (a*(‖proj n f‖-‖proj K f‖)) := by
    induction n, hk using Nat.le_induction generalizing η with
    | base =>
      rw [(s.earlier le_rfl hn).unique he ((s.earlier le_rfl hn).start x.low),sub_self,mul_zero]
      exact hz
    | succ n hk ih =>
      have hl := (Nat.le_succ _).trans hn
      obtain ⟨δ,hd⟩ := (s.earlier hk hl).new ((Wiener.proj_norm n f).trans x.low)
        (Wiener.proj_idem n f)
      have hu := hadd _ _ _ _ (hs n hk hn η δ he
        (hd.widen (s.Kpos.trans_le hk) (Nat.le_succ _))) (ih hl δ hd)
      refine hm _ _ _ hu (le_of_eq ?_)
      rw [bill_eq]
      ring
  have hx : Link ω t K L (proj L f) ξ := by rw [x.finite]; exact x
  exact hm _ _ _ (ht L s.lo le_rfl ξ hx) (mul_le_mul_of_nonneg_left
    (((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)).trans x.low) ha)

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

theorem StageR.oscillation (s : StageR h C t j K L) (x : Link ω t K L f ξ) :
    let V := (h.U (j+1):ℝ)
    Control 5 V (reach L) (Lattice.oscillation (h.U (j+1)) ξ)
      (oscillationCost*(h.P (j+1):ℝ)^2*V^(-r)*t) := by
  intro V
  let U := h.U (j+1)
  have hu : 0 < U := ReadyPairs.den_pos hw _
  have hv : 0 < V := Nat.cast_pos.mpr hu
  have hc := oscillationCost_pos
  refine s.telescope x (F := Lattice.oscillation U) (by positivity)
    (by simpa [Lattice.oscillation] using Bound.zero (scaled 5 V (reach L)))
    (fun _ _ _ hb hle => hb.weaken hle) (bound_step (scaled_pos hv)) ?_
  intro n hn hl η δ hη hδ
  rw [oscillation_diff]
  have H := (s.earlier (hn.trans (Nat.le_succ _)) hl).charts hη hδ (nested f hn)
    (Nat.one_le_cast.mpr (Nat.succ_pos _)) (prefix_away f n)
  have ht : 0 < ((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hr : reach L + c₁/((n+1:ℕ):ℝ) ≤ Slow.width (n+1) := by
    change reach L + reach (n+1) ≤ _
    have hh := reach_anti (Nat.succ_pos _) hl
    have h₁ := radius_eq (n+1)
    have h₂ := radius_le (Nat.succ_pos n)
    linarith only [hh,h₁,h₂,reach_pos (Nat.succ_pos n)]
  have hg := high_price hu ht c₁_pos (by norm_num [r] : ((5:ℕ):ℝ) ≤ r)
    hr (hη.mem.sub hδ.mem).1 H
  refine hg.weaken (le_of_eq ?_)
  change loss 5 r c₁ * (_/V)^r * (movement * _ * (_^(-r)*bill f n)) = _
  unfold oscillationCost
  rw [← ratio_cancel hv ht]
  ring

theorem StageR.osc_jet (s : StageR h C t j K L) (x : Link ω t K L f ξ) (hn : 0 < n)
    (hn' : n ≤ 5) :
    let V := (h.U (j+1):ℝ)
    Bound (weight (reach L)) (fourierJet n (keep (h.U (j+1)) ξ))
      ((2*Real.pi*V)^n*(oscillationCost*(h.P (j+1):ℝ)^2*V^(-r)*t)) := by
  have hv : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  rw [← jets_eq,← ordinary_jet _ _ hn,jets_eq]
  exact (s.oscillation x).fourier hv hn'

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}

theorem StageR.step_low (s : StageR h C t j K L) (hn : K ≤ n) :
    High.H (h.P (j+1)) ≤ ((n+1:ℕ):ℝ) := by
  rw [Nat.cast_succ]
  exact s.Kl.trans (add_le_add_left (Nat.cast_le.mpr hn) _)

theorem StageR.moment (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (F : Strip.Seq → Strip.Seq) (hz : F 0 = 0) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ n : ℕ, K ≤ n → n+1 ≤ L →
      ∀ η δ, Link ω t K (n+1) (proj (n+1) f) η → Link ω t K (n+1) (proj n f) δ →
        let u := F η-F δ
        Mem (2*reach (n+1)) u ∧
        size (2*reach (n+1)) u ≤ A*unitStep ((n+1:ℕ):ℝ) (proj (n+1) f) (proj n f)) :
    Control 5 (h.U (j+1)) (reach L) (F ξ)
      (topCost*A*High.gamma (h.P (j+1)) t) := by
  let p := (h.P (j+1):ℝ)
  have hU' : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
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
  exact ha.weaken (regular_step hU' hq (half_UR h (j+1)) (s.step_low hn)
    (loss_pos _ (by norm_num [r]) c₁_pos).le hA (bill_nn f n))

theorem StageR.chart_moment (s : StageR h C t j K L) (x : Link ω t K L f ξ) :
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

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}

theorem StageR.current_moment (s : StageR h C t j K L) (x : Link ω t K L f ξ) :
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

theorem StageR.off_moment (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (hu : 8*h.U (j+1) < h.P (j+1)) :
    let Z := current ω (Relative.prefixLift ω f K) ξ
    Control 4 (h.U (j+1)) (reach L) ((Lattice.off (h.U (j+1))).indicator Z)
      (offFactor*(h.U (j+1):ℝ)*High.gamma (h.P (j+1)) t) := by
  let p := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let F := fun η => (Lattice.off U).indicator (current ω (Relative.prefixLift ω f K) η)
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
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
  exact ha.weaken (extra_step hU hq (half_UR h (j+1)) (s.step_low hn)
    (loss_pos _ (by norm_num [r]) c₁_pos).le costOff_pos.le (bill_nn f n))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice
open History (flowWidth flowWidth_pos flowWidth_anti eval_jet_strip_bound)

theorem StageR.source_five (s : StageR h C t j K L) (x : Link ω t K L f ξ) :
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
  have hm := ((a.source_mem (hη.boxR st)).sub (a.source_mem (hδ.boxR st))).1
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

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : ReadyPairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

structure PassageR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j L : ℕ) : Prop where
  long : 8*h.U (j+1) < h.P (j+1)
  pos : 0 < L
  hi : (L:ℝ) ≤ High.M (h.P (j+1))

namespace PassageR

variable (b : PassageR h j L)

include b

theorem room : 0 < spare L := spare_pos b.pos

theorem Upos : 0 < h.U (j+1) := by have := b.pos; exact ReadyPairs.den_pos hw _

theorem scale : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr b.Upos

theorem off_pass (ht : τ + spare L ≤ ρ)
    (hf : Control d (h.U (j+1)) ρ Z a) :
    Control d (h.U (j+1)) τ (inverseOff (h.U (j+1)) ω Z)
      (single c₂ * h.U (j+1) * a) := by
  let w := jumpWindowR h (j+1) b.long
  have he : 8*(w.P:ℝ) ≤ w.Q := by exact_mod_cast b.long.le
  have hs : c₂/L ≤ ρ-τ := by change spare L ≤ _; linarith
  have hn := inverse_controlR (w:=w) h he
    (den_mono hw (h.index_mono (Nat.zero_le (j+1)))) b.pos b.hi c₂_pos hs hf
  rw [sub_sub_cancel] at hn
  exact hn

theorem strip_pass (ht : τ + spare L ≤ ρ) (hf : Bound (weight ρ) Z a) :
    Bound (weight τ) (inverseOff (h.U (j+1)) ω Z) (single c₂ * h.U (j+1) * a) := by
  have hm : Control 0 (h.U (j+1)) ρ Z a := by
    simpa [Control,funext (show ∀ k, scaled 0 (h.U (j+1)) ρ k = weight ρ k by
      intro k; simp [scaled])] using hf
  have hh := (b.off_pass ht hm).plain b.scale
  exact strip hh.1 hh.2

theorem relay_pass (hτ : 0 ≤ τ) (ht : τ + spare L ≤ ρ) (hq : 0 < q)
    (hf : Bound (enriched d (h.U (j+1)) q (earlyCost (h.P (j+1))) ρ) Z a) :
    Bound (hybrid d (h.U (j+1)) q τ) (inverseOff (h.U (j+1)) ω Z)
      (translateCost c₂ * earlyCost (h.P (j+1)) * a) := by
  have hs : c₂/L ≤ ρ-τ := by change spare L ≤ _; linarith
  have hn := inverse_hybridR h j b.long b.pos b.hi c₂_pos hs (by linarith : ρ-τ ≤ ρ) hq hf
  rw [sub_sub_cancel] at hn
  exact hn

end PassageR

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : ReadyPairs hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

variable (w : PassageR h j L)
  (s : Entry u ξ Z (h.U (j+1)) (reach L) σ q (earlyCost (h.P (j+1))) x y z m n)

include w s

namespace PassageR

theorem direct_est :
    Control 4 (h.U (j+1)) (2*spare L) (direct (h.U (j+1)) ω u ξ Z)
      (directBound (h.U (j+1)) z) :=
  w.off_pass (by rw [reach_eq]; linarith [w.room]) (s.direct_input ω)

theorem id_est :
    Control 4 (h.U (j+1)) (2*spare L) (idirect (h.U (j+1)) ω u ξ Z)
      (2*directBound (h.U (j+1)) z) := by
  have hr := w.room
  have hf := s.factor_hybrid (by positivity : 0 ≤ 2*spare L) (by rw [reach_eq]; linarith)
  have hg := (forget_residue w.Upos s.qpos hf).lower w.scale (by decide : 4 ≤ 5) le_rfl
  exact hg.mul (w.direct_est s) (scaled_good w.scale (by positivity))

theorem relay_est :
    Bound (hybrid 5 (h.U (j+1)) q (2*spare L)) (relay (h.U (j+1)) ω u ξ Z)
      (relayBound (h.P (j+1)) y) :=
  w.relay_pass (by linarith [w.room]) (by rw [reach_eq]; linarith [w.room]) s.qpos (s.relay_input ω)

theorem it_est :
    Bound (hybrid 5 (h.U (j+1)) q (2*spare L)) (it (h.U (j+1)) ω u ξ Z)
      (2*relayBound (h.P (j+1)) y) := by
  have hr := w.room
  exact (s.factor_hybrid (by positivity) (by rw [reach_eq]; linarith)).mul (w.relay_est s)
    (hybrid_good w.Upos s.qpos (by positivity))

theorem error_est (ha : 0 ≤ a) (ht : τ ≤ reach L) (hb : a + spare L ≤ τ)
    (he : Bound (weight τ) (Lattice.drop (h.U (j+1)) ξ) e) :
    Bound (weight a) (inverseOff (h.U (j+1)) ω (mismatch (h.U (j+1)) ω u ξ Z))
      (errorBound (h.U (j+1)) m e y) :=
  w.strip_pass hb (s.difference ω (by linarith [w.room]) ht he)

theorem early_est (hZ : Z = current ω u ξ) :
    Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ)
      (earlyBound (h.U (j+1)) (h.P (j+1)) m x y z) := by
  have hh := chart_split s.start hw (h.U (j+1)) (s.chart.plain w.scale).1 s.strip_a s.strip_b
  dsimp only at hh
  rw [← hZ] at hh
  have hr := w.room
  have he := w.error_est s (by positivity : 0 ≤ 2*spare L) le_rfl
    (by rw [reach_eq]; linarith) s.init
  have ht := (forget_residue w.Upos s.qpos (w.relay_est s)).plain w.scale
  have hd := (w.direct_est s).plain w.scale
  rw [hh]
  exact ((strip ht.1 ht.2).add (strip hd.1 hd.2) (weight_pos _)).add he (weight_pos _)

theorem final_est (he : Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ) e) :
    Bound (weight (spare L)) (inverseOff (h.U (j+1)) ω (mismatch (h.U (j+1)) ω u ξ Z))
      (errorBound (h.U (j+1)) m e y) :=
  w.error_est s w.room.le (by rw [reach_eq]; linarith [w.room]) (by linarith) he

end PassageR

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open Filter KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j L K : ℕ}

namespace Threshold

variable (d : Threshold p)

include d

end Threshold

theorem root_PR (h : ReadyPairs hw) (j : ℕ) : (h.P j:ℝ)^(0.5:ℝ) ≤ 2*(h.U j:ℝ) := by
  rw [show (0.5:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  have hl : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast (h.P_bounds j).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (h.U j:ℝ)]⟩

theorem passage_of_stageR {C : ℝ} (s : StageR h C t j K L) (d : Threshold (h.P (j+1))) :
    PassageR h j L :=
  ⟨by exact_mod_cast d.separated (Under.pairR h (j+1)),s.Lpos,s.hi⟩

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

theorem StageR.inputs (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ) :
    let u := slowLift ω K f
    ChartData (h.U (j+1)) (h.P (j+1)) t K L u ξ (current ω u ξ) := by
  let p := (h.P (j+1):ℝ)
  have hp := b.pos
  have hm := passage_of_stageR s b
  have a := s.anchor g.low
  have hD : Bound (weight (Slow.width K)) (D (slowLift ω K f)) (1/8) := by
    have he : Slow.width K = 8*radius K := by unfold radius; ring
    rw [he]
    exact strip a.deriv (a.small.trans (by norm_num))
  have hjet (i : ℕ) {δ : ℝ} (hi : Slow.budgetR i δ) :
      Bound (weight (Slow.width K)) (Slow.jet i (slowLift ω K f)) (Slow.constant i * p^δ) := by
    obtain ⟨hj,hb⟩ := Slow.slow_momentR h s.reg j (s.force_small g.low) s.Ku hi
    have hi' := Slow.constant_pos i
    exact strip hj (hb.trans (mul_le_of_le_one_right (by positivity) (g.low.trans s.one)))
  exact ⟨hm.Upos,(reach_pos s.Lpos).le,Real.rpow_pos_of_pos hp _,Real.rpow_pos_of_pos hp _,
    s.chart_moment g,s.current_moment g,s.off_moment g hm.long,hD,
    hjet 2 (δ:=0.0484) (by simpa using Slow.budget_twoR),
    hjet 3 (δ:=0.14) (by simpa using Slow.budget_threeR),
    b.room s.Kpos s.lo s.Ku (root_PR h _) (b.chart s.ht.le s.one),b.slope_budget⟩

theorem StageR.true_box (s : StageR h C t j K L) (g : Link ω t K L f ξ) :
    Box (Flow.spare L) (radius K) ξ := by
  apply (g.boxR s).down (spare_pos s.Lpos).le
  rw [radius_eq,reach_eq]
  linarith [spare_pos s.Lpos]

end KAM.III.Flow
