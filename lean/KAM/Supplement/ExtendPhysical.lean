import KAM.Supplement.ExtendMoments
import KAM.III.FlowAccurate
import KAM.III.FlowSourceReal
import KAM.III.FlowCurrentSix
import KAM.III.FlowEdgeSix
import KAM.III.FlowFastSeven
import KAM.III.FlowEndpoints
import KAM.III.FlowPhysical
import KAM.III.FlowReal

/-! Physical correction and the endpoint jets for a general finite history. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem small_offR :
    Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ)
      ((h.P (j+1):ℝ)^(-1.336:ℝ)) := by
  have w := passage_of_stageR s b
  have hU := Under.pairR h (j+1)
  have he := b.early hU (b.chart s.ht.le s.one) (b.current s.ht.le s.one) (b.off hU s.ht.le s.one)
  exact (w.early_est (s.inputs b g) rfl).weaken he.le

theorem transfer_stripR :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    ∀ w ∈ tube (spare L),
      ‖Newton.lift (axis ω r 0 f) w - Newton.lift u (Newton.lift (keep U ξ) w) -
        eval (it U ω u ξ Z) w - eval (idirect U ω u ξ Z) w‖ ≤ (h.P (j+1):ℝ)^(-2.29:ℝ) := by
  intro U u Z w hw'
  have l := passage_of_stageR s b
  have a := s.inputs b g
  have ho := small_offR s b g
  have hs : spare L ≤ 2*spare L := by linarith [l.room]
  have ht := ((forget_residue l.Upos a.qpos (l.relay_est a)).plain l.scale).1
  have hd := ((l.direct_est a).plain l.scale).1
  have hi := chart_split a.start hw U (a.chart.plain l.scale).1 a.strip_a a.strip_b
  have hh := (s.anchor g.low).transfer g.chart (s.true_box g) U (ht.restrict hs).1
    (hd.restrict hs).1 (l.final_est a ho) (ho.restrict_strip hs) hi hw'
  exact hh.trans (b.remainder (Under.pairR h _) (b.current s.ht.le s.one)).le

theorem transmitted_stripR :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Bound (hybrid 5 U (slowScale p) (2*spare L)) (it U ω u ξ Z) (p^(-1.336:ℝ)) :=
  ((passage_of_stageR s b).it_est (s.inputs b g)).weaken (b.transmitted s.ht.le s.one).le

theorem corrections_realR :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    RealSeq (it U ω u ξ Z) ∧ RealSeq (idirect U ω u ξ Z) := by
  have a := s.inputs b g
  have hr := Relative.prefix_real ω f K
  have ha := unit_real.plus (a.composed_real hr g.real).1
  exact a.reals ω hr g.real ((ha.times (ha.translated ω)).times
    ((g.real.translated ω).minus g.real))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem fifth_stepR (x : ℝ) :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet Z 5 (x+ω)-evalJet Z 5 x| ≤ frequency V ^ 5 * (sourceFiveCost*High.gamma p t) := by
  intro V p Z
  have w := passage_of_stageR s b
  have a := s.inputs b g
  rw [← backward_jet (reach_pos s.Lpos) (a.all.plain w.scale).1,evalJet,← jets_eq]
  have h₁ := (s.source_five g).2 (x+ω:ℝ) (by
    change |((↑(x+ω:ℝ)):ℂ).im| ≤ History.flowWidth L
    simpa using (History.flowWidth_pos s.Lpos).le)
  refine ((Complex.abs_re_le_norm _).trans h₁).trans ?_
  rw [mul_comm sourceFiveCost,mul_assoc]
  have hV : 0 < V := w.scale
  have he : High.H p ≤ frequency V :=
    (half_UR h _).trans (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hV.le)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans s.Hpos) he 5)
    (mul_nonneg sourceFiveCost_pos.le (gamma_nn b.pos s.ht.le))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem main_sixR (x : ℝ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet (keep U Z) 6 x| ≤ frequency U ^ 6 *
      (2*p*(sourceFiveCost*High.gamma p t)+allRate p t) := by
  intro U p Z
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have ha := unit_real.plus (a.composed_real (Relative.prefix_real ω f K) g.real).1
  have hZ : RealSeq Z := (ha.times (ha.translated ω)).times ((g.real.translated ω).minus g.real)
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hb := (a.all.project (scaled_pos w.scale) (multiples U)).extra w.scale w.room 2 h₂
  have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
    (a.all.plain w.scale).1 hZ (fifth_stepR s b g) hb x
  exact hc.trans (component_five (Nat.one_le_cast.mpr w.Upos) b.pos
    (mul_nonneg sourceFiveCost_pos.le (gamma_nn b.pos s.ht.le))
    (a.all.jets w.scale a.start).nn (b.strip_pair (root_PR h _) s.hi))

theorem tail_sixR (x : ℝ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet (Lattice.drop U Z) 6 x| ≤ frequency U ^ 6 * (p*(offFactor*High.gamma p t)) := by
  intro U p Z
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hb := a.part.extra w.scale w.room 2 h₂ x
  rw [partRate,mul_comm offFactor,mul_assoc (h.U (j+1):ℝ)] at hb
  exact hb.trans (off_six (Nat.one_le_cast.mpr w.Upos) b.pos
    (mul_nonneg offFactor_pos.le (gamma_nn b.pos s.ht.le))
    (b.strip_pair (root_PR h _) s.hi))

theorem current_jetsR :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    Jets 6 (frequency V) Z (sixthCost*p*High.gamma p t) := by
  intro V p Z
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have hv := le_frequency w.scale.le
  have h₁ : allRate p t ≤ sixthCost*p*High.gamma p t := by
    unfold allRate sixthCost
    apply mul_le_mul_of_nonneg_right _ (gamma_nn b.pos s.ht.le)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ b.pos.le
    linarith only [sourceFiveCost_pos,offFactor_pos]
  refine ((a.all.jets w.scale a.start).weaken (w.scale.le.trans hv) h₁).extend ?_
  intro x
  rw [jet_split (U:=h.U (j+1)) (reach_pos s.Lpos) (a.all.plain w.scale).1]
  refine (abs_add_le ..).trans ((add_le_add (main_sixR s b g x) (tail_sixR s b g x)).trans ?_)
  unfold allRate sixthCost
  exact le_of_eq (by dsimp [V,p,frequency]; ring)

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem turn_jetsR :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    Jets 6 (frequency V) (edge ω ξ) (turnCost*p*High.gamma p t) := by
  intro V p
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have ht : spare L < reach L := by rw [reach_eq]; linarith [w.room]
  have hd := a.conduct_jets w.room ht (b.slope_price (root_PR h _) s.hi s.ht s.one) ω
  have hr := recip_real a.strip_a a.start (a.composed_real (Relative.prefix_real ω f K) g.real).1
  have hb : RealSeq (conduct ω (slowLift ω K f) ξ) := hr.times (hr.translated ω)
  have he := hd.product (current_jetsR s b g) (w.scale.le.trans (le_frequency w.scale.le))
    (reach_pos s.Lpos) ((a.full_coefficient ω).plain w.scale).1 (a.all.plain w.scale).1 hb
  rw [conduct_cancel a.start ω (a.chart.plain w.scale).1 a.strip_a] at he
  rw [turnCost,show 2^6*16*sixthCost*p*High.gamma p t =
    2^6*(16*(sixthCost*p*High.gamma p t)) by ring]
  exact he

theorem turn_stepR (hn : n ≤ 6) (x : ℝ) :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    |evalJet ξ n (x+ω)-evalJet ξ n x| ≤ frequency V ^ n * (turnCost*p*High.gamma p t) := by
  intro V p
  have a := s.inputs b g
  rw [← evalJet_edge (a.chart.plain a.scale).1 (reach_pos s.Lpos)]
  exact turn_jetsR s b g n hn x

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem fast_jetsR :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    Jets 7 (frequency U) (keep U ξ) (seventhCost*p^2*High.gamma p t) := by
  intro U p
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have hu : (1:ℝ) ≤ U := Nat.one_le_cast.mpr w.Upos
  have hγ := gamma_nn b.pos s.ht.le
  have h₀ := (a.proj.jets a.scale a.start).nn
  have h₁ : 0 ≤ turnCost*p*High.gamma p t :=
    mul_nonneg (mul_nonneg turnCost_pos.le b.pos.le) hγ
  have he : 2*p*(turnCost*p*High.gamma p t)+chartRate p t =
      seventhCost*p^2*High.gamma p t := by unfold chartRate seventhCost; ring
  have h₂ : ((2:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have h₃ : ((3:ℕ):ℝ) * spare L ≤ reach L := by rw [reach_eq]; push_cast; linarith [w.room]
  have hm := (a.chart.plain a.scale).1
  rw [← he]
  have hl : chartRate p t ≤ 2*p*(turnCost*p*High.gamma p t)+chartRate p t :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) b.pos.le) h₁)
  refine (((a.proj.jets a.scale a.start).weaken
    (w.scale.le.trans (le_frequency w.scale.le)) hl).extend ?_).extend ?_
  · intro x
    have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
      hm g.real (turn_stepR s b g (by decide : 5 ≤ 6))
      (a.proj.extra w.scale w.room 2 h₂) x
    exact hc.trans (component_five hu b.pos h₁ h₀ (b.strip_pair (root_PR h _) s.hi))
  · intro x
    have hc := full_gain (CF.pair hw (h.index (j+1))) (reach_pos s.Lpos)
      hm g.real (turn_stepR s b g (by decide : 6 ≤ 6))
      (a.proj.extra w.scale w.room 3 h₃) x
    exact hc.trans (component_six hu b.pos h₁ h₀ (b.strip_triple (root_PR h _) s.hi))

theorem basic_jetsR (hn : 2 ≤ n) (hn' : n ≤ 5) (x : ℝ) :
    |evalJet (keep (h.U (j+1)) ξ) n x| ≤
      (4*(2*Real.pi)^n*oscillationCost)*t*(h.P (j+1):ℝ)^(((n:ℝ)-r+4)/2) := by
  have w := passage_of_stageR s b
  obtain ⟨hl,hh⟩ := h.P_bounds (j+1)
  exact ((s.osc_jet g (by omega) hn').value_le (reach_pos s.Lpos).le x).trans
    (sharp_jet_power w.scale b.pos (by exact_mod_cast hl) (by exact_mod_cast hh) hn s.ht.le)

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem endpointsR :
    EndpointJets (slowLift ω K f) (keep (h.U (j+1)) ξ) (h.U (j+1)) (h.P (j+1)) endpointCost := by
  let U := h.U (j+1)
  let p := (h.P (j+1):ℝ)
  have w := passage_of_stageR s b
  have a := s.inputs b g
  have hV := w.scale
  have hp := b.pos
  have hK : (K:ℝ) ≤ U := by
    have hh : 2*High.H p ≤ p^(0.5:ℝ) :=
      ((b.two.mul (Under.power b.one 0.49999)).relax (by norm_num [slack])).le
    have hv : p^(0.5:ℝ) ≤ 2*U := root_PR h _
    exact s.Ku.trans (by linarith)
  have hS := Relative.width_pos s.Kpos
  obtain ⟨hc,h₁,h₂,h₃,h₄⟩ := endpoint_costs
  refine ⟨endpointCost_ge, lift_jet_diff (reach_pos s.Lpos) (a.proj.plain hV).1,
    slope_jet_diff hS (unstrip a.slow).1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have he := ((a.proj.jets hV a.start) 1 (by decide) x).trans
      (first_small b (Under.pairR h _) s.ht s.one)
    simp only [evalJet, fourierJet_succ, fourierJet_zero,abs_le] at he
    rw [liftJet,physicalSlope]
    constructor <;> linarith
  · intro k hk x
    exact (fast_jetsR s b g (k+2) (by omega) x).trans
      (fast_scale_seven b.one hV (by exact_mod_cast (h.P_bounds (j+1)).1) s.ht s.one hk)
  · intro x
    have he := abs_le.mp (a.slow.value_le hS.le x)
    rw [slope_jet_zero,physicalSlope]
    unfold value at he
    constructor <;> linarith
  · intro x
    rw [slope_jet_one]
    exact (a.first.value_le hS.le x).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  · intro k hk x
    exact (slow_scaled_jet s.Kpos hK hp a.second hk x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))
  · intro x
    have he := basic_jetsR s b g (by decide : 2 ≤ 2) (by decide) x
    rw [show (((2:ℕ):ℝ)-r+4)/2 = (0.495:ℝ) by norm_num [r]] at he
    have hB : 0 ≤ basicCost 2 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact he.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB s.one).trans h₃) (by positivity))
  · intro x
    have he := basic_jetsR s b g (by decide : 2 ≤ 3) (by decide) x
    rw [show (((3:ℕ):ℝ)-r+4)/2 = (0.995:ℝ) by norm_num [r]] at he
    have hB : 0 ≤ basicCost 3 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact he.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB s.one).trans h₄) (by positivity))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice

variable (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)

include s b g

theorem physical_stripR :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Control 4 U (2*spare L) (idirect U ω u ξ Z)
      (directCost*(U:ℝ)^2*High.gamma (h.P (j+1)) t) := by
  exact ((passage_of_stageR s b).id_est (s.inputs b g)).weaken
    (by unfold directCost directBound partRate; ring_nf; exact le_rfl)

theorem orbit_controlR :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    let J := idirect U ω u ξ Z
    ∀ θ, Near U ω p θ → ∀ R : ℝ, 0 ≤ R → R ≤ lStar p → ∀ x : ℝ,
      R*|value J (x+θ)-value J x| ≤ p^(-0.06:ℝ) := by
  intro U p u Z J θ hθ R hR hL x
  obtain ⟨k,i,hk,hi⟩ := hθ.approx
  have w := passage_of_stageR s b
  have hh := s.inputs b g
  have ht : 0 < 2*spare L := by linarith [w.room]
  have he : 2*spare L ≤ reach L := by rw [reach_eq]; linarith [w.room]
  have h₀ := hh.orbit_est hw (Relative.prefix_real ω f K) g.real ht he
    (w.direct_est hh) hθ.cells k i x
  have hU := Under.pairR h (j+1)
  have hb := b.orbit hU (b.off hU s.ht.le s.one)
    ⟨b.one,abs_nonneg _,hk⟩ ⟨b.one,abs_nonneg _,hi⟩ ⟨b.one,abs_nonneg _,hθ.local_shift⟩
  exact (mul_le_mul hL h₀ (abs_nonneg _) (hR.trans hL)).trans hb.le

theorem physicalR :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Physical U ω (h.P (j+1)) t (idirect U ω u ξ Z) := by
  refine ⟨(corrections_realR s b g).2,value_periodic _,?_,orbit_controlR s b g⟩
  intro k hk x
  have w := passage_of_stageR s b
  have hr : 0 < 2*spare L := by linarith [w.room]
  refine ((physical_stripR s b g).physical_iter w.scale hr (by omega : k ≤ 4) x).trans ?_
  rw [mul_pow,jetCost,pow_add]
  have h₁ := pow_le_pow_right₀ (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi]) hk
  have h₂ := directCost_pos
  have h₃ := gamma_nn b.pos s.ht.le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ h₂.le) (by positivity)) h₃)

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

theorem StageR.reduction (s : StageR h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Reduction ω t U p K L f ξ (it U ω u ξ Z) (idirect U ω u ξ Z) := by
  intro U p u Z
  have w := passage_of_stageR s b
  have hr : 0 < 2*Flow.spare L := by linarith [w.room]
  have ht := transmission b w.Upos (Under.pairR h _) hr
    (transmitted_stripR s b g) (corrections_realR s b g).1
  have hv : Function.Periodic (value (keep U ξ)) (1/U) := by
    simpa using keep_period w.Upos g.mem (Relative.width_pos s.Lpos).le 1
  refine ⟨g,hv,ht,physicalR s b g,?_⟩
  intro x
  have hs := transfer_stripR s b g x (by
    change |(x:ℂ).im| ≤ Flow.spare L
    simpa using w.room.le)
  have ha : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
  have hl : RealSeq u := Relative.prefix_real ω f K
  have hk := keep_real U g.real
  have hJ : RealSeq (it U ω u ξ Z) := (corrections_realR s b g).1
  have hB : RealSeq (idirect U ω u ξ Z) := (corrections_realR s b g).2
  rw [torus_diag,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_sub,Complex.ofReal_sub,Shell.axis_embedding ha,Shell.axis_embedding hl,
    Complex.ofReal_add]
  simp only [value,hk.eval_real,hJ.eval_real,hB.eval_real]
  exact hs.trans (Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (-2.29:ℝ) ≤ -2.18))

end KAM.III.Flow
