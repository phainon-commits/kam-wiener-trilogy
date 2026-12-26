import KAM.III.PairQuietSavings
import KAM.III.FlowShift
import KAM.III.FlowNear
import KAM.III.FlowTransfer
import KAM.I.ShellReal

/-! The two genuine corrections for the quiet members of the history construction. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter
open Wiener (X proj)

variable {ω C t : ℝ} {hw : Irrational ω} {h : Realization hw} {j K L : ℕ}
  {f : X} {ξ : Seq}

theorem blocks_under (j : ℕ) : Under ((blocks j).P.curr) ((blocks j).U.curr) 0.5 := by
  have hp : 1 ≤ (↑(blocks j).P.curr : ℝ) := Nat.one_le_cast.mpr
    ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  refine ⟨hp,by positivity,?_⟩
  rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (blocks j).P_ge_square

theorem blocks_long : ∀ᶠ j in atTop, 8*(blocks j).U.curr < (blocks j).P.curr := by
  filter_upwards [blocks_P_tendsto.eventually (eventually_gt_atTop (64:ℝ))] with j hp
  have hu : (↑(blocks j).U.curr : ℝ)^2 ≤ ↑(blocks j).P.curr := (blocks j).P_ge_square
  have hU : (0:ℝ) ≤ ↑(blocks j).U.curr := by positivity
  have h₀ : 8*(↑(blocks j).U.curr : ℝ) < ↑(blocks j).P.curr := by
    by_cases hh : (↑(blocks j).U.curr : ℝ) ≤ 8
    · linarith
    · exact (mul_lt_mul_of_pos_right (lt_of_not_ge hh) (by linarith : 0 < (↑(blocks j).U.curr:ℝ))).trans_le
        (by simpa only [pow_two] using hu)
  exact_mod_cast h₀

theorem QuietThreshold.orbit {p V x y z e : ℝ} (b : QuietThreshold p) (hV : Under p V 0.5)
    (hz : Under p z (-2.0049)) (hx : Under p x 0.2601) (hy : Under p y (-1.2399))
    (he : Under p e (-0.1204)) :
    Under p (lStar p*(2*(x*(4*z)+2*Real.pi*V*quietDirectBound V z*y)+
      firstRate p*e*quietDirectBound V z)) (-0.06) := by
  have hd := b.direct hV hz
  have h₁ := hx.mul (b.base.four.mul hz)
  have h₂ := (((b.base.twopi.mul hV).mul hd).mul hy)
  have h₃ := (b.base.curvature.mul he).mul hd
  have hl := (Under.power b.base.one alpha).mul (Under.power b.base.one 0.0008)
  exact (hl.mul ((b.base.two.mul (h₁.plus h₂ b.base.two)).plus h₃ b.base.two)).relax
    (by norm_num [slack,alpha])

structure QuietReduction (ω t : ℝ) (U : ℕ) (p : ℝ) (K L : ℕ) (f : X)
    (ξ J B : Seq) : Prop where
  chart : QuietLink ω t K L f ξ
  periodic : Function.Periodic (value (keep U ξ)) (1/U)
  transmitted : Transmission U p J
  transmitted_mem : Strip.Mem (2*quietSpare L) J
  physical : Control 4 U (2*quietSpare L) B (2*quietDirectBound U (p^(-2.0049:ℝ)))
  physical_real : RealSeq B
  orbit : ∀ θ : ℝ, Near U ω p θ → ∀ R : ℝ, 0 ≤ R → R ≤ lStar p → ∀ x : ℝ,
    R*|value B (x+θ)-value B x| ≤ p^(-0.06:ℝ)
  strip_identity : ∀ z ∈ tube (quietSpare L),
    ‖Newton.lift (axis ω r 0 f) z -
      Newton.lift (Relative.prefixLift ω f K) (Newton.lift (keep U ξ) z) -
      eval J z - eval B z‖ ≤ p^(-2.29:ℝ)
  identity : ∀ x : ℝ, |Shell.realLift (axis ω r 0 f) x -
      Shell.realLift (Relative.prefixLift ω f K) (x+value (keep U ξ) x) -
      torus U J x (U*x) - value B x| ≤ p^(-2.29:ℝ)

theorem QuietPassage.reduction (w : QuietPassage h j L) (b : QuietThreshold (blocks j).P.curr)
    (g : QuietLink ω t K L f ξ)
    (a : let p := ((blocks j).P.curr:ℝ); let U := (blocks j).U.curr
      let u := Relative.prefixLift ω f K
      Entry u ξ (Flow.current ω u ξ) U (flowWidth L/2) (Slow.width K) (slowScale p) (earlyCost p)
        (p^(-0.5049:ℝ)) (p^(-1.5049:ℝ)) (p^(-2.0049:ℝ)) (firstRate p) (secondRate p))
    (anc : let p := ((blocks j).P.curr:ℝ)
      Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (Flow.radius K)
        (firstRate p) (secondRate p)) :
    let p := ((blocks j).P.curr:ℝ); let U := (blocks j).U.curr
    let u := Relative.prefixLift ω f K; let Z := Flow.current ω u ξ
    QuietReduction ω t U p K L f ξ (it U ω u ξ Z) (idirect U ω u ξ Z) := by
  intro p U u Z
  have hr := quietSpare_pos w.pos
  have hr' : 0 < 2*quietSpare L := by positivity
  have hs : quietSpare L ≤ 2*quietSpare L := by linarith only [hr]
  have he : 2*quietSpare L ≤ flowWidth L/2 := by rw [quiet_room_eq]; linarith only [hr]
  have hg : RealSeq ξ := g.good.real
  have hu : RealSeq u := Relative.prefix_real ω f K
  have hk := keep_real U hg
  have ha := unit_real.plus (a.composed_real hu hg).1
  obtain ⟨hJ,hB⟩ := a.reals ω hu hg ((ha.times (ha.translated ω)).times
    ((hg.translated ω).minus hg))
  have hV := blocks_under j
  have hh : Function.Periodic (value (keep U ξ)) (1/U) := by
    simpa using keep_period w.Upos (a.chart.plain w.scale).1 a.start 1
  have hearly := b.early hV (Under.power b.base.one (-0.5049))
    (Under.power b.base.one (-1.5049)) (Under.power b.base.one (-2.0049))
  have hoff := (w.early_est a rfl).weaken hearly.le
  have hrt := (w.it_est a).weaken (b.transmitted (Under.power b.base.one (-1.5049))).le
  have hbox : Box (quietSpare L) (Flow.radius K) ξ := by
    refine g.path.box.down hr.le ?_
    have heq : Flow.radius L=(1/4096:ℝ)/(L:ℝ) := by unfold Flow.radius Slow.width; ring
    rw [heq,quietSpare,quietGap]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hstrip : ∀ w' ∈ tube (quietSpare L),
      ‖Newton.lift (axis ω r 0 f) w' - Newton.lift u (Newton.lift (keep U ξ) w') -
        eval (it U ω u ξ Z) w' - eval (idirect U ω u ξ Z) w'‖ ≤ p^(-2.29:ℝ) := by
    intro w' hw'
    have ht := ((forget_residue w.Upos a.qpos (w.relay_est a)).plain w.scale).1
    have hd := ((w.direct_est a).plain w.scale).1
    have hi := chart_split a.start hw U (a.chart.plain w.scale).1 a.strip_a a.strip_b
    have hb := anc.transfer g.path.chart hbox U (ht.restrict hs).1
      (hd.restrict hs).1 (w.final_est a hoff) (hoff.restrict_strip hs) hi hw'
    exact hb.trans (b.remainder hV (Under.power b.base.one (-1.5049))).le
  have hJM : Strip.Mem (2*quietSpare L) (it U ω u ξ Z) :=
    ((forget_residue w.Upos a.qpos hrt).plain w.scale).1
  refine ⟨g,hh,transmission b.base w.Upos hV hr' hrt hJ,hJM,w.id_est a,hB,?_,hstrip,?_⟩
  · intro θ hθ R hR hL x
    obtain ⟨k,i,hk',hi⟩ := hθ.approx
    have h₀ := a.orbit_est hw hu hg hr' he (w.direct_est a) hθ.cells k i x
    have hb := b.orbit hV (Under.power b.base.one (-2.0049))
      ⟨b.base.one,abs_nonneg _,hk'⟩ ⟨b.base.one,abs_nonneg _,hi⟩ ⟨b.base.one,abs_nonneg _,hθ.local_shift⟩
    exact (mul_le_mul hL h₀ (abs_nonneg _) (hR.trans hL)).trans hb.le
  · intro x
    have hs' := hstrip x (by change |(x:ℂ).im| ≤ quietSpare L; simpa using hr.le)
    have hAxis : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
    rw [torus_diag,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
      Complex.ofReal_sub,Complex.ofReal_sub,Shell.axis_embedding hAxis,Shell.axis_embedding hu,
      Complex.ofReal_add]
    change ‖Newton.lift (axis ω r 0 f) x - Newton.lift u (x+(value (keep U ξ) x:ℂ)) -
      (value (it U ω u ξ Z) x:ℂ) - (value (idirect U ω u ξ Z) x:ℂ)‖ ≤ _
    have hJ' : RealSeq (it U ω u ξ Z) := hJ
    have hB' : RealSeq (idirect U ω u ξ Z) := hB
    simp only [value,hk.eval_real,hJ'.eval_real,hB'.eval_real]
    exact hs'

end KAM.III.History

namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter Topology
open Wiener (X proj)

theorem Realization.quiet_reduction {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    {C : ℝ} (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let U := (blocks j).U.curr
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      ∃ ξ J B, QuietReduction ω t U p K L f ξ J B := by
  have h₀ := Shell.small_pos 2 reg.positive r
  have hSmall : ∀ᶠ j in atTop, 3*(blocks j).t ≤ Shell.small 2 C r := by
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds (show 0 < Shell.small 2 C r/3 by positivity))] with j hj
    linarith only [hj]
  filter_upwards [h.quiet_entry reg,blocks_P_tendsto.eventually quiet_threshold_late,blocks_long,
      hSmall,blocks_t_zero.eventually (gt_mem_nhds zero_lt_one)] with j hE hT hL hS hOne
  intro hq
  dsimp only
  intro L hKL hhi f hF hB
  let p := ((blocks j).P.curr:ℝ)
  let K := ⌊High.H p⌋₊
  have hK : 0 < K := (High.natural_split hT.base.one).1
  have hK' : (K:ℝ) ≤ High.H p := Nat.floor_le (Real.rpow_nonneg hT.base.pos.le _)
  have ht : 0 < (blocks j).t := Real.rpow_pos_of_pos hT.base.pos _
  obtain ⟨ξ,hξ,hEntry⟩ := hE hq hKL hhi hF hB hS
  have hAnc := h.quiet_anchor reg j hq hK hK' (by linarith only [hS,hB,ht] : ‖f‖ ≤ Shell.small 2 C r)
  have hAnc' : Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (Flow.radius K)
      (firstRate p) (secondRate p) :=
    ⟨hAnc.pos,hAnc.mem,hAnc.deriv,hAnc.small,hAnc.second,
      hAnc.d2.trans (mul_le_of_le_one_right (by have := Slow.constant_pos 2; positivity)
        (hB.trans hOne.le)),hAnc.third,
      hAnc.d3.trans (mul_le_of_le_one_right (by have := Slow.constant_pos 3; positivity)
        (hB.trans hOne.le)),hAnc.eqn⟩
  let w : QuietPassage h j L := ⟨hq,hL,hK.trans_le hKL,hhi⟩
  exact ⟨ξ,_,_,w.reduction hT hξ hEntry hAnc'⟩

end KAM.III.History
