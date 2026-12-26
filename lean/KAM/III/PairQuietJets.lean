import KAM.III.PairQuietCompare

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux KAM.II KAM.III.Flow Filter
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω}

structure QuietLink (ω t : ℝ) (K L : ℕ) (f : X) (ξ : Seq) : Prop where
  finite : proj L f=f
  budget : ‖f‖ ≤ t
  good : Relative.Good ω f K L ξ
  path : Flow.Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
    (axis ω r 0 f) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K f)

theorem QuietLink.same_slow {t : ℝ} {K L : ℕ} {f g : X} {ξ : Seq}
    (x : QuietLink ω t K L f ξ) (he : proj K f=proj K g) :
    Flow.Path ω (Jet.unpack r (proj K g)) (Relative.prefixLift ω g K) ξ
      (axis ω r 0 f) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K f) := by
  have hx := x.path
  unfold Relative.prefixLift at hx ⊢
  rw [he] at hx
  exact hx

def quietRate (p : ℝ) : ℝ := Flow.cap Flow.slowFactor p

theorem Realization.quiet_anchor_enlarge (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {K : ℕ} {f : X}
    (hK : 0 < K) (hK' : (K:ℝ) ≤ High.H (blocks j).P.curr)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (h₁ : ‖f‖ ≤ 1) :
    Flow.Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (Flow.radius K)
      (quietRate (blocks j).P.curr) (quietRate (blocks j).P.curr) := by
  have hp : 1 ≤ ((blocks j).P.curr:ℝ) := Nat.one_le_cast.mpr
    ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have ha := h.quiet_anchor reg j hq hK hK' hf
  have h (i : ℕ) (hi : i=2 ∨ i=3) {δ : ℝ} (hδ : δ ≤ 0.14) :
      Slow.constant i * ((blocks j).P.curr:ℝ)^δ * ‖f‖ ≤ quietRate (blocks j).P.curr := by
    have hs : Slow.constant i ≤ Flow.slowFactor := by
      unfold Flow.slowFactor
      rcases hi with rfl|rfl <;> linarith [Slow.constant_pos 2,Slow.constant_pos 3]
    unfold quietRate Flow.cap
    exact (mul_le_of_le_one_right (mul_nonneg (Slow.constant_pos _).le (by positivity)) h₁).trans
      (mul_le_mul hs (Real.rpow_le_rpow_of_exponent_le hp hδ) (by positivity)
        (zero_le_one.trans Flow.slowFactor_one))
  exact ⟨ha.pos,ha.mem,ha.deriv,ha.small,ha.second,
    ha.d2.trans (h 2 (.inl rfl) (by norm_num)),ha.third,ha.d3.trans (h 3 (.inr rfl) le_rfl),ha.eqn⟩

theorem Realization.quiet_compare (h : Realization hw) (reg : Shell.Regime ω 2 1 C r)
    {j K L : ℕ} {t S : ℝ} {f g : X} {ξ ζ : Seq}
    (hq : (blocks j).loud=false) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (htS : 3*t ≤ Shell.small 2 C r)
    (hK : K=⌊High.H (blocks j).P.curr⌋₊) (hKL : K ≤ L) (hL : (L:ℝ) ≤ High.M (blocks j).P.curr)
    (x : QuietLink ω t K L f ξ) (y : QuietLink ω t K L g ζ)
    (he : proj K f=proj K g) (hg : Flow.Guard (blocks j).P.curr (Flow.radius L))
    (hs : 1 ≤ S) (hAway : Flow.Away S (f-g))
    (hB : Flow.Budget (blocks j).P.curr (High.gamma (blocks j).P.curr t)
      (quietRate (blocks j).P.curr) (Flow.window quietMovement Flow.drive (blocks j).P.curr t)
      quietMovement Flow.drive)
    (hx : size (Flow.radius L) (Flow.edge ω ξ) ≤ quietEdgeCost*(blocks j).P.curr*High.gamma (blocks j).P.curr t)
    (hy : size (Flow.radius L) (Flow.edge ω ζ) ≤ quietEdgeCost*(blocks j).P.curr*High.gamma (blocks j).P.curr t) :
    let u := Relative.prefixLift ω f K
    let p := ((blocks j).P.curr:ℝ)
    (size (Flow.radius L) (Flow.edge ω ξ-Flow.edge ω ζ) ≤
      Flow.edgeCost quietMovement Flow.drive*p*Flow.unitStep S f g) ∧
    (size (Flow.radius L) (Flow.current ω u ξ-Flow.current ω u ζ) ≤
      (1+2*Flow.edgeCost quietMovement Flow.drive)*p*Flow.unitStep S f g) ∧
    (∀ z ∈ tube (Flow.radius L), ‖eval (Flow.source ω u ξ-Flow.source ω u ζ) z‖ ≤
      Flow.forcingCost quietMovement Flow.drive*Flow.unitStep S f g) := by
  let p := ((blocks j).P.curr:ℝ)
  let u := Relative.prefixLift ω f K
  let R := Flow.radius L
  let Γ := High.gamma p t
  let w := Flow.unitStep S f g
  let X := size R (ξ-ζ)
  let E := size R (Flow.edge ω ξ-Flow.edge ω ζ)
  let B := Flow.window quietMovement Flow.drive p t
  let M := quietRate p
  have hp := hB.hp
  have hw₀ := Flow.step_nn hs f g
  have hΓ := hB.hΓ
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hk : 0 < K := hK.symm ▸ (High.natural_split hp₁).1
  have hl := hk.trans_le hKL
  have hk₁ : (K:ℝ) ≤ High.H p := by rw [hK]; exact Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hHs : High.H p ≤ (K:ℝ)+1 := hK ▸ (Nat.lt_floor_add_one _).le
  have hfS : ‖f‖ ≤ Shell.small 2 C r := by linarith only [x.budget,ht,htS]
  have hgS : ‖g‖ ≤ Shell.small 2 C r := by linarith only [y.budget,ht,htS]
  have hfgS : ‖g‖+‖f-g‖ ≤ Shell.small 2 C r := by
    linarith only [norm_sub_le f g,x.budget,y.budget,htS]
  have hAnc := h.quiet_anchor_enlarge reg j hq hk hk₁ hfS (x.budget.trans ht₁)
  have hy' := y.same_slow he.symm
  have hr : 0 < R := Flow.radius_pos hl
  have hr₂ := Flow.radius_le hl
  have hDx := (x.good.mem.sub y.good.mem).1.restrict hr₂
  have hrp := h.axis_displacement reg j hl hL x.finite y.finite hfgS hs hAway
  have hLeak : R+Flow.radius K ≤ (1/32:ℝ)/K :=
    (add_le_add ((le_add_of_nonneg_right hr.le).trans hr₂)
      ((le_add_of_nonneg_right (Flow.radius_pos hk).le).trans (Flow.radius_le hk))).trans
        (Relative.width_spare hk hKL)
  have hSlow := Relative.prefix_solution reg hw hfS hk
  obtain ⟨hd,hd'⟩ := hSlow.deriv.restrict hLeak
  have hchart := x.path.chart.dist hy'.chart hr.le (hSlow.mem.restrict hLeak).1 hd
    (hd'.trans (hSlow.small.trans (by norm_num))) x.path.box.mem hy'.box.mem
    x.path.box.bound hy'.box.bound
  have hdm : Flow.movement ≤ quietMovement := le_add_of_nonneg_right quietEdgeCost_pos.le
  have hBig : 2*High.costD 0*p^2*w ≤ quietMovement*p^2*w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdm (sq_nonneg p)) hw₀
  have hX : X ≤ quietMovement*p^2*w :=
    hchart.trans ((mul_le_mul_of_nonneg_left (((hrp.1.restrict
      ((le_add_of_nonneg_right hr.le).trans hr₂)).2).trans hrp.2) (by norm_num)).trans
        ((le_of_eq (by ring)).trans hBig))
  have hX₂ : size (R+R) (ξ-ζ) ≤ quietMovement*p^2*w := by
    have ht := Relative.prefix_solution reg hw hfS hk
    have hK' : Slow.width L + Slow.width K ≤ (1/32:ℝ)/K := Relative.width_spare hk hKL
    obtain ⟨ha,ha'⟩ := ht.deriv.restrict hK'
    have hm := x.good.eqn
    have hn := y.good.eqn
    unfold Relative.prefixLift at hm hn
    rw [x.finite] at hm
    rw [y.finite,← he] at hn
    have hdist := hm.dist hn (Relative.width_pos hl).le (ht.mem.restrict hK').1 ha
      (ha'.trans (ht.small.trans (by norm_num))) x.good.mem y.good.mem x.good.bound y.good.bound
    exact (hDx.2.trans hdist).trans ((mul_le_mul_of_nonneg_left hrp.2 (by norm_num)).trans
      ((le_of_eq (by ring)).trans hBig))
  have hG (z : ℂ) (hz : z ∈ tube R) : ‖Flow.highEval ω K f z‖ ≤ Flow.drive*Γ :=
    (quiet_high_bound (hw:=hw) reg hk hKL hp₁ hHs hfS x.finite hz).trans
      (mul_le_mul Flow.force_le_drive
        (mul_le_mul_of_nonneg_right x.budget
          (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _))
        (Flow.gamma_nn hp ((norm_nonneg f).trans le_rfl)) Flow.drive_pos.le)
  have hJ := h.quiet_high_change reg j hK hKL hL x.finite y.finite x.budget y.budget ht ht₁ htS he hs hAway
  have hx' := hx.trans (quiet_window_ge p t hp.le hΓ)
  have hz' := hy.trans (quiet_window_ge p t hp.le hΓ)
  have hBill := h.edge_difference j hr hg x.path hy' hAnc hx' hz' hDx.1 hG hJ
  have hTail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX₂ (by norm_num : (0:ℝ)≤2))
    (inv_nonneg.mpr hp.le)
  obtain ⟨hE,hSource⟩ := hB.absorption hw₀ hX (size_nonneg ..) (size_nonneg ..)
    (hBill.trans (add_le_add_right hTail _))
  have hCur := hAnc.current_change x.path.box hy'.box hx'
  have hC₀ := (hAnc.current_mem x.path.box).sub (hAnc.current_mem hy'.box)
  have hC₁ := (Flow.edge_mem ω x.path.box.mem).1.sub (Flow.edge_mem ω hy'.box.mem).1
  have hCur' := ((hC₀.1.sub hC₁.1).1.add hC₁.1).2
  rw [sub_add_cancel] at hCur'
  have hDrift : 4*(M*X)*B ≤ p*w := by
    have ht := mul_le_of_le_one_left (mul_nonneg hp.le hw₀) hB.drift
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX hB.hM) (by norm_num : (0:ℝ)≤4)) hB.hB
    linarith only [hu,ht]
  have hE₁ := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤1/4)
  have hc : 0 ≤ Flow.edgeCost quietMovement Flow.drive*p*w := by
    have := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
    positivity
  refine ⟨hE,?_,fun z hz => (x.path.source_change hy' hAnc hx' hz' hz (hG z hz) (hJ z hz)).trans hSource⟩
  have hh := hCur'.trans (add_le_add hCur le_rfl)
  change size R (Flow.current ω u ξ-Flow.current ω u ζ) ≤ _ at hh
  change size R (Flow.current ω u ξ-Flow.current ω u ζ) ≤ _
  linarith only [hh,hDrift,hE₁,hE,hc]

end KAM.III.History
