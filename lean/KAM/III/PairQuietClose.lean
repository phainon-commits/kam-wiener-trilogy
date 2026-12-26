import KAM.III.PairQuietEdge

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Flow Filter Topology Set
open Wiener (X proj)

theorem quiet_high_bound {ω C p : ℝ} {hw : Irrational ω}
    (reg : Shell.Regime ω 2 1 C r) {K L : ℕ} {f : X}
    (hK : 0 < K) (hKL : K ≤ L) (hp : 1 ≤ p)
    (hHs : High.H p ≤ (K:ℝ)+1)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hg : proj L f=f) {z : ℂ} (hz : z ∈ tube (Flow.radius L)) :
    ‖Flow.highEval ω K f z‖ ≤ Flow.forceCost*High.gamma p ‖f‖ := by
  have hl := hK.trans_le hKL
  have hv := (finite_prefix reg hw le_rfl hl hf hg).1
  have hr := lt_of_le_of_lt hz (Flow.radius_gap hl)
  have hh : Newton.lift (axis ω r 0 f) z ∈ tube (2/(L:ℝ)) := by
    refine (Shell.real_height hv (Jet.unpack_real _ _).2 hr).trans ?_
    have he : (1/32:ℝ)/L=(1/32)*(1/(L:ℝ)) := by ring
    have he' : (2:ℝ)/L=2*(1/(L:ℝ)) := by ring
    linarith only [hr,he,he',show 0 < 1/(L:ℝ) by positivity]
  have ha := Flow.band_support hKL hg
  have hH : 1 ≤ High.H p := Real.one_le_rpow hp (by norm_num)
  have hAway : Away (High.H p) (f-proj K f) :=
    Flow.away_sub (Wiener.proj_idem _ _).symm hHs
  unfold Flow.highEval
  refine (((force_of_proj r ha).1 _).eval_bound hh).trans ?_
  refine (Flow.force_bound hl ha hH hAway).trans ?_
  exact (mul_le_mul_of_nonneg_left (Flow.high_norm K f)
    (mul_nonneg Flow.forceCost_pos.le (by positivity))).trans_eq (by unfold High.gamma; ring)

def quietEdgeCost := 16*(2*Flow.invCost*Flow.forceCost+4*High.costD 0+1)

theorem quietEdgeCost_pos : 0 < quietEdgeCost := by
  unfold quietEdgeCost
  have := Flow.invCost_pos
  have := Flow.forceCost_pos
  have := High.costD_pos 0
  positivity

theorem quiet_zero_chart {ω C : ℝ} {hw : Irrational ω} (reg : Shell.Regime ω 2 1 C r)
    {K L : ℕ} (hk : 0 < K) (hl : K ≤ L) {f : X}
    (hf : ‖proj K f‖ ≤ Shell.small 2 C r) :
    Relative.Good ω (proj K f) K L 0 ∧
    Flow.Path ω (Jet.unpack r (proj K (proj K f))) (Relative.prefixLift ω (proj K f) K) 0
      (axis ω r 0 (proj K f)) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K (proj K f)) := by
  have he : proj L (proj K f)=proj K f := proj_embed hl _
  have hh := Relative.prefix_solution reg hw hf hk
  have hchart : Relative.IsChart (Relative.prefixLift ω (proj K f) K)
      (Relative.prefixLift ω (proj K f) L) 0 := by
    unfold Relative.IsChart Relative.prefixLift
    rw [Wiener.proj_idem,he,zero_add]
    have hm := hh.mem
    unfold Relative.prefixLift at hm
    rw [Wiener.proj_idem] at hm
    exact compose_zero (by positivity : 0 ≤ (1/32:ℝ)/K) hm
  have hgood : Relative.Good ω (proj K f) K L 0 := ⟨mem_zero _,by rw [size_zero]; exact (Relative.width_pos hk).le,
    fun i => by simp,hchart⟩
  exact ⟨hgood,quiet_path (hw:=hw) reg hk hl hf he hgood
    (by rw [size_zero]; exact (Flow.radius_pos hk).le)⟩

set_option maxHeartbeats 500000 in
theorem Realization.quiet_analytic_edge {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r →
      ∃ ξ, Relative.Good ω f K L ξ ∧
        size (Slow.width L) ξ ≤ 2*High.costD 0*p^2*High.gamma p ‖f‖ ∧
        size (Flow.radius L) (Flow.edge ω ξ) ≤ quietEdgeCost*p*High.gamma p t ∧
        Flow.Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
          (axis ω r 0 f) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K f) := by
  let M := Slow.constant 2
  let B := quietEdgeCost
  have hM : 0 < M := Slow.constant_pos 2
  have hB : 0 < B := quietEdgeCost_pos
  have hD := High.costD_pos 0
  have hI := Flow.invCost_pos
  have hF := Flow.forceCost_pos
  have hsmall : ∀ᶠ j in atTop, 2*High.costD 0*(8*(blocks j).t) ≤ 1/512 ∧ (blocks j).t ≤ 1 := by
    have hh : 0 < min (1/(512*(16*High.costD 0))) (1:ℝ) := by positivity
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds hh)] with j hj
    have hhne : 0 < 512*(16*High.costD 0) := by positivity
    have hj' := (lt_div_iff₀ hhne).mp (hj.trans_le (min_le_left _ _))
    exact ⟨by linarith only [hj'],hj.le.trans (min_le_right _ _)⟩
  let E := (0.0484:ℝ)+2-0.49999*r
  have hE : E < 0 := by norm_num [E,r]
  have hFast : ∀ᶠ j in atTop, ((blocks j).P.curr:ℝ)^E ≤ 1/(64*Flow.invCost*M*B) := by
    exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hE)).comp blocks_P_tendsto |>.congr'
      (Filter.Eventually.of_forall fun _ => by simp [Function.comp_apply])).eventually_le_const (by positivity)
  have hTail := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (40960:ℝ))
  filter_upwards [hsmall,hFast,hTail] with j hSmall hDecay hTail
  intro hq
  dsimp only
  intro L hKL hL f hf ht hfS
  let p := ((blocks j).P.curr:ℝ)
  let t := (blocks j).t
  let K := ⌊High.H p⌋₊
  let Γ := High.gamma p t
  let R := Flow.radius L
  let b := B*p*Γ
  let d := 4*High.costD 0*p^2*Γ
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
  have hH' : 1 ≤ High.H p := Real.one_le_rpow hp (by norm_num)
  have hK : 0 < K := (High.natural_split hp).1
  have hL₀ := hK.trans_le hKL
  have hK₀ : (K:ℝ) ≤ High.H p := Nat.floor_le hH.le
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hp' _
  have hΓ : 0 < Γ := mul_pos ht₀ (Real.rpow_pos_of_pos hH _)
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hR : 0 < R := Flow.radius_pos hL₀
  have hR₂ := Flow.radius_le hL₀
  have hg := Flow.tail_guard hp hL₀ hL hTail
  let F := Flow.partialInput K f
  let W := fun (y a : ℝ) => ∃ ξ : Seq, Relative.Good ω (F y) K L ξ ∧
    size (Slow.width L) ξ ≤ 2*High.costD 0*p^2*High.gamma p ‖F y‖ ∧
    Flow.Path ω (Jet.unpack r (proj K (F y))) (Relative.prefixLift ω (F y) K) ξ
      (axis ω r 0 (F y)) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K (F y)) ∧
    size R (Flow.edge ω ξ)=a
  have hExistReal (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ∃ a, W y a := by
    have hyNorm := (Flow.part_norm K f hy).trans ht
    have hyS : ‖F y‖ ≤ Shell.small 2 C r := by linarith only [hyNorm,hfS,ht₀]
    have hyHigh := Flow.part_high hKL hf y
    have hySmall := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyNorm
      (by norm_num : 0 ≤ (8:ℝ))) (by positivity : 0 ≤ 2*High.costD 0)).trans hSmall.1
    obtain ⟨ξ,hξ,hξ',hPath⟩ := h.quiet_actual_paths reg (j:=j) (K:=K) rfl hKL hL hyS hyHigh hySmall
    exact ⟨_,ξ,hξ,hξ',hPath,rfl⟩
  have hrough (y z a c : ℝ) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
      (ha : W y a) (hc : W z c) : c ≤ d*(z-y)+a := by
    have hYn : ‖F y‖ ≤ t := (Flow.part_norm K f ⟨hy,hyz.trans hz⟩).trans ht
    have hZn : ‖F z‖ ≤ t := (Flow.part_norm K f ⟨hy.trans hyz,hz⟩).trans ht
    have hlo := show ‖F y‖+‖F z-F y‖ ≤ Shell.small 2 C r from
      (add_le_add hYn ((norm_sub_le _ _).trans (add_le_add hZn hYn))).trans
        ((by ring : t+(t+t)=3*t).le.trans hfS)
    have hs : High.H p ≤ (K:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have he : proj K (F z)=proj K (F y) := by unfold F; rw [Flow.part_low,Flow.part_low]
    obtain ⟨ξ,hξ,_,hxp,rfl⟩ := ha
    obtain ⟨ζ,hζ,_,hzp,rfl⟩ := hc
    have hsp := h.axis_displacement reg j hL₀ hL (Flow.part_high hKL hf z)
      (Flow.part_high hKL hf y) hlo hH' (Flow.away_sub he hs)
    have hu := Relative.prefix_solution reg hw (hlo.trans' (le_add_of_nonneg_right (norm_nonneg _))) hK
    have heq := hzp.chart
    unfold Relative.prefixLift at heq
    rw [he] at heq
    have hR' : R+Flow.radius K ≤ (1/32:ℝ)/K :=
      (add_le_add ((le_add_of_nonneg_right hR.le).trans hR₂)
        ((le_add_of_nonneg_right (Flow.radius_pos hK).le).trans (Flow.radius_le hK))).trans
        (Relative.width_spare hK hKL)
    obtain ⟨hD₁,hD₂⟩ := hu.deriv.restrict hR'
    have ha' := heq.dist hxp.chart hR.le (hu.mem.restrict hR').1 hD₁ (hD₂.trans (hu.small.trans (by norm_num)))
      hzp.box.mem hxp.box.mem hzp.box.bound hxp.box.bound
    have hζξ := ((hsp.1.restrict ((le_add_of_nonneg_right hR.le).trans hR₂)).2.trans hsp.2)
    have hs₀ := mul_le_mul_of_nonneg_left (Flow.part_step K hp' ht hyz)
      (mul_nonneg hD.le (sq_nonneg p))
    have hx := ha'.trans (mul_le_mul_of_nonneg_left (hζξ.trans hs₀) (by norm_num))
    have htri := ((((Flow.edge_mem ω hzp.box.mem).1.sub (Flow.edge_mem ω hxp.box.mem).1).1.add
      (Flow.edge_mem ω hxp.box.mem).1).2)
    rw [sub_add_cancel,Flow.edge_linear] at htri
    have hdiff : size R (Flow.edge ω (ζ-ξ)) ≤ d*(z-y) := by
      have he := (Flow.edge_mem ω (hzp.box.mem.sub hxp.box.mem).1).2
      refine he.trans ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans_eq ?_)
      change 2*(2*(High.costD 0*p^2*(High.gamma p t*(z-y))))=d*(z-y)
      unfold d Γ
      ring
    change size R (Flow.edge ω ζ) ≤ size R (Flow.edge ω (ζ-ξ)) + size R (Flow.edge ω ξ) at htri
    exact htri.trans (add_le_add hdiff le_rfl)
  have hzero : W 0 0 := by
    have hyNorm := (Wiener.proj_norm K f).trans ht
    have hyS : ‖proj K f‖ ≤ Shell.small 2 C r := by linarith only [hyNorm,hfS,ht₀]
    obtain ⟨hgood,hp₀⟩ := quiet_zero_chart (hw:=hw) reg hK hKL hyS
    have he' : Flow.edge ω (0:Seq)=0 := by funext i; simp [Flow.edge,translate]
    refine ⟨0,?_,?_,?_,?_⟩
    · rw [show F 0=proj K f from Flow.part_zero _ _]
      exact hgood
    · rw [size_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg p))
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hH.le _))
    · rw [show F 0=proj K f from Flow.part_zero _ _]
      exact hp₀
    · rw [he',size_zero]
  have hclose (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (a : ℝ) (ha : W y a) (haB : a ≤ b) :
      a ≤ b/2 := by
    have hYn := (Flow.part_norm K f hy).trans ht
    have hyS : ‖F y‖ ≤ Shell.small 2 C r := by linarith only [hYn,hfS,ht₀]
    have hG : High.gamma p ‖F y‖ ≤ Γ :=
      mul_le_mul_of_nonneg_right hYn (Real.rpow_nonneg hH.le _)
    obtain ⟨ξ,hξ,hξ',hPath,rfl⟩ := ha
    have anch := h.quiet_anchor reg j hq hK hK₀ hyS
    have hD' := ((hξ.mem.restrict hR₂).2.trans hξ').trans
      (mul_le_mul_of_nonneg_left hG (by positivity))
    have hForce (z : ℂ) (hz : z ∈ tube R) : ‖Flow.highEval ω K (F y) z‖ ≤ Flow.forceCost*Γ :=
      (quiet_high_bound (hw:=hw) reg hK hKL hp (Nat.lt_floor_add_one _).le hyS
        (Flow.part_high hKL hf y) hz).trans (mul_le_mul_of_nonneg_left hG hF.le)
    have hAp := h.edge_apriori j hR hg hPath anch (hξ.mem.restrict hR₂).1
      hD' hForce
    let e := size R (Flow.edge ω ξ)
    have he : 0 ≤ e := size_nonneg ..
    change e ≤ b at haB
    let m := M*p^(0.0484:ℝ)*‖F y‖
    change e ≤ Flow.invCost*p*(2*(Flow.forceCost*Γ)+4*m*e^2) + e/4 + p⁻¹*(2*(2*High.costD 0*p^2*Γ)) at hAp
    have hm : 0 ≤ m := by unfold m; positivity
    have hPow : p^(0.0484:ℝ)*p^2*Γ ≤ p^E := by
      have ht₁ : t ≤ 1 := hSmall.2
      unfold Γ High.gamma
      have h' : p^(0.0484:ℝ)*p^2*(t*(High.H p)^(-r)) =
          t*(p^(0.0484:ℝ)*p^2*(High.H p)^(-r)) := by ring
      rw [h']
      refine (mul_le_of_le_one_left (by positivity) ht₁).trans_eq ?_
      unfold E High.H
      rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp',← Real.rpow_add hp']
      congr 1
      ring
    have hcoef : 4*Flow.invCost*p*m*b ≤ 1/16 := by
      have hYn' : ‖F y‖ ≤ 1 := hYn.trans hSmall.2
      have h' : 4*Flow.invCost*p*m*b = 4*Flow.invCost*M*B*(p^(0.0484:ℝ)*p^2*Γ)*‖F y‖ := by
        unfold m b; ring
      rw [h']
      refine (mul_le_of_le_one_right (by positivity) hYn').trans ?_
      refine (mul_le_mul_of_nonneg_left (hPow.trans hDecay) (by positivity)).trans_eq ?_
      field_simp [hI.ne',hM.ne',hB.ne']
      norm_num
    have hquad : Flow.invCost*p*(4*m*e^2) ≤ e/16 := by
      have h₀ := mul_le_mul_of_nonneg_right haB he
      have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 4*Flow.invCost*p*m by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hcoef he
      nlinarith only [h₁,h₂]
    have hlinear : Flow.invCost*p*(2*(Flow.forceCost*Γ)) + p⁻¹*(2*(2*High.costD 0*p^2*Γ)) ≤ b/16 := by
      have hπ : p⁻¹*p=1 := inv_mul_cancel₀ hp'.ne'
      unfold b B quietEdgeCost
      nlinarith only [mul_nonneg hp'.le hΓ.le,congrArg (fun x : ℝ => x*(4*High.costD 0*p*Γ)) hπ]
    change e ≤ b/2
    linarith only [hquad,hlinear,hAp,hb]
  obtain ⟨a,ha⟩ := hExistReal 1 ⟨zero_le_one,le_rfl⟩
  have hab := stay_below hb hd hzero hExistReal hrough hclose ha
  obtain ⟨ξ,hξ,hξ',hp₀,rfl⟩ := ha
  rw [show F 1=f from Flow.part_one _ _] at hξ hξ' hp₀
  exact ⟨ξ,hξ,hξ',hab.trans (by linarith only [hb]),hp₀⟩

end KAM.III.History
