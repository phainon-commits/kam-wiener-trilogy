import KAM.III.PairQuietClose

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux KAM.II KAM.III.Flow Filter
open Wiener (X proj)

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Seq} {hw : Irrational ω}

theorem Realization.edge_difference {H J : ℂ → ℂ} {G W : ℝ}
    (h : Realization hw) (j : ℕ) (hp : 0 < ρ) (hg : Guard ((blocks j).P.curr) ρ)
    (p : Path ω F u ξ v ρ R H) (q : Path ω F u ζ w ρ R J) (a : Anchor ω F u R M N)
    (hx : size ρ (edge ω ξ) ≤ B) (hy : size ρ (edge ω ζ) ≤ B)
    (hm : Mem (ρ+ρ) (ξ-ζ)) (hH : ∀ z ∈ tube ρ, ‖H z‖ ≤ G)
    (hJ : ∀ z ∈ tube ρ, ‖H z-J z‖ ≤ W) :
    let E := size ρ (edge ω ξ-edge ω ζ)
    let X := size ρ (ξ-ζ)
    let p' := ((blocks j).P.curr:ℝ)
    E ≤ invCost*p' * sourceBill M N B G W X E +
      (4*(M*X)*B+1/4*E) + p'⁻¹ * (2 * size (ρ+ρ) (ξ-ζ)) := by
  have x := p.box
  have y := q.box
  have hc := source_sub ω u ξ ζ
  have hz : (edge ω ξ-edge ω ζ) 0 = 0 := by simp [edge_mean]
  have ht := edge_mem ω hm
  rw [← edge_linear] at ht
  have hu := ((a.current_mem x).sub (a.current_mem y)).1
  have hv := ((a.source_mem x).sub (a.source_mem y)).1
  have hP : 0 < ((blocks j).P.curr:ℝ) := Nat.cast_pos.mpr
    ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have ht' := restrict_tail ht.1 hP hg
  have hm' := (ht.1.restrict (show ρ ≤ ρ+ρ by linarith)).1
  have hj := join_bound hz hu (hm'.sub hu).1 ht'.1
  rw [size_rev ρ (edge ω ξ-edge ω ζ)] at hj
  have hd := hj.trans (add_le_add (add_le_add_left
    (h.prefix_inverse j hp hc hv (fun z hz => p.source_change q a hx hy hz (hH z hz) (hJ z hz))) _) ht'.2)
  exact hd.trans (add_le_add (add_le_add_right (a.current_change x y hx) _)
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)))

def quietMovement := Flow.movement+quietEdgeCost

theorem quietMovement_pos : 0 < quietMovement := add_pos Flow.movement_pos quietEdgeCost_pos

theorem quiet_window_ge (p t : ℝ) (hp : 0 ≤ p) (hΓ : 0 ≤ High.gamma p t) :
    quietEdgeCost*p*High.gamma p t ≤ Flow.window quietMovement Flow.drive p t := by
  unfold Flow.window
  apply mul_le_mul_of_nonneg_right _ hΓ
  apply mul_le_mul_of_nonneg_right _ hp
  unfold Flow.edgeCost quietMovement
  have hi := Flow.invCost_pos
  have hd := Flow.drive_pos
  linarith only [quietEdgeCost_pos,Flow.movement_pos,
    mul_nonneg hi.le (show 0 ≤ 2+4*Flow.drive by positivity)]

theorem Realization.quiet_high_change {C S t : ℝ} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {K L : ℕ} {f g : X}
    (hK : K=⌊High.H (blocks j).P.curr⌋₊) (hKL : K ≤ L) (hL : (L:ℝ) ≤ High.M (blocks j).P.curr)
    (hf : proj L f=f) (hg : proj L g=g) (hf' : ‖f‖ ≤ t) (hg' : ‖g‖ ≤ t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htS : 3*t ≤ Shell.small 2 C r)
    (hEq : proj K f=proj K g) (hs : 1 ≤ S) (hAway : Flow.Away S (f-g))
    (z : ℂ) (hz : z ∈ tube (Flow.radius L)) :
    ‖Flow.highEval ω K f z-Flow.highEval ω K g z‖ ≤ 2*Flow.drive*Flow.unitStep S f g := by
  let p := ((blocks j).P.curr:ℝ)
  let v := Newton.lift (axis ω r 0 f) z
  let v' := Newton.lift (axis ω r 0 g) z
  let w := Flow.unitStep S f g
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hp₁
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp _
  have hH' : 1 ≤ High.H p := Real.one_le_rpow hp₁ (by norm_num)
  have hk : 0 < K := hK.symm ▸ (High.natural_split hp₁).1
  have hl := hk.trans_le hKL
  have hsmall : ‖g‖+‖f-g‖ ≤ Shell.small 2 C r := by linarith only [norm_sub_le f g,hf',hg',htS]
  have hfS : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hf',ht,htS]
  have hgS : ‖g‖ ≤ Shell.small 2 C r := by linarith only [hg',ht,htS]
  have hw₀ := Flow.step_nn hs f g
  have hv := (finite_prefix reg hw le_rfl hl hfS hf).1
  have hv' := (finite_prefix reg hw le_rfl hl hgS hg).1
  have hr := lt_of_le_of_lt hz (Flow.radius_gap hl)
  have hHeight {a : X} (hs : Solution ω ((1/32:ℝ)/L) (Jet.unpack r a) (axis ω r 0 a)) :
      Newton.lift (axis ω r 0 a) z ∈ tube (1/(L:ℝ)) := by
    refine (Shell.real_height hs (Jet.unpack_real _ _).2 hr).trans ?_
    have he : (1/32:ℝ)/L=(1/32)*(1/(L:ℝ)) := by ring
    linarith only [hr,he,show 0 < 1/(L:ℝ) by positivity]
  have h₁ : v ∈ tube (1/(L:ℝ)) := hHeight hv
  have h₁' : v' ∈ tube (1/(L:ℝ)) := hHeight hv'
  have h₀ : (1:ℝ)/L < 2/L := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hh : v ∈ tube (2/L) := h₁.trans h₀.le
  have hfg : proj L (f-g)=f-g := by rw [map_sub,hf,hg]
  have hcost : ‖eval (Jet.unpack r (f-g)) v‖ ≤ Flow.drive*w :=
    (((force_of_proj r hfg).1 _).eval_bound hh).trans
      ((Flow.force_bound hl hfg hs hAway).trans (by
        change Flow.forceCost*S^(-r)*‖f-g‖ ≤ _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right Flow.force_le_drive hw₀))
  have hmov := Flow.movement_pos
  have hD := High.costD_pos 0
  have hb : ‖v-v'‖ ≤ Flow.movement*p^2*w := by
    unfold v v' Newton.lift
    rw [add_sub_add_left_eq_sub,← hv.mem.eval_sub hv'.mem hr.le]
    obtain ⟨hm,hcost'⟩ := h.axis_displacement reg j hl hL hf hg hsmall hs hAway
    have hρ : Flow.radius L ≤ Slow.width L :=
      (le_add_of_nonneg_right (Flow.radius_pos hl).le).trans (Flow.radius_le hl)
    exact (hm.eval_bound (hz.trans hρ)).trans (hcost'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold Flow.movement; linarith only [hD]) (sq_nonneg p)) hw₀))
  have hΓ : High.H p*High.gamma p t*p^2 ≤ 1 := by
    unfold High.gamma
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
       (mul_le_of_le_one_left (Real.rpow_nonneg hH.le _) ht') hH.le) (sq_nonneg p)).trans ?_
    change p^(0.49999:ℝ)*(p^(0.49999:ℝ))^(-r)*p^2 ≤ 1
    rw [← Real.rpow_mul hp.le,← Real.rpow_two,← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp₁ (by norm_num [r])
  have hgs := Flow.band_support hKL hg
  have hga : Flow.Away (High.H p) (g-proj K g) :=
    Flow.away_sub (Wiener.proj_idem _ _).symm (hK ▸ (Nat.lt_floor_add_one _).le)
  have hv'': ‖eval (Jet.unpack r (g-proj K g)) v-eval (Jet.unpack r (g-proj K g)) v'‖ ≤ Flow.drive*w := by
    obtain ⟨hm,hm'⟩ := Flow.slope_bound hl hgs hH' hga
    have hHΓ : 0 ≤ High.H p * High.gamma p t :=
      mul_nonneg hH.le (Flow.gamma_nn hp ht)
    have hc := Flow.slopeCost_pos
    have hbase (u : ℂ) (hu : u ∈ tube (1/(L:ℝ))) : ‖eval (D (Jet.unpack r (g-proj K g))) u‖ ≤
        Flow.slopeCost * (High.H p * High.gamma p t) := by
      refine (hm.eval_bound (hu.trans h₀.le)).trans (hm'.trans ?_)
      refine (mul_le_mul_of_nonneg_left ((Flow.high_norm K g).trans hg') (by positivity)).trans_eq ?_
      rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_one, High.gamma]
      ring
    have hh' := increment (tube_convex _) (fun u hu => ((force_of_proj r hgs).1 _).hasDeriv
      (lt_of_le_of_lt hu h₀)) hbase h₁' h₁
    refine hh'.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
    have hq := mul_le_of_le_one_right (show 0 ≤ Flow.slopeCost*Flow.movement*w by positivity) hΓ
    unfold Flow.drive
    nlinarith only [hq,mul_nonneg Flow.forceCost_pos.le hw₀]
  have he' : Flow.highEval ω K f z =
      eval (Jet.unpack r (f-g)) v + eval (Jet.unpack r (g-proj K g)) v := by
    have ha' := (force_of_proj r hfg).1 (2/L)
    have hb' := (force_of_proj r hgs).1 (2/L)
    rw [← ha'.eval_add hb' hh,← map_add,show f-g+(g-proj K g)=f-proj K f by rw [hEq]; abel]
    rfl
  rw [he',add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add hcost hv'').trans_eq (by unfold w; ring))

end KAM.III.History
