import KAM.III.PairQuietCauchy

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Flow KAM.III.Slow Filter
open Wiener (X proj)

theorem QuietLink.up {ω t : ℝ} {K L N : ℕ} {f : X} {ξ : Seq}
    (x : QuietLink ω t K N f ξ) (hn : 0 < N) (h : N ≤ L) : QuietLink ω t K L f ξ := by
  have hf : proj L f=f := (congrArg (proj L) x.finite.symm).trans
    ((proj_embed h f).trans x.finite)
  have h₁ := x.good.mem.restrict (Relative.width_anti hn h)
  have h₂ := x.path.box.mem.restrict (Flow.radius_anti hn h)
  have hChart := x.good.eqn
  unfold Relative.prefixLift at hChart
  rw [x.finite] at hChart
  have hChart' : Relative.IsChart (Relative.prefixLift ω f K) (Relative.prefixLift ω f L) ξ := by
    unfold Relative.prefixLift
    rw [hf]
    exact hChart
  refine ⟨hf,x.budget,⟨h₁.1,h₁.2.trans x.good.bound,x.good.real,hChart'⟩,?_⟩
  refine ⟨⟨(Flow.radius_pos (hn.trans_le h)).le,
    (Flow.radius_anti hn h).trans x.path.box.le,h₂.1,h₂.2.trans x.path.box.bound⟩,x.path.chart,?_⟩
  exact fun z hz => x.path.eqn z (hz.trans (Flow.radius_anti hn h))

theorem unit_prefix_difference {n : ℕ} (f : X) :
    Flow.Away ((n+1:ℕ):ℝ) (proj (n+1) f-proj n f) ∧
      ‖proj (n+1) f-proj n f‖ = ‖proj (n+1) f‖-‖proj n f‖ := by
  have he := Flow.proj_nested (Nat.le_succ n) f
  refine ⟨Flow.away_sub (he.trans (Wiener.proj_idem _ _).symm) (by rw [Nat.cast_succ]),?_⟩
  have hsum := Wiener.proj_sum n (proj (n+1) f)
  rw [he] at hsum
  linarith only [hsum]

theorem jet_of_one_increment {n L d : ℕ} {u : Seq} {C p m : ℝ}
    (hn : n+1 ≤ L) (hd : d ≤ 5) (hC : 0 ≤ C) (hp : 0 < p) (hm : 0 ≤ m)
    (hH : High.H p ≤ ((n+1:ℕ):ℝ)) (hu : Mem (Flow.radius (n+1)) u)
    (hu' : size (Flow.radius (n+1)) u ≤ C*p*((n+1:ℕ):ℝ)^(-r)*m) :
    Mem (flowWidth L) (jet d u) ∧
      size (flowWidth L) (jet d u) ≤ 32768^d*C*p*(High.H p)^((d:ℝ)-r)*m := by
  have hL := Nat.succ_pos n
  obtain ⟨hx,hx'⟩ := jet_on_flow_radius hL hu (show d ≤ 7 by omega)
  obtain ⟨hy,hy'⟩ := hx.restrict (flowWidth_anti hL hn)
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have he := Real.rpow_le_rpow_of_nonpos (show 0 < High.H p from Real.rpow_pos_of_pos hp _)
    hH (show (d:ℝ)-r ≤ 0 by unfold r; linarith)
  refine ⟨hy,(hy'.trans (hx'.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))).trans ?_⟩
  rw [sub_eq_add_neg (d:ℝ) r,Real.rpow_add (Nat.cast_pos.mpr hL),Real.rpow_natCast] at he
  rw [mul_pow,sub_eq_add_neg (d:ℝ) r]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 32768^d*C*p))
    hm using 1
  all_goals ring

theorem Realization.quiet_field_jets {ω C : ℝ} {hw : Irrational ω}
    (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ,
        QuietLink ω t K L f ξ ∧
        (∀ d ≤ 5, let a := Flow.edge ω ξ
          Mem (flowWidth L) (jet d a) ∧ size (flowWidth L) (jet d a) ≤
            32768^d*Flow.edgeCost quietMovement Flow.drive*p*(High.H p)^d*High.gamma p ‖f‖) ∧
        (∀ d ≤ 5, let a := Flow.current ω (Relative.prefixLift ω f K) ξ
          Mem (flowWidth L) (jet d a) ∧ size (flowWidth L) (jet d a) ≤
            32768^d*(1+2*Flow.edgeCost quietMovement Flow.drive)*p*(High.H p)^d*High.gamma p ‖f‖) ∧
        (∀ d ≤ 5, let a := Flow.source ω (Relative.prefixLift ω f K) ξ
          Mem (flowWidth L) (jet d a) ∧
          ∀ z ∈ tube (flowWidth L), ‖eval (jet d a) z‖ ≤
            65536^d*Flow.forcingCost quietMovement Flow.drive*(High.H p)^d*High.gamma p ‖f‖) := by
  have hB := blocks_P_tendsto.eventually (Flow.budget_late quietMovement_pos.le Flow.drive_pos.le Flow.slowFactor_one)
  have hTail := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (40960:ℝ))
  have ht := blocks_t_zero.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [h.quiet_analytic_edge reg,hB,hTail,ht] with j hA hB hT ht
  intro hq
  dsimp only
  intro L hKL hL f hf hft htS
  let p := ((blocks j).P.curr:ℝ)
  let t := (blocks j).t
  let K := ⌊High.H p⌋₊
  let u := Relative.prefixLift ω f K
  let E := Flow.edgeCost quietMovement Flow.drive
  let Z := 1+2*E
  let V := Flow.forcingCost quietMovement Flow.drive
  have hE : 0 < E := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
  have hZ : 0 < Z := by unfold Z; positivity
  have hV : 0 < V := by unfold V Flow.forcingCost; have := Flow.drive_pos; positivity
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hK : 0 < K := (High.natural_split hp).1
  have hL₀ := hK.trans_le hKL
  have t₀ : 0 < t := Real.rpow_pos_of_pos hp' _
  have ht₁ : t ≤ 1 := ht.le
  have hs : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hft,t₀,htS]
  have hB' := hB t t₀.le ht₁
  let which := fun (i : Bool) (ξ : Seq) => if i then Flow.edge ω ξ else Flow.current ω u ξ
  let cost := fun (i : Bool) => if i then E else Z
  have hcost (i : Bool) : 0 ≤ cost i := by cases i <;> simp [cost,hE.le,hZ.le]
  let P := fun (n : ℕ) (ξ : Seq) => QuietLink ω t K n (proj n f) ξ ∧
    size (Flow.radius n) (Flow.edge ω ξ) ≤ quietEdgeCost*p*High.gamma p t
  have he (n : ℕ) (h₁ : K ≤ n) (h₂ : n ≤ L) : ∃ ξ, P n ξ := by
    have hM := (Nat.cast_le.mpr h₂).trans hL
    obtain ⟨ξ,hξ,_,hEdge,hPath⟩ := hA hq h₁ hM (Wiener.proj_idem n f)
      ((Wiener.proj_norm n f).trans hft) htS
    exact ⟨ξ,⟨Wiener.proj_idem n f,(Wiener.proj_norm n f).trans hft,hξ,hPath⟩,hEdge⟩
  have hall (n : ℕ) (h₁ : K ≤ n) (h₂ : n ≤ L) (ξ : Seq) (hξ : P n ξ) :
      ∀ (i : Bool) (d : ℕ), d ≤ 5 →
      (Mem (flowWidth L) (jet d (which i ξ)) ∧ size (flowWidth L) (jet d (which i ξ)) ≤
        32768^d*cost i*p*(High.H p)^((d:ℝ)-r)*(‖proj n f‖-‖proj K f‖)) ∧
      Mem (flowWidth L) (jet d (Flow.source ω u ξ)) ∧
      (∀ z ∈ tube (flowWidth L), ‖eval (jet d (Flow.source ω u ξ)) z‖ ≤
        65536^d*V*(High.H p)^((d:ℝ)-r)*(‖proj n f‖-‖proj K f‖)) := by
    induction n, h₁ using Nat.le_induction generalizing ξ with
    | base =>
      have hξ' : Relative.Good ω (proj K f) K K ξ := hξ.1.good
      have e0 := hξ'.base_eq reg hw ((Wiener.proj_norm K f).trans hs) hK
      have hE0 : Flow.edge ω (0:Seq)=0 := by funext j; simp [Flow.edge,translate]
      have hZ0 : Flow.current ω u (0:Seq)=0 := by
        rw [Flow.current,hE0]; funext j; simp [conv]
      intro i d hd
      have hS0 : Flow.source ω u (0:Seq)=0 := by
        unfold Flow.source
        rw [hZ0]
        funext j
        simp [translate]
      rw [e0,show which i 0=0 by cases i <;> simp [which,hE0,hZ0],hS0,map_zero,size_zero,sub_self,mul_zero,mul_zero]
      exact ⟨⟨mem_zero _,le_rfl⟩,mem_zero _,fun _ _ => by simp [eval]⟩
    | succ n h₁ ih =>
      intro i d hd
      have hn := hK.trans_le h₁
      obtain ⟨ζ,hζ⟩ := he n h₁ (Nat.le_of_succ_le h₂)
      obtain ⟨⟨hl,hl'⟩,hSrc,hSrc'⟩ := ih (Nat.le_of_succ_le h₂) ζ hζ i d hd
      have hL' := (Nat.cast_le.mpr h₂).trans hL
      have hg := Flow.tail_guard hp (Nat.succ_pos n) hL' hT
      have hNs : High.H p ≤ ((n+1:ℕ):ℝ) := (Nat.lt_floor_add_one _).le.trans (by
        push_cast
        exact add_le_add (Nat.cast_le.mpr h₁) le_rfl)
      have hs' : (1:ℝ) ≤ (n+1:ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      have hEq : proj K (proj (n+1) f)=proj K (proj n f) := by rw [Flow.proj_nested (by omega),Flow.proj_nested h₁]
      have hMass := unit_prefix_difference f (n:=n)
      have hEdge := (Flow.edge_mem ω hζ.1.path.box.mem).1.restrict (Flow.radius_anti hn (Nat.le_succ _))
      have hcmp := h.quiet_compare reg hq t₀.le ht₁ htS (K:=K) rfl (by omega) hL'
        hξ.1 (hζ.1.up hn (Nat.le_succ _)) hEq hg hs' hMass.1 hB' hξ.2 (hEdge.2.trans hζ.2)
      have hU : Relative.prefixLift ω (proj (n+1) f) K=u := by
        change axis ω r 0 (proj K (proj (n+1) f))=axis ω r 0 (proj K f)
        rw [Flow.proj_nested (by omega)]
      rw [hU] at hcmp
      let x := hξ.1
      let y := hζ.1.up hn (Nat.le_succ n)
      have hx := x.path
      have hy := y.same_slow hEq.symm
      have h₀ : (K:ℝ) ≤ High.H p := Nat.floor_le (Real.rpow_nonneg hp'.le _)
      have hA := h.quiet_anchor reg j hq (f := proj (n+1) f) hK h₀ ((Wiener.proj_norm (n+1) f).trans hs)
      rw [hU] at hx hy hA
      have hMem : Mem (Flow.radius (n+1)) (which i ξ-which i ζ) := by
        cases i
        · exact ((hA.current_mem hx.box).sub (hA.current_mem hy.box)).1
        · exact ((Flow.edge_mem ω hξ.1.path.box.mem).1.sub hEdge.1).1
      have hbill : size (Flow.radius (n+1)) (which i ξ-which i ζ) ≤
          cost i*p*((n+1:ℕ):ℝ)^(-r)*(‖proj (n+1) f‖-‖proj n f‖) := by
        have hce (X : ℝ) : X*p*Flow.unitStep ((n+1:ℕ):ℝ) (proj (n+1) f) (proj n f) =
            X*p*((n+1:ℕ):ℝ)^(-r)*(‖proj (n+1) f‖-‖proj n f‖) := by rw [Flow.unitStep,hMass.2]; ring
        cases i
        · exact hcmp.2.1.trans_eq (hce Z)
        · exact hcmp.1.trans_eq (hce E)
      obtain ⟨ha,ha'⟩ := jet_of_one_increment h₂ hd (hcost i) hp'
        (hMass.2 ▸ norm_nonneg _) hNs hMem hbill
      have hsum := ha.add hl
      rw [← map_add,sub_add_cancel] at hsum
      refine ⟨⟨hsum.1,(hsum.2.trans (add_le_add ha' hl')).trans_eq (by ring)⟩,?_⟩
      have hMb := ((hA.source_mem hx.box).sub (hA.source_mem hy.box)).1
      have hCauchy := eval_jet_strip_bound (Nat.succ_pos n) hMb hcmp.2.2 (show d ≤ 7 by omega)
      have hN := flowWidth_anti (Nat.succ_pos n) h₂
      have hCauchyMem := (hCauchy.1.restrict hN).1
      have he : jet d (Flow.source ω u ξ) =
          jet d (Flow.source ω u ξ-Flow.source ω u ζ)+jet d (Flow.source ω u ζ) := by
        rw [← map_add,sub_add_cancel]
      rw [he]
      refine ⟨(hCauchyMem.add hSrc).1,fun z hz => ?_⟩
      have hB := hCauchy.2 z (hz.trans hN)
      rw [Flow.unitStep,hMass.2] at hB
      have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
      have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
      have hB' : ‖eval (jet d (Flow.source ω u ξ-Flow.source ω u ζ)) z‖ ≤
          65536^d*V*(High.H p)^((d:ℝ)-r)*(‖proj (n+1) f‖-‖proj n f‖) := by
        have hpow := Real.rpow_le_rpow_of_nonpos hH hNs (show (d:ℝ)-r ≤ 0 by unfold r; linarith)
        have hm : 0 ≤ ‖proj (n+1) f‖-‖proj n f‖ := hMass.2 ▸ norm_nonneg _
        refine hB.trans ?_
        rw [mul_pow]
        have hh : ((n+1:ℕ):ℝ)^d*((n+1:ℕ):ℝ)^(-r) = ((n+1:ℕ):ℝ)^((d:ℝ)-r) := by
          rw [sub_eq_add_neg,Real.rpow_add (Nat.cast_pos.mpr (Nat.succ_pos n)),Real.rpow_natCast]
        calc
          _ = 65536^d*V*(((n+1:ℕ):ℝ)^d*((n+1:ℕ):ℝ)^(-r))*
              (‖proj (n+1) f‖-‖proj n f‖) := by ring
          _ ≤ _ := by
            rw [hh]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hm
      rw [hCauchyMem.eval_add hSrc hz]
      exact (norm_add_le ..).trans ((add_le_add hB' (hSrc' z hz)).trans_eq (by ring))
  obtain ⟨ξ,hξ⟩ := he L hKL le_rfl
  have hMem (i : Bool) (d : ℕ) (hd : d ≤ 5) :=
    hall L hKL le_rfl ξ hξ i d hd
  rw [hf] at hMem
  have hout := hξ.1
  rw [hf] at hout
  refine ⟨ξ,hout,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hM,hM'⟩ := (hMem true d hd).1
    have hs' : ‖f‖-‖proj K f‖ ≤ ‖f‖ := sub_le_self _ (norm_nonneg _)
    have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
    refine ⟨hM,(hM'.trans (mul_le_mul_of_nonneg_left hs' (by
      change 0 ≤ 32768^d*E*p*(High.H p)^((d:ℝ)-r); positivity))).trans_eq ?_⟩
    simp only [cost,if_true]
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast,High.gamma]
    ring
  · intro d hd
    obtain ⟨hM,hM'⟩ := (hMem false d hd).1
    have hs' : ‖f‖-‖proj K f‖ ≤ ‖f‖ := sub_le_self _ (norm_nonneg _)
    have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
    refine ⟨hM,(hM'.trans (mul_le_mul_of_nonneg_left hs' (by
      change 0 ≤ 32768^d*Z*p*(High.H p)^((d:ℝ)-r); positivity))).trans_eq ?_⟩
    simp [cost,Z]
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast,High.gamma]
    ring
  · intro d hd
    obtain ⟨hM,hM'⟩ := (hMem false d hd).2
    have hs' : ‖f‖-‖proj K f‖ ≤ ‖f‖ := sub_le_self _ (norm_nonneg _)
    have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
    refine ⟨hM,fun z hz => ((hM' z hz).trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans_eq ?_⟩
    rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast,High.gamma]
    ring

end KAM.III.History
