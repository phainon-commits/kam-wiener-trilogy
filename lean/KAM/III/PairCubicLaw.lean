import KAM.III.PairCubicGeometry

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II Filter
open Wiener (X proj)

def Block.cutoff (b : Block) : ℕ := b.k-1

theorem Block.cutoff_succ (b : Block) : b.cutoff+1=b.k := by
  have hp : 0 < (b.P.curr:ℝ) := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hk := (show 0 < kStar b.P.curr/2 from div_pos (kStar_pos hp) (by norm_num)).trans_le b.k_bounds.1
  have hh : 0 < b.k := Nat.cast_pos.mp hk
  unfold Block.cutoff
  omega

theorem radius_tail_scales {ω : ℝ} (hw : Irrational ω)
    (hstart : CF.den hw 1=1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let p := (b.P.curr:ℝ)
      let z := b.t*rho ω r b.cutoff
      A*p^(-(5.1812:ℝ)) ≤ z ∧ z ≤ B*p^(-(5.1812:ℝ)) ∧
        A*p^(-(36300657/7010000):ℝ) ≤ z*p^delta ∧ z*p^delta ≤ B*p^(-(36300657/7010000):ℝ) := by
  let A := (2:ℝ)^(2-r)/(2*Real.pi)^2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,rhoUpper,hA,rhoUpper_pos,?_⟩
  filter_upwards [cubic_bracket_eventually] with j hj
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let z := b.t*rho ω r b.cutoff
  have hp : 0 < p := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hQ : b.cutoff+1 ≤ b.Q.curr := by
    rw [b.cutoff_succ]
    have hh : 8*b.k < b.Q.curr := hj.2
    omega
  obtain ⟨h₁,h₂⟩ := history_rho hw hstart hR hB j b.cutoff b.cutoff_succ hQ
  let V := p^((1.72:ℝ)*(2-r))
  have hV : 0 < V := Real.rpow_pos_of_pos hp _
  have hz₁ : A ≤ rho ω r b.cutoff/V := by
    have hh : A*V ≤ rho ω r b.cutoff := by
      unfold A
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact h₁.trans_eq (mul_comm _ _)
    exact (le_div_iff₀ hV).2 hh
  have hz₂ : rho ω r b.cutoff/V ≤ rhoUpper := (div_le_iff₀ hV).2 h₂
  obtain ⟨hp₁,hp₂⟩ := raw_error_powers hp (ρ := rho ω r b.cutoff)
  rw [quietPower_exact] at hp₁
  change z = (rho ω r b.cutoff/V)*p^(-(5.1812:ℝ)) at hp₁
  change z*p^delta = (rho ω r b.cutoff/V)*p^(-(36300657/7010000):ℝ) at hp₂
  change A*p^(-(5.1812:ℝ)) ≤ z ∧ z ≤ rhoUpper*p^(-(5.1812:ℝ)) ∧
    A*p^(-(36300657/7010000):ℝ) ≤ z*p^delta ∧ z*p^delta ≤ rhoUpper*p^(-(36300657/7010000):ℝ)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hp₁]; exact mul_le_mul_of_nonneg_right hz₁ (by positivity)
  · rw [hp₁]; exact mul_le_mul_of_nonneg_right hz₂ (by positivity)
  · rw [hp₂]; exact mul_le_mul_of_nonneg_right hz₁ (by positivity)
  · rw [hp₂]; exact mul_le_mul_of_nonneg_right hz₂ (by positivity)

def QuietCertificate {ω : ℝ} (hw : Irrational ω) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, (blocks j).loud = false →
    let b := blocks j
    let w := window hw b.cutoff
    w.projection r 0 (fun _ => True) b.t ≤ M*rho ω r b.cutoff

def LoudCertificate {ω : ℝ} (hw : Irrational ω) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, (blocks j).loud = true →
    let b := blocks j
    let w := window hw b.cutoff
    ∃ (f : X) (L : ℕ), proj b.cutoff f=f ∧ ‖f‖ ≤ b.t/2 ∧
      b.cutoff < L ∧ L ≤ w.Q ∧ (L:ℝ) ≤ 3*b.k ∧
      m*(b.P.curr:ℝ)^delta ≤ projectedMass w.P L (Strip.carrier (L:ℤ) (axis ω r 0 f))

theorem two_histories_of_certificates {ω : ℝ} (hw : Irrational ω)
    (hstart : CF.den hw 1=1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (hquiet : QuietCertificate hw) (hloud : LoudCertificate hw) :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k
      z ≤ A*actualJ ω r 0 k (Sparse 1) b.t ∧
        actualJ ω r 0 k (Sparse 1) b.t ≤ actualB ω r 0 k (Sparse 1) b.t ∧
        actualB ω r 0 k (Sparse 1) b.t ≤ B*z) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k*(if b.loud then (b.P.curr:ℝ)^delta else 1)
      z ≤ A*actualJ ω r 0 k (fun _ => True) b.t ∧
        actualJ ω r 0 k (fun _ => True) b.t ≤ actualB ω r 0 k (fun _ => True) b.t ∧
        actualB ω r 0 k (fun _ => True) b.t ≤ B*z) := by
  obtain ⟨t₀,U,D,ht₀,hU,hD,hhist⟩ := history_recovery_of_certificates hw hstart hR hB
  obtain ⟨M,hM,hquiet⟩ := hquiet
  obtain ⟨m,hm,hloud⟩ := hloud
  let cs := boundCost 2 1 r 0 U D
  let cs' := cs*max 1 (gainCost r*Real.sqrt 16)
  have hcs := boundCost_pos 2 1 r 0 U D
  let cx := Transfer.comparison 2 1 r 0
  let cb := baseCost 1 r*max 1 (gainCost r*Real.sqrt 16)
  let clo := loudGainLower/rhoUpper/2*m
  let cl := cx*(2+projectionCost 1 r 0 D)/clo
  let cu := allCost 2 1 r 0*max 1 (gainCost r*Real.sqrt 8)
  have hcx := Transfer.comparison_pos 2 1 r 0
  have hclo : 0 < clo := by unfold clo; have := loudGainLower_pos; have := rhoUpper_pos; positivity
  have hcb : 0 < cb := mul_pos (zero_lt_one.trans_le (baseCost_ge 1 r))
    (zero_lt_one.trans_le (le_max_left _ _))
  have hcl : 0 < cl := by unfold cl; have := projectionCost_pos 1 r 0 hD; positivity
  have hcu : 0 < cu := mul_pos (allCost_pos ..) (zero_lt_one.trans_le (le_max_left _ _))
  constructor
  · refine ⟨cs,cs',hcs,mul_pos hcs (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
    filter_upwards [hhist] with j hj
    exact (hj _ (blocks j).cutoff_succ).1
  · let A := max 2 cl
    let B := max (2*cx*(M+cb)) cu
    refine ⟨A,B,zero_lt_two.trans_le (le_max_left _ _),hcu.trans_le (le_max_right _ _),?_⟩
    filter_upwards [hhist,hquiet,hloud] with j hj hq hl
    let b := blocks j
    let k := b.cutoff
    let z := b.t*rho ω r k
    let H := (b.P.curr:ℝ)^delta
    have hp : 0 < (b.P.curr:ℝ) := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
    have hz : 0 < z := by
      have hε : 0 < b.t := Real.rpow_pos_of_pos hp _
      let a : Assumptions ω 2 1 r 0 := ⟨hw,by norm_num,by norm_num,history_dioph hw hstart hR hB,
        by norm_num [r],le_rfl,by norm_num [r]⟩
      exact mul_pos hε (by simpa only [sub_zero] using a.rho_pos k)
    have hH : 0 < H := Real.rpow_pos_of_pos hp _
    obtain ⟨_,hJB,hUp,hq',hl'⟩ := hj k b.cutoff_succ
    dsimp only
    cases he : b.loud
    · have he' : (blocks j).loud=false := he
      obtain ⟨hL,_,hU'⟩ := hq' M (hq he')
      have hJ := pos_of_mul_pos_right (hz.trans_le hL) (by norm_num : (0:ℝ)≤2)
      simp only [Bool.false_eq_true,if_false,mul_one]
      exact ⟨hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le),hJB,
        hU'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le)⟩
    · have he' : (blocks j).loud=true := he
      obtain ⟨f,L,hf,ht,hN,hQ,hL,hMass⟩ := hl he'
      have hh := hl' m hm f L hf ht hN hQ hL hMass
      have hL' : z*H ≤ cl*actualJ ω r 0 k (fun _ => True) b.t := by
        calc
          _ ≤ (cx*(2+projectionCost 1 r 0 D)*actualJ ω r 0 k (fun _ => True) b.t)/clo :=
            (le_div_iff₀ hclo).2 ((le_of_eq (by unfold clo; ring)).trans hh)
          _ = _ := by unfold cl; ring
      have hJ := pos_of_mul_pos_right ((mul_pos hz hH).trans_le hL') hcl.le
      simp only [if_true]
      exact ⟨hL'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ.le),hJB,
        hUp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hz hH).le)⟩

end KAM.III.History
