import KAM.III.SharpPrice

/-! Uniform assembly of the sharp upper column outside the finite transition lemma. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile Filter

def TransitionLaw (h : SparsePairs hw) (C : ℝ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop, ∀ N L : ℕ, ∀ t : ℝ, ∀ f : X,
    (h.P j:ℝ)^(1.1:ℝ) ≤ (N:ℝ)+1 → N < L →
    0 < t → clusterBudget (h.P j) (h.Q j) t ≤ (h.P j:ℝ)^(0.0001:ℝ) →
    t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ) → ‖f‖ ≤ t → ‖f‖ ≤ Shell.small 2 C r → proj L f = f →
    widthCost (h.P j) ‖proj N f‖ ≤ 1/16 →
    Focus (h.Q j) L (widthCost (h.P j) ‖proj N f‖) →
    Adjusted (h.P j) (h.Q j) (carrier (L:ℤ) (axis ω r 0 f)) t ‖proj N f‖ R

def UpperLaw (h : SparsePairs hw) (C : ℝ) : Prop :=
  ∃ η D : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ Shell.small 2 C r ∧ 0 ≤ D ∧
    ∀ᶠ j in atTop, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j → ∀ t, 0 < t → t ≤ η →
      ∀ (i : Hidden N) (f : X), ‖f‖ ≤ t → proj i.L f = f →
        Invoice (h.P j) (h.Q j) N t ‖proj N f‖ ‖Hidden.v ω r 0 f i‖ D

theorem upper_of_focus (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hc : CentralThin h) (hf : TransitionLaw h C) : UpperLaw h C := by
  obtain ⟨u,a,hu,ha,hc'⟩ := hc
  obtain ⟨b,hb,hr⟩ := replace_late h
  obtain ⟨c,hc,hg⟩ := hf
  let D := commonCost a b c
  obtain ⟨hd,h₁,h₂,hl,he,hn,hs⟩ := common_bounds ha.le hb hc
  have hd' : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1024) hd
  let η := min (min u 1) (min (Shell.small 2 C r) (1/D))
  have hη : 0 < η := by
    have := Shell.small_pos 2 reg.positive r
    unfold η
    positivity
  have hleft : η ≤ min u 1 := min_le_left _ _
  have hright : η ≤ min (Shell.small 2 C r) (1/D) := min_le_right _ _
  refine ⟨η,D,hη,hleft.trans (min_le_right _ _),hright.trans (min_le_left _ _),hd'.le,?_⟩
  have hbig := (Flow.p_top h).eventually (eventually_ge_atTop (2:ℝ))
  have hsmall := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).comp (Flow.p_top h)).eventually
    (eventually_le_nhds (show (0:ℝ) < 1/D by positivity))
  filter_upwards [hc',hr,hg,linear_cluster_rows_eventually h,hbig,hsmall] with j hC hR hG hL hB hS
  intro N hP hQ t ht ht' i f hft hf'
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hfu : ‖f‖ ≤ u := (hft.trans ht').trans (hleft.trans (min_le_left _ _))
  have hft' : ‖f‖ ≤ 1 := (hft.trans ht').trans (hleft.trans (min_le_right _ _))
  have hfs : ‖f‖ ≤ Shell.small 2 C r :=
    (hft.trans ht').trans (hright.trans (min_le_left _ _))
  have htd := ht'.trans (hright.trans (min_le_right _ _))
  have hpay {B : ℝ} (hx : B ≤ D) : B*t ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx ht.le).trans ((le_div_iff₀ hd').mp htd)
  obtain ⟨hx,hp',hδ⟩ := price_ready hd hp h₁ h₂ (norm_nonneg (proj N f))
    ((Wiener.proj_norm N f).trans (hft.trans htd)) hS
  rcases lt_or_ge (8*i.L) (h.Q j) with hlow|hhigh
  · apply Invoice.mono hp hq ht.le _ hl
    exact low_invoice h reg hfs hft' hf' hft hP i.high hlow hB hx ha.le hp' (hpay hl)
      (fun ht => hC i.L (hP.trans i.high) ht f hf' hfu) i.z i.unit
  rcases le_or_gt (i.L:ℝ) ((h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ)) with hmid|hfar
  · have hm : Middle (h.P j) (h.Q j) i.L := ⟨hhigh,hmid⟩
    rcases hR N t ht with hh|⟨hk,hT,htp⟩
    · apply Invoice.mono hp hq ht.le _ hn
      exact normal_invoice h reg hfs hft' hf' hft hP i.high hm hx hδ hb hh (hpay hn) i.z i.unit
    apply Invoice.mono hp hq ht.le _ hs
    exact focused_invoice h reg hfs hft' hf' ht hft htp hP i.high hm hx hδ hc
      (hG N i.L t f hk i.high ht hT htp hft hfs hf' hδ) i.z i.unit
  apply Invoice.mono hp hq ht.le _ he
  exact far_invoice h reg hfs hft' hf' hft hP i.high hQ hhigh hfar.le hδ
    (hL N hQ).1 (hpay he) i.z i.unit

end KAM.III.Sharp
