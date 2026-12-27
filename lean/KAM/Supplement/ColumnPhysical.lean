import KAM.Supplement.ColumnSum

/-! Uniform bounds for all hidden columns, with no restriction on unobserved modes. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile KAM.III.Sharp

structure ColumnWindow (ω : ℝ) (P Q : ℕ) (C A : ℝ) : Prop where
  big : 2 ≤ (P:ℝ)
  obs : P ≤ cut P+1
  outer : cut P+1 ≤ Q
  small : rad P ≤ Shell.small 2 C r
  bounded : rad P ≤ 1
  thin : (P:ℝ)^(-0.01:ℝ) ≤ 1/1024
  charge : price P (rad P) ≤ 1/40
  width : widthCost P (rad P) ≤ 1/16
  central : ∀ L : ℕ, P ≤ L → (L:ℝ) ≤ lStar P → ∀ f : X, proj L f = f → ‖f‖ ≤ rad P →
    projectedMass P L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      1+A*(1+(L:ℝ)/kStar P)*(P:ℝ)^(-c₀)

variable {A C R x : ℝ} {ok : X → Prop}

lemma rowCap.second {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    (hr : rowCap ω (h.P j) (h.Q j) x) :
    h.secondProfile j ((cut (h.P j):ℝ)+1) ≤ (h.Q j:ℝ)^(2-r)*x := by
  refine le_trans ?_ hr.1
  exact max_le (le_max_of_le_right
    (le_mul_of_one_le_left (by positivity) ((by norm_num : (1:ℝ) ≤ 6.85).trans peak_lower)))
      (le_max_left _ _)

theorem physical_columns {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (ha : 0 ≤ A)
    (hw' : ColumnWindow ω (h.P j) (h.Q j) C A)
    (hx : 3 ≤ x) (hr : x ≤ R) (hl : rowCap ω (h.P j) (h.Q j) x)
    (hc : rawCap ω (h.P j) (h.Q j) ok x) :
    columns ω (h.P j) (h.Q j) ok (x + columnLoss (h.P j) A R) := by
  intro i f hf he ho
  let m := ‖proj (cut (h.P j)) f‖
  have hm : 0 ≤ m := norm_nonneg _
  have ht : m ≤ rad (h.P j) := (Wiener.proj_norm _ f).trans hf
  have hfs := hf.trans hw'.small
  have hf1 := hf.trans hw'.bounded
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hd : 0 ≤ (h.Q j:ℝ)^(2-r) := by positivity
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hk := hw'.obs
  have hn := i.high
  have hδ := (width_upper ht).trans hw'.width
  rcases lt_or_ge (8*i.L) (h.Q j) with hlow|hhigh
  · exact low_score_pay hp ha hd hx' hr hm ht (hl.second h j)
      (low_column h reg hfs hf1 he hk hn hlow hw'.big hw'.thin ha
        ((price_upper ht).trans hw'.charge)
        (fun hi => hw'.central i.L (hk.trans hn) hi f he hf) i.z i.unit)
  rcases le_or_gt (i.L:ℝ) ((h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ)) with hmid|hfar
  · exact middle_score_pay hp ha hd hx' hr hm ht
      (middle_column h reg hfs hf1 he hk hn ⟨hhigh,hmid⟩ hw'.thin hδ hx
        (hc.focused h.data reg hw'.small hf ho hδ) i.z i.unit)
  have hh := single_band h j i.pos (width_pos hp hm) hδ (high_extreme hp hm hfar.le)
    hw'.outer (mul_nonneg hd hx') hl.2
    (band_sample_row_unit (History.Loud.full_axis h.data reg hfs).mem
      (Jet.unpack_real _ _).2 i.L)
  exact far_score_pay hp ha hd hx' hr hm ht
    (high_column h reg hfs hf1 he hk hn hhigh hh i.z i.unit)

end KAM.Supplement
