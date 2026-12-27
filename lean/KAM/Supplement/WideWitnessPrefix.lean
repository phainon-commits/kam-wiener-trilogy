import KAM.Supplement.WideTail
import KAM.III.ProfileTestPrefix
import KAM.III.SharpDamp

/-! Prefix inverse costs retain the fixed delay constant and remain linear in Q. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)

def widePrefixFactor (H : ℝ) : ℝ := 4*H*2^r

def wideTestInverseConstant (H : ℝ) : ℝ :=
  (prefixSingleFactor r (1/128)+prefixSingleFactor r (1/512))*
    Real.sqrt (spacingConstant*widePrefixFactor H)

def wideRealizationConstant (H : ℝ) : ℝ :=
  (635000*120*Real.exp (8*Real.pi))*(wideTestInverseConstant H)^4

theorem wideRealizationConstant_nonneg (H : ℝ) : 0 ≤ wideRealizationConstant H := by
  unfold wideRealizationConstant
  positivity

theorem wide_prefix_majorant {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j L : ℕ)
    (hL : 0 < L) (hLQ : (L:ℝ) ≤ 2*(h.Q j:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω L M r ∧
      M^2 = spacingConstant*(widePrefixFactor h.H*(h.Q j:ℝ)^2) := by
  let Q : ℝ := h.Q j
  let A : ℝ := widePrefixFactor h.H
  have hQ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hS : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hH : 0 < h.H := zero_lt_one.trans_le h.H_ge
  have hA : 1 ≤ A := by
    have htwo := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num [r] : 0≤r)
    unfold A widePrefixFactor
    have h4 : 1 ≤ 4*h.H := by linarith [h.H_ge]
    exact (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ 2^r) h4).trans'
      (by exact htwo)
  have hr : 0 ≤ r := by norm_num [r]
  have row (i : ℕ) (hi : 0 < i) :
      ((chord ω i)⁻¹)^2 ≤ (A*Q^2)*(1+(i:ℝ)/L)^r := by
    by_cases hiQ : i < h.Q j
    · refine (High.before_den hw hi hiQ).trans ?_
      exact ((le_mul_of_one_le_left (sq_nonneg Q) hA).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hr)))
    · obtain ⟨n,hn,hn'⟩ := CF.bracket hw hi
      have hnl : h.index j+2 ≤ n := by
        by_contra! hh
        have H := den_mono hw (show n+1 ≤ h.index j+2 by omega)
        change CF.den hw (n+1) ≤ h.Q j at H
        omega
      let u := CF.pair hw n
      have hstrict : u.q < u.Q := hn.trans_lt hn'
      have hc := chord_pos hw (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0)
      have hInv : (chord ω i)⁻¹ ≤ (u.Q:ℝ) := (inv_le_iff_one_le_mul₀ hc).mpr
        ((by norm_num : (1:ℝ)≤2).trans
          ((u.chord_pair hstrict).1.trans
            (mul_le_mul_of_nonneg_left (u.chord_best hstrict hi hn') u.Qpos.le)))
      have hTail := h.tail_after_Q j n hnl
      change (u.q:ℝ)^(-r)*(u.Q:ℝ)^2 ≤ 4*h.H*Q^(2-r) at hTail
      have hU : (u.Q:ℝ)^2 ≤ 4*h.H*Q^(2-r)*(u.q:ℝ)^r := by
        have H := mul_le_mul_of_nonneg_right hTail (Real.rpow_nonneg u.qpos.le r)
        rw [mul_right_comm,← Real.rpow_add u.qpos,neg_add_cancel,Real.rpow_zero,one_mul] at H
        exact H
      have hX : (u.q:ℝ) ≤ (2*Q)*(1+(i:ℝ)/L) := by
        calc
          _ ≤ (i:ℝ) := Nat.cast_le.mpr hn
          _ ≤ (L:ℝ)*(1+(i:ℝ)/L) := by rw [mul_add,mul_one,mul_div_cancel₀ _ hS.ne']; exact le_add_of_nonneg_left hS.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hLQ (by positivity)
      have hPow := Real.rpow_le_rpow u.qpos.le hX hr
      refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv 2).trans (hU.trans ?_)
      refine (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*Q) (by positivity : 0 ≤ 1+(i:ℝ)/L),
        Real.mul_rpow (by norm_num : (0:ℝ)≤2) hQ.le,show 2-r=2 + -r by ring,
        Real.rpow_add hQ,Real.rpow_two]
      unfold A widePrefixFactor
      have hcancel : Q^(-r)*Q^r=1 := by rw [← Real.rpow_add hQ,neg_add_cancel,Real.rpow_zero]
      calc
        _ = 4*h.H*2^r*Q^2*(Q^(-r)*Q^r)*(1+(i:ℝ)/L)^r := by ring
        _ = _ := by rw [hcancel,mul_one]
  exact Slow.prefix_of_point hw hS
    (mul_pos (zero_lt_one.trans_le hA) (sq_pos_of_pos hQ)) hr row

theorem wide_test_prefix_cost {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j L : ℕ)
    (hL : 0 < L) (hLQ : (L:ℝ) ≤ 2*(h.Q j:ℝ)) :
    SingleCost ω ((1/128:ℝ)/L) (wideTestInverseConstant h.H*(h.Q j:ℝ)) ∧
      SingleCost ω ((1/512:ℝ)/L) (wideTestInverseConstant h.H*(h.Q j:ℝ)) := by
  let H := h.H
  let Q : ℝ := h.Q j
  let A := widePrefixFactor H
  have hA : 1 ≤ A := by
    have htwo := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num [r] : 0≤r)
    have h4 : 1 ≤ 4*H := by unfold H; linarith [h.H_ge]
    exact htwo.trans (le_mul_of_one_le_left (by positivity) h4)
  have hQ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hS : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hS₁ : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hr : 0 ≤ r := by norm_num [r]
  obtain ⟨M,hM,hMaj,hSq⟩ := wide_prefix_majorant h j L hL hLQ
  change M^2 = spacingConstant*(A*Q^2) at hSq
  have hMass : M = Real.sqrt (spacingConstant*A)*Q := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (by positivity)
      rw [hSq,mul_pow,Real.sq_sqrt (mul_nonneg spacingConstant_pos.le (zero_le_one.trans hA))]
      exact le_of_eq (by ring)
    · apply le_of_sq_le_sq _ hM.le
      rw [hSq,mul_pow,Real.sq_sqrt (mul_nonneg spacingConstant_pos.le (zero_le_one.trans hA))]
      exact le_of_eq (by ring)
  have promote (c : ℝ) (hc : 0 < c)
      (hc' : prefixSingleFactor r c ≤ prefixSingleFactor r (1/128)+prefixSingleFactor r (1/512)) :
      SingleCost ω (c/L) (wideTestInverseConstant H*Q) := by
    have hcst : SingleCost ω (c/L) (prefixSingleFactor r c*M) := hMaj.singleCost hw hS₁ hM hr hc
    intro ρ E f hρ hE hf hF
    obtain ⟨h₁,h₂⟩ := hcst hρ hE hf hF
    have hE₀ : 0 ≤ E := (norm_nonneg _).trans (hF 0 (by
      have H : 0 < ρ := (show 0 < c/(L:ℝ) by positivity).trans hρ
      simpa [tube] using H))
    have hm : prefixSingleFactor r c*M ≤ wideTestInverseConstant H*Q := by
      rw [hMass,wideTestInverseConstant,mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hm hE₀),
      h₂.trans (mul_le_mul_of_nonneg_right hm hE₀)⟩
  exact ⟨promote _ (by norm_num) (le_add_of_nonneg_right (prefixSingleFactor_pos hr (by norm_num)).le),
    promote _ (by norm_num) (le_add_of_nonneg_left (prefixSingleFactor_pos hr (by norm_num)).le)⟩

end KAM.Supplement
