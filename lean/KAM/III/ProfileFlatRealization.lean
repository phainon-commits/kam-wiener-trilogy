import KAM.III.ProfileTestPrefix
import KAM.III.ProfileLinearLower
import KAM.III.ProfileBelow

/-! Real flat-background witnesses for the two branches of the leading constant. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II
open Wiener (X proj)

theorem flat_test_pair {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {N q : ℕ} (reg : Shell.Regime ω 2 1 C r) (ht : 0 < t)
    (ht₁ : t ≤ 1) (ht₂ : t ≤ Shell.small 2 C r)
    (hq : N < q) (hQ : (q:ℝ) ≤ 2*(h.Q j:ℝ))
    {D e : ℝ}
    (hrow : D ≤ 4*Real.pi^2*Strip.K ω r q)
    (herr : 4*Real.pi^2*realizationConstant*(h.Q j:ℝ)^4*(q:ℝ)^(1-2*r) ≤ e) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f = proj N g ∧
      2*t*(D-e) ≤ 4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let i : Hidden N := ⟨q,hq,1,norm_one⟩
  obtain ⟨f,g,hf,hg,hp,hl⟩ := physical_sparse_cosine_test h j reg ht₂ i hQ 0
    (by simpa only [norm_zero] using ht.le) (map_zero _)
  have hFlat : ‖Hidden.v ω r 0 0 i‖ = Strip.K ω r q := by
    simpa only [Hidden.v,Hidden.H,i,sub_zero] using
      (cosine_gain reg hw (by norm_num : (0:ℝ) ≤ 0) i.pos 1 norm_one)
  rw [norm_zero,sub_zero,hFlat] at hl
  change 2*(t*(Strip.K ω r q-realizationConstant*(h.Q j:ℝ)^4*(q:ℝ)^(1-2*r)*t)) ≤ _ at hl
  have hErr := (mul_le_mul_of_nonneg_left ht₁
    (show 0 ≤ 4*Real.pi^2*realizationConstant*(h.Q j:ℝ)^4*(q:ℝ)^(1-2*r) by
      positivity [realizationConstant_nonneg])).trans (by simpa only [mul_one] using herr)
  have hl' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*Real.pi^2)
  refine ⟨f,g,hf,hg,hp,?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hrow hErr) (by positivity : 0 ≤ 2*t)).trans
    (by linear_combination hl')

theorem multiple_test_error {P Q k q : ℝ} (hP : 1 ≤ P) (hQ : 0 < Q)
    (hk : 0 < k) (hkq : k ≤ q) (hPq : P ≤ q) (hQp : Q ≤ 2*P^(1.72:ℝ)) :
    Q^4*q^(1-2*r) ≤ 4*P^(-c₀)*gain r P Q k := by
  have hP₀ := zero_lt_one.trans_le hP
  have hq := hk.trans_le hkq
  have he : 0 ≤ r+2 := by norm_num [r]
  have hPow := Real.rpow_le_rpow hk.le hkq he
  have hp := Real.rpow_le_rpow_of_nonpos hP₀ hPq (by norm_num [r] : 3-r≤0)
  have hFirst : q^(1-2*r)*k^(r+2) ≤ P^(3-r) :=
    ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by
      rw [← Real.rpow_add hq]
      congr 1
      ring)).trans hp
  have hSecond : Q^2 ≤ 4*P^(3.44:ℝ) := by
    have H := pow_le_pow_left₀ hQ.le hQp 2
    rw [mul_pow,← Real.rpow_natCast (P^(1.72:ℝ)) 2,← Real.rpow_mul hP₀.le] at H
    rw [show (1.72:ℝ)*(2:ℕ)=3.44 by norm_num,show (2:ℝ)^2=4 by norm_num] at H
    exact H
  have hThird : Q^2*(q^(1-2*r)*k^(r+2)) ≤ 4*P^2*P^(-c₀) := by
    refine (mul_le_mul hSecond hFirst (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← Real.rpow_add hP₀]
    have hpow : P^(3.44+(3-r)) ≤ P^(2-c₀) :=
      Real.rpow_le_rpow_of_exponent_le hP (by norm_num [c₀,r])
    have H := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤4)
    rw [show 2-c₀=2 + -c₀ by ring,Real.rpow_add hP₀ 2 (-c₀),Real.rpow_two] at H
    simpa only [mul_assoc] using H
  have hm := mul_le_mul_of_nonneg_right hThird (show 0 ≤ Q^2*k^(-r-2) by positivity)
  have hf : k^(r+2)*k^(-r-2)=1 := by
    rw [← Real.rpow_add hk,show r+2+(-r-2)=0 by ring,Real.rpow_zero]
  unfold gain
  calc
    _ = (Q^2*(q^(1-2*r)*k^(r+2)))*(Q^2*k^(-r-2)) := by
      calc
        _ = Q^4*q^(1-2*r)*(k^(r+2)*k^(-r-2)) := by rw [hf,mul_one]
        _ = _ := by ring
    _ ≤ _ := hm.trans_eq (by ring)

theorem golden_test_error {P Q q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQq : Q ≤ q) :
    Q^4*q^(1-2*r) ≤ P^(-c₀)*Q^(2-r) := by
  have hp := zero_lt_one.trans_le hP
  have hQ := hp.trans_le hPQ
  calc
    _ ≤ Q^4*Q^(1-2*r) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hQ hQq (by norm_num [r])) (by positivity)
    _ = Q^(3-r)*Q^(2-r) := by
      rw [← Real.rpow_natCast Q 4,← Real.rpow_add hQ,← Real.rpow_add hQ]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos hp hPQ
      (by norm_num [r])).trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num [r,c₀]))) (by positivity)

def flatRealizationError : ℝ := 512+16*Real.pi^2*realizationConstant

theorem flatRealizationError_nonneg : 0 ≤ flatRealizationError := by
  unfold flatRealizationError
  positivity [realizationConstant_nonneg]

theorem flat_realization {ω Creg t : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 Creg r) (j N : ℕ) (hPN : h.P j ≤ N+1) (hNQ : N+1 ≤ h.Q j)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ht₂ : t ≤ Shell.small 2 Creg r)
    (hcase : C (clusterBudget (h.P j) (h.Q j) t) = W ∨
      C (clusterBudget (h.P j) (h.Q j) t)*(h.Q j:ℝ)^(2-r) ≤
        gain r (h.P j) (h.Q j) ((N:ℝ)+1)) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f = proj N g ∧
      2*(t*clusterLambda (h.P j) (h.Q j) N (C (clusterBudget (h.P j) (h.Q j) t)))*
        (1-flatRealizationError*clusterNonlinearError (h.P j) N) ≤
      4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let k : ℝ := (N:ℝ)+1
  let T := clusterBudget P Q t
  let Λ := clusterLambda P Q N (C T)
  let E := clusterNonlinearError P N
  let B := 16*Real.pi^2*realizationConstant
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hPQn : h.P j ≤ h.Q j := hPN.trans hNQ
  have hPQ : P ≤ Q := Nat.cast_le.mpr hPQn
  have hk : 0 < k := by unfold k; positivity
  have hT : 0 < T := by unfold T clusterBudget; positivity
  have hE : 0 ≤ E := by unfold E clusterNonlinearError; positivity
  have hE₁ : P^(-c₀) ≤ E := le_add_of_nonneg_right (by positivity)
  have hE₂ : P/k ≤ E := le_add_of_nonneg_left (by positivity)
  have hE₃ : P^(-0.01:ℝ) ≤ E := ((Real.rpow_le_rpow_of_exponent_le hP
    (by norm_num [c₀])).trans hE₁)
  have hB : 0 ≤ B := by unfold B; positivity [realizationConstant_nonneg]
  by_cases hDom : C T*Q^(2-r) ≤ gain r P Q k
  · obtain ⟨q,hq,hqCap,hqRow⟩ := P_multiple_test_located h j N
    have hLt : q ≤ 2*h.Q j := by omega
    have hLQ : (q:ℝ) ≤ 2*Q := by
      change (q:ℝ) ≤ 2*(h.Q j:ℝ)
      exact_mod_cast hLt
    have hkq : k ≤ (q:ℝ) := by unfold k; exact_mod_cast hq
    have hpq : P ≤ (q:ℝ) := (Nat.cast_le.mpr (hPN.trans hq))
    have hc := multiple_test_error hP hQ hk hkq hpq (h.Q_bounds j).2
    have herr := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 4*Real.pi^2*realizationConstant by positivity [realizationConstant_nonneg])
    have he : 4*Real.pi^2*realizationConstant*Q^4*(q:ℝ)^(1-2*r) ≤ gain r P Q k*(B*P^(-c₀)) := by
      unfold B
      nlinarith only [herr]
    obtain ⟨f,g,hf,hg,hproj,hout⟩ := flat_test_pair h j reg ht ht₁ ht₂ hq hLQ hqRow he
    refine ⟨f,g,hf,hg,hproj,?_⟩
    change 2*(t*Λ)*(1-flatRealizationError*E) ≤ _
    have hΛ : Λ = gain r P Q k := max_eq_left hDom
    rw [hΛ]
    have hG : 0 ≤ gain r P Q k := by unfold gain; positivity
    have hfee : 8*(P/k)+B*P^(-c₀) ≤ flatRealizationError*E := by
      have H₁ := mul_le_mul_of_nonneg_left hE₂ (by norm_num : (0:ℝ)≤8)
      have H₂ := mul_le_mul_of_nonneg_left hE₁ hB
      change _ ≤ (512+B)*E
      nlinarith only [H₁,H₂,hE]
    have hCompare := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hfee 1) hG)
      (show 0 ≤ 2*t by positivity)
    apply le_trans _ hout
    convert hCompare using 1 <;> ring
  · have hCW : C T = W := hcase.resolve_right hDom
    have hΛ : Λ = W*Q^(2-r) := by
      unfold Λ clusterLambda
      change max (gain r P Q k) (C T*Q^(2-r)) = _
      rw [max_eq_right (le_of_not_ge hDom),hCW]
    let q := h.Q j+h.P j
    have hq : N < q := by omega
    have hLQ : (q:ℝ) ≤ 2*Q := by
      have he : q ≤ 2*h.Q j := by omega
      change (q:ℝ) ≤ 2*(h.Q j:ℝ)
      exact_mod_cast he
    have hqQ : Q ≤ (q:ℝ) := Nat.cast_le.mpr (Nat.le_add_right ..)
    obtain ⟨ha,_,hc⟩ := sparse_cluster_small_errors h j
    let u := CF.pair hw (h.index j+1)
    let fee := 8*(P/Q+|clusterTheta u-golden|/(1-golden))
    have hD : (0.3:ℝ) ≤ 1-golden := by linarith [golden_bounds.2]
    have hfee : fee ≤ 512*P^(-0.01:ℝ) := by
      unfold fee
      have h₁ := div_le_div_of_nonneg_left (abs_nonneg (clusterTheta u-golden)) (by norm_num) hD
      have h₂ := div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ)≤0.3)
      change P/Q ≤ 2*P^(-0.01:ℝ) at ha
      change |clusterTheta u-golden|/0.3 ≤ (16*P^(-0.01:ℝ))/0.3 at h₂
      have hh := h₁.trans (h₂.trans_eq (show _ = (160/3:ℝ)*P^(-0.01:ℝ) by ring))
      linarith only [ha,hh,(by positivity : 0 ≤ P^(-0.01:ℝ))]
    have hc := golden_test_error hP hPQ hqQ
    have he : 4*Real.pi^2*realizationConstant*Q^4*(q:ℝ)^(1-2*r) ≤ W*Q^(2-r)*(B*P^(-c₀)) := by
      have H := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 4*Real.pi^2*realizationConstant by positivity [realizationConstant_nonneg])
      have H' := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)≤6.85).trans peak_lower)
        (show 0 ≤ Q^(2-r)*(B*P^(-c₀)) by positivity)
      unfold B at *
      nlinarith only [H,H',(by positivity [realizationConstant_nonneg] :
        0 ≤ Real.pi^2*realizationConstant*P^(-c₀)*Q^(2-r))]
    have hrow : W*Q^(2-r)*(1-fee) ≤ 4*Real.pi^2*Strip.K ω r q := by
      simpa only [mul_comm W] using Q_add_P_test h j
    obtain ⟨f,g,hf,hg,hproj,hout⟩ := flat_test_pair h j reg ht ht₁ ht₂ hq hLQ hrow he
    refine ⟨f,g,hf,hg,hproj,?_⟩
    change 2*(t*Λ)*(1-flatRealizationError*E) ≤ _
    rw [hΛ]
    have hF : fee+B*P^(-c₀) ≤ flatRealizationError*E := by
      change _ ≤ (512+B)*E
      have H := mul_le_mul_of_nonneg_left hE₃ (by norm_num : (0:ℝ)≤512)
      have H' := mul_le_mul_of_nonneg_left hE₁ hB
      nlinarith only [hfee,H,H']
    have hCompare := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hF 1) (show 0 ≤ W*Q^(2-r) by unfold W w; positivity))
      (show 0 ≤ 2*t by positivity)
    apply le_trans _ hout
    convert hCompare using 1 <;> ring

end KAM.III.Profile
