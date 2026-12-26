import KAM.III.SignedReturn
import KAM.III.PairPrevious
import KAM.III.LedgerSigned

noncomputable section
namespace KAM.III
open KAM.I

theorem cf_scale_bracket {ω S : ℝ} (hw : Irrational ω) (hS : 2 ≤ S) :
    ∃ i : ℕ, (CF.den hw i:ℝ) < S ∧ S ≤ (CF.den hw (i+1):ℝ) := by
  let k := ⌈S⌉₊-1
  have hk : 1 ≤ k := by
    have h := (Nat.le_ceil S)
    have h' : 2 ≤ ⌈S⌉₊ := by exact_mod_cast hS.trans h
    omega
  obtain ⟨i, hi, hi'⟩ := CF.bracket hw hk
  have hk₁ : (k:ℝ) < S := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ S by linarith)
    have h' : (k:ℝ)+1 = ⌈S⌉₊ := by
      exact_mod_cast (show k+1=⌈S⌉₊ by dsimp [k] at *; omega)
    linarith
  have hk₂ : ⌈S⌉₊ ≤ CF.den hw (i+1) := by
    dsimp [k] at hi'
    omega
  exact ⟨i,(Nat.cast_le.mpr hi).trans_lt hk₁,(Nat.le_ceil S).trans (Nat.cast_le.mpr hk₂)⟩

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem earlier_jump_product (j i : ℕ) (hi : i < h.index (j+1))
    (hjump : (2:ℝ)*(CF.den hw i) < CF.den hw (i+1)) :
    (CF.den hw i:ℝ)*(CF.den hw (i+1):ℝ) ≤ 2*(h.P (j+1):ℝ)^(0.2654:ℝ) := by
  have hi₀ : 1 ≤ i := by
    by_contra! hh
    have he : i=0 := by omega
    subst i
    rw [h.initial,CF.den_zero] at hjump
    norm_num at hjump
  obtain ⟨a, ha⟩ : ∃ a, i=h.index a ∨ i=h.index a+1 := by
    by_contra! hn
    have hs := congrArg (fun n : ℕ => (n:ℝ)) (h.ordinary i hi₀ (fun a => hn a))
    rw [Nat.cast_add] at hs
    have hm : (CF.den hw (i-1):ℝ) ≤ CF.den hw i :=
      Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.sub_le i 1))
    linarith
  have hMono : Monotone h.index := monotone_nat_of_le_succ fun a =>
    (Nat.le_add_right _ 2).trans (h.separated a)
  have haj : a ≤ j := by
    by_contra! hh
    have hm := hMono (show j+1 ≤ a by omega)
    rcases ha with ha|ha <;> omega
  let p : ℝ := h.P a
  let q : ℝ := h.Q a
  let P : ℝ := h.P (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (den_pos hw _)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (den_pos hw _)
  have hpq : p^(1.72:ℝ) ≤ 2*q := by
    have hh := (h.Q_bounds a).1
    change p^(1.72:ℝ)/2 ≤ q at hh
    linarith
  have hqP : q ≤ P^(101/602:ℝ) := by
    refine le_trans ?_ (h.previous_Q j)
    have hm := hMono haj
    exact Nat.cast_le.mpr (KAM.II.den_mono hw (by omega))
  have hpow : p ≤ 2*q^(25/43:ℝ) := by
    have e : (0:ℝ) ≤ 25/43 := by norm_num
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hp) _) hpq e
    rw [← Real.rpow_mul (zero_le_one.trans hp),show (1.72:ℝ)*(25/43)=1 by norm_num,
      Real.rpow_one,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (zero_le_one.trans hq)] at hh
    have ht : (2:ℝ)^(25/43:ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (25/43:ℝ) ≤ 1)
    exact hh.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have hprod : p*q ≤ 2*P^(0.2654:ℝ) := by
    calc
      _ ≤ (2*q^(25/43:ℝ))*q := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hq)
      _ = 2*q^(68/43:ℝ) := by
        rw [mul_assoc,← Real.rpow_add_one (by linarith : q ≠ 0)]
        congr 2
        norm_num
      _ ≤ 2*(P^(101/602:ℝ))^(68/43:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hq) hqP (by norm_num)) (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_mul (zero_le_one.trans hP)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by norm_num)
  rcases ha with ha|ha
  · subst i
    change (h.U a:ℝ)*p ≤ _
    have hu : (h.U a:ℝ) ≤ p^(1/2:ℝ) := by
      have ht : (h.U a:ℝ)^2 ≤ p := by dsimp [p]; exact_mod_cast (h.P_bounds a).1
      have ht' := Real.rpow_le_rpow (sq_nonneg (h.U a:ℝ)) ht (by norm_num : (0:ℝ) ≤ 1/2)
      rw [← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _),
          show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at ht'
      exact ht'
    calc
      _ ≤ p^(1/2:ℝ)*p := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hp)
      _ = p^(1.5:ℝ) := by rw [← Real.rpow_add_one (by linarith : p ≠ 0)]; norm_num
      _ ≤ p^(1.72:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ ≤ 2*q := hpq
      _ ≤ 2*P^(101/602:ℝ) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  · subst i
    exact hprod

def nearOrbit_at_scale (j : ℕ) {S : ℝ} (hS : 2 ≤ S)
    (hU : S ≤ h.U (j+1)) (N : ℕ) :
    NearOrbit ω S (max (2*S) (4*(N:ℝ)/S*(h.P (j+1):ℝ)^(0.2654:ℝ))) N := by
  classical
  let i := Classical.choose (cf_scale_bracket hw hS)
  have hi := Classical.choose_spec (cf_scale_bracket hw hS)
  let u := CF.pair hw i
  have hSpos : 0 < S := by linarith
  have hSQ : S ≤ u.Q := hi.2
  let B := max (2*S) (4*(N:ℝ)/S*(h.P (j+1):ℝ)^(0.2654:ℝ))
  have enlarge {b : ℝ} (a : NearOrbit ω S b N) (hb : b ≤ B) :
      NearOrbit ω S B N :=
    ⟨a.lag,a.winding,fun i hi => (a.lag_bound i hi).trans hb,
      a.size_bound,a.separation_lo,a.separation_hi⟩
  by_cases hsmall : (u.Q:ℝ) ≤ 2*S
  · exact enlarge (nearOrbit_bounded u hSpos hSQ hsmall N) (le_max_left _ _)
  have hh : (u.q:ℝ) < S := hi.1
  have hij : i < h.index (j+1) := by
    by_contra! H
    have hm : (h.U (j+1):ℝ) ≤ u.q := Nat.cast_le.mpr (KAM.II.den_mono hw H)
    linarith
  have hbig : 2*(u.q:ℝ) < u.Q := by linarith
  refine enlarge (nearOrbit_largeJump u hSpos hSQ N) (le_trans ?_ (le_max_right _ _))
  have H : (u.q:ℝ)*(u.Q:ℝ) ≤ 2*(h.P (j+1):ℝ)^(0.2654:ℝ) :=
    h.earlier_jump_product j i hij hbig
  calc
    _ = (2*(N:ℝ)/S)*((u.q:ℝ)*u.Q) := by ring
    _ ≤ (2*(N:ℝ)/S)*(2*(h.P (j+1):ℝ)^(0.2654:ℝ)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

def nearOrbit_ledger (j : ℕ) (x : Ledger.Point)
    (hS : 2 ≤ (h.P (j+1):ℝ)^(x.widthExp+x.massExp))
    (hU : (h.P (j+1):ℝ)^(x.widthExp+x.massExp) ≤ h.U (j+1)) :
    NearOrbit ω ((h.P (j+1):ℝ)^(x.widthExp+x.massExp))
      (4*(h.P (j+1):ℝ)^x.returnExp) ⌊(h.P (j+1):ℝ)^x.massExp⌋₊ := by
  let P : ℝ := h.P (j+1)
  let N := ⌊P^x.massExp⌋₊
  let S := P^(x.widthExp+x.massExp)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (den_pos hw _)
  have hp : 0 < P := by linarith
  have hS' : 0 < S := Real.rpow_pos_of_pos hp _
  let a := h.nearOrbit_at_scale j hS hU N
  have hN : (N:ℝ) ≤ P^x.massExp := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hR : 0 ≤ P^x.returnExp := Real.rpow_nonneg hp.le _
  have hSR : S ≤ P^x.returnExp := Real.rpow_le_rpow_of_exponent_le hP x.width_return
  have hB : max (2*S) (4*(N:ℝ)/S*P^(0.2654:ℝ)) ≤ 4*P^x.returnExp := by
    apply max_le
    · linarith
    · calc
        _ ≤ 4*(P^x.massExp)/S*P^(0.2654:ℝ) := by gcongr
        _ = 4*P^(0.2654-x.widthExp) := by
          dsimp [S]
          rw [mul_div_assoc,← Real.rpow_sub hp, mul_assoc,← Real.rpow_add hp]
          congr 2
          ring
        _ ≤ _ := by
          gcongr
          rw [x.return_branches]
          exact le_max_left _ _
  exact ⟨a.lag,a.winding,fun i hi => (a.lag_bound i hi).trans hB,
    a.size_bound,a.separation_lo,a.separation_hi⟩
end SparsePairs
end KAM.III
