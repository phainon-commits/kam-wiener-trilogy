import KAM.Supplement.WideTail
import KAM.III.SignedSparseReturn
import KAM.III.RationalReverse
import KAM.III.LedgerSignedScale

/-! Arithmetic input for the signed-return and rational-label estimates. -/
noncomputable section
namespace KAM.III
open KAM.I

namespace ReadyPairs

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

include h in
theorem earlier_jump_productR (j i : ℕ) (hi : i < h.index (j+1))
    (hjump : (2:ℝ)*(CF.den hw i) < CF.den hw (i+1)) :
    (CF.den hw i:ℝ)*(CF.den hw (i+1):ℝ) ≤ 2*(h.P (j+1):ℝ)^(0.2654:ℝ) := by
  by_cases hpre : i < h.index 0
  · have hu₁ : (CF.den hw (i+1):ℝ) ≤ h.U 0 := Nat.cast_le.mpr
      (KAM.II.den_mono hw (show i+1 ≤ h.index 0 by omega))
    have hu₀ : (CF.den hw i:ℝ) ≤ h.U 0 := Nat.cast_le.mpr (KAM.II.den_mono hw hpre.le)
    have hPQ : (h.P 0:ℝ) ≤ h.Q j := by
      have hM := h.index_mono (Nat.zero_le j)
      exact Nat.cast_le.mpr (KAM.II.den_mono hw (show h.index 0+1 ≤ h.index j+2 by omega))
    have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (den_pos hw _)
    calc
      _ ≤ (h.U 0:ℝ)^2 := by rw [pow_two]; exact mul_le_mul hu₀ hu₁ (by positivity) (by positivity)
      _ ≤ h.P 0 := by exact_mod_cast (h.P_bounds 0).1
      _ ≤ h.Q j := hPQ
      _ ≤ (h.P (j+1):ℝ)^(0.167775:ℝ) := h.previous_Q j
      _ ≤ (h.P (j+1):ℝ)^(0.2654:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hi₀ : h.index 0 ≤ i := le_of_not_gt hpre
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
  have hqP : q ≤ P^(0.167775:ℝ) := by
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
      _ ≤ 2*(P^(0.167775:ℝ))^(68/43:ℝ) :=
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
      _ ≤ 2*P^(0.167775:ℝ) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  · subst i
    exact hprod

def nearOrbit_at_scaleR (j : ℕ) {S : ℝ} (hS : 2 ≤ S)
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
    h.earlier_jump_productR j i hij hbig
  calc
    _ = (2*(N:ℝ)/S)*((u.q:ℝ)*u.Q) := by ring
    _ ≤ (2*(N:ℝ)/S)*(2*(h.P (j+1):ℝ)^(0.2654:ℝ)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

def nearOrbit_ledgerR (j : ℕ) (x : Ledger.Point)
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
  let a := h.nearOrbit_at_scaleR j hS hU N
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

end ReadyPairs

end KAM.III

namespace KAM.III
open KAM.I

namespace ReadyPairs

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

include h in
theorem reverse_residualR (j k : ℕ) (hk₁ : h.index j+2 ≤ k) (hk₂ : k ≤ h.index (j+1)) :
    |reverseGolden*(CF.den hw k:ℝ)-(CF.den hw (k-1):ℝ)| ≤ h.Q j := by
  let α := reverseGolden
  have ha := reverseGolden_properties.1
  have ha2 := reverseGolden_properties.2
  have hMono : Monotone h.index := monotone_nat_of_le_succ fun a =>
    (Nat.le_add_right _ 2).trans (h.separated a)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k+1=h.index j+2
    · rw [he,show h.index j+2-1=h.index j+1 by omega]
      change |α*(h.Q j:ℝ)-(h.P j:ℝ)| ≤ h.Q j
      have hpq : (h.P j:ℝ) ≤ h.Q j :=
        Nat.cast_le.mpr (KAM.II.den_mono hw (by omega))
      apply abs_le.mpr
      have hq₀ : 0 ≤ (h.Q j:ℝ) := Nat.cast_nonneg _
      have hp₀ : 0 ≤ (h.P j:ℝ) := Nat.cast_nonneg _
      have H := mul_le_mul_of_nonneg_right ha.2.le hq₀
      have H' := mul_nonneg ha.1.le hq₀
      exact ⟨by linarith,by linarith⟩
    · have h₁ : h.index j+2 ≤ k := by omega
      have h₂ : k < h.index (j+1) := by omega
      have hord (a : ℕ) : k ≠ h.index a ∧ k ≠ h.index a+1 := by
        by_cases ha' : a ≤ j
        · have H := hMono ha'
          omega
        · have H := hMono (show j+1 ≤ a by omega)
          omega
      have hbase := h.index_mono (Nat.zero_le j)
      have hr := h.ordinary k (by omega) hord
      have hi := ih h₁ h₂.le
      change |α*(CF.den hw (k+1):ℝ)-(CF.den hw k:ℝ)| ≤ h.Q j
      rw [hr,Nat.cast_add]
      have hre : α*((CF.den hw k:ℝ)+(CF.den hw (k-1):ℝ))-(CF.den hw k:ℝ) =
          -α*(α*(CF.den hw k:ℝ)-(CF.den hw (k-1):ℝ)) := by
        nlinarith only [congrArg (fun x : ℝ => (CF.den hw k:ℝ)*x) ha2]
      rw [hre,abs_mul,abs_neg,abs_of_pos ha.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.2.le).trans hi

include h in
theorem reverse_ratio_errorR (j : ℕ) :
    |(h.V (j+1):ℝ)/h.U (j+1)-reverseGolden| ≤ (h.Q j:ℝ)/h.U (j+1) := by
  have H := h.reverse_residualR j (h.index (j+1)) (h.separated j) le_rfl
  change |reverseGolden*(h.U (j+1):ℝ)-(h.V (j+1):ℝ)| ≤ h.Q j at H
  have hU : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  rw [show (h.V (j+1):ℝ)/h.U (j+1)-reverseGolden =
      ((h.V (j+1):ℝ)-reverseGolden*(h.U (j+1):ℝ))/h.U (j+1) by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  exact div_le_div_of_nonneg_right H hU.le

include h in
theorem small_label_distanceR (j : ℕ) {q : ℕ} (hq : 1 ≤ q) (p : ℤ)
    (hsize : 8*(q:ℝ)^2*(h.Q j:ℝ) ≤ h.U (j+1)) :
    1/(8*(q:ℝ)^2) ≤ |(p:ℝ)/(q:ℝ)-(h.P (j+1):ℝ)/h.U (j+1)| := by
  let U := (h.U (j+1):ℝ)
  let V := (h.V (j+1):ℝ)
  let Q := (h.Q j:ℝ)
  let p' := p-(q:ℤ)*h.U (j+1)
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hU : 0 < U := Nat.cast_pos.mpr (den_pos hw _)
  have he : (p:ℝ)/(q:ℝ)-(h.P (j+1):ℝ)/U = (p':ℝ)/(q:ℝ)-V/U := by
    rw [h.P_eq,Nat.cast_add,Nat.cast_pow]
    dsimp [p',V,U]
    push_cast
    have hU' : (h.U (j+1):ℝ) ≠ 0 := hU.ne'
    field_simp [hU',hq₀.ne']; ring
  have hR : 1/(4*(q:ℝ)^2) ≤ |(p':ℝ)/(q:ℝ)-reverseGolden| := by
    have H := reverseGolden_bad_approx q hq p'
    rw [show (p':ℝ)/(q:ℝ)-reverseGolden =
      ((p':ℝ)-(q:ℝ)*reverseGolden)/(q:ℝ) by field_simp [hq₀.ne'],
      abs_div,abs_sub_comm,abs_of_pos hq₀]
    exact (show 1/(4*(q:ℝ)^2)=1/(4*(q:ℝ))/(q:ℝ) by field_simp [hq₀.ne']).trans_le
      (div_le_div_of_nonneg_right H hq₀.le)
  have hQ : Q/U ≤ 1/(8*(q:ℝ)^2) := by
    apply (div_le_div_iff₀ hU (by positivity)).2
    have H : 8*(q:ℝ)^2*Q ≤ U := hsize
    linarith only [H]
  have hT := abs_sub ((p':ℝ)/(q:ℝ)-V/U) (reverseGolden-V/U)
  rw [show (p':ℝ)/(q:ℝ)-V/U-(reverseGolden-V/U)=(p':ℝ)/(q:ℝ)-reverseGolden by ring,
    abs_sub_comm reverseGolden] at hT
  rw [he]
  have hE : |V/U-reverseGolden| ≤ Q/U := h.reverse_ratio_errorR j
  have two : 1/(4*(q:ℝ)^2)=2*(1/(8*(q:ℝ)^2)) := by ring
  linarith only [hR,hT,hE,hQ,two]

end ReadyPairs

end KAM.III

namespace KAM.III
open KAM.I

namespace ReadyPairs

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

include h in
theorem U_square_comparisonR (j : ℕ) :
    (h.U j:ℝ) ≤ (h.P j:ℝ)^(0.5:ℝ) ∧ (h.P j:ℝ)^(0.5:ℝ) ≤ 2*h.U j := by
  let P := (h.P j:ℝ)
  let U := (h.U j:ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hlo : U^2 ≤ P := by dsimp [U,P]; exact_mod_cast (h.P_bounds j).1
  have hhi : P ≤ 2*U^2 := by dsimp [U,P]; exact_mod_cast (h.P_bounds j).2
  have hx : (P^(0.5:ℝ))^2=P := by
    rw [← Real.rpow_two,← Real.rpow_mul hP,show (0.5:ℝ)*2=1 by norm_num,Real.rpow_one]
  have hy : 0 ≤ P^(0.5:ℝ) := Real.rpow_nonneg hP _
  constructor
  · nlinarith
  · have H : P ≤ (2*U)^2 := by nlinarith [sq_nonneg U]
    nlinarith

include h in
theorem grid_frequency_errorR (j : ℕ) :
    |(CF.num hw (h.index j):ℝ)/(h.U j:ℝ)-ω| ≤ 2*(h.P j:ℝ)^(-(1.5:ℝ)) := by
  let a := CF.pair hw (h.index j)
  let P := (h.P j:ℝ)
  let U := (h.U j:ℝ)
  have hP : 0 < P := a.Qpos
  have hU : 0 < U := a.qpos
  have hA : |(a.q:ℝ)*ω-a.p| = a.x := by
    have H := congrArg abs a.left
    rwa [abs_mul,a.esign,one_mul,abs_of_pos a.xp] at H
  change |(a.p:ℝ)/U-ω| ≤ _
  rw [show (a.p:ℝ)/U-ω=((a.p:ℝ)-U*ω)/U by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  change |(a.q:ℝ)*ω-a.p|/U ≤ _
  rw [hA]
  have H : a.x ≤ 1/P := by
    exact (le_div_iff₀ hP).2 (by change a.x*(a.Q:ℝ) ≤ 1; simpa only [mul_comm] using a.x_upper.le)
  calc
    _ ≤ (1/P)/U := div_le_div_of_nonneg_right H hU.le
    _ = 1/(U*P) := by ring
    _ ≤ 2*P^(-(1.5:ℝ)) := by
      rw [Real.rpow_neg hP.le,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (mul_pos hU hP) (Real.rpow_pos_of_pos hP _)).2
      rw [one_mul,show P^(1.5:ℝ)=P^(0.5:ℝ)*P by
        rw [← Real.rpow_add_one hP.ne']; norm_num]
      have hu := (h.U_square_comparisonR j).2
      exact (mul_le_mul_of_nonneg_right hu hP.le).trans_eq (by ring)

end ReadyPairs

end KAM.III
