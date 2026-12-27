import KAM.Supplement.NumSingleData
import KAM.Supplement.NumSingleReduction

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.III.Profile.Certificate Set

def modePilotRows : Finset ℤ := (Finset.range 29).image modePilotIndex

theorem modePilotRows_iff (j : ℤ) : j ∈ modePilotRows ↔ (j-1).natAbs ≤ 14 := by
  unfold modePilotRows
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hh := Finset.mem_range.mp hi
    unfold modePilotIndex
    omega
  · intro hj
    refine ⟨(j+13).toNat,Finset.mem_range.mpr (by omega),?_⟩
    unfold modePilotIndex
    omega

theorem modePilot_weight_error {j : ℤ} (hj : j ∈ modePilotRows) :
    0 ≤ w j-(weightLower j:ℝ) ∧ w j-(weightLower j:ℝ) ≤ 1/10^18 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have h := List.all_eq_true.mp modePilotWeight_checks i (by simpa using hi)
  have h' : (weightUpper (modePilotIndex i)-weightLower (modePilotIndex i):ℚ) ≤ 1/10^18 :=
    of_decide_eq_true h
  have hc : ((weightUpper (modePilotIndex i)-weightLower (modePilotIndex i):ℚ):ℝ) ≤
      ((1/10^18:ℚ):ℝ) := Rat.cast_le.mpr h'
  push_cast at hc
  exact ⟨sub_nonneg.mpr (weight_lower_sound _),
    (sub_le_sub_right (weight_upper_sound _) _).trans hc⟩

theorem modePilot_pos : 0 ≤ (modePilot:ℝ) := by norm_num [modePilot]
theorem modePilot_le_one : (modePilot:ℝ) ≤ 1 := by norm_num [modePilot]

theorem modePilot_Bessel_error {n : ℕ} (hn : n ≤ 15) :
    0 ≤ (modePilotValue n:ℝ) ∧
      0 ≤ besselJ n modePilot-(modePilotValue n:ℝ) ∧
      besselJ n modePilot-(modePilotValue n:ℝ) ≤ 1/10^18 := by
  have h := List.all_eq_true.mp modePilotValue_checks n (by simpa using (show n < 16 by omega))
  have h' : 0 ≤ modePilotValue n ∧ modeBesselHigh modePilot n-modePilotValue n ≤ 1/10^18 :=
    of_decide_eq_true h
  have hc : ((modeBesselHigh modePilot n-modePilotValue n:ℚ):ℝ) ≤
      ((1/10^18:ℚ):ℝ) := Rat.cast_le.mpr h'.2
  push_cast at hc
  have hb := modeBesselRounded modePilot_pos (modePilot_le_one.trans (by norm_num)) n
  exact ⟨by exact_mod_cast h'.1,sub_nonneg.mpr hb.1,(sub_le_sub_right hb.2 _).trans hc⟩

theorem modePilot_BesselSmall {n : ℕ} (hn : n ≤ 15) : |(modePilotValue n:ℝ)| ≤ 1 := by
  have h := modePilot_Bessel_error hn
  rw [abs_of_nonneg h.1]
  exact (sub_nonneg.mp h.2.1).trans (modeBessel_head_one modePilot_pos modePilot_le_one n)

theorem modePilot_slope_error {n : ℕ} (hn : n ≤ 14) :
    |modeSlopeRow modePilot n-(modePilotSlope n:ℝ)| ≤ 1/10^18 := by
  cases n with
  | zero =>
    have h := (modePilot_Bessel_error (by omega : 1 ≤ 15)).2
    rw [modeSlopeRow_zero]
    change |(-besselJ 1 modePilot)-((-(modePilotValue 1):ℚ):ℝ)| ≤ _
    rw [Rat.cast_neg,neg_sub_neg,abs_sub_comm,abs_of_nonneg h.1]
    exact h.2
  | succ n =>
    have h₀ := (modePilot_Bessel_error (by omega : n ≤ 15)).2
    have h₂ := (modePilot_Bessel_error (by omega : n+2 ≤ 15)).2
    rw [modeSlopeRow_succ]
    change |(besselJ n modePilot-besselJ (n+2) modePilot)/2 -
      (((modePilotValue n-modePilotValue (n+2))/2:ℚ):ℝ)| ≤ _
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2]

theorem modePilot_slope_small {n : ℕ} (hn : n ≤ 14) : |(modePilotSlope n:ℝ)| ≤ 1 := by
  cases n with
  | zero => simpa [modePilotSlope] using modePilot_BesselSmall (by omega : 1 ≤ 15)
  | succ n =>
    have h₀ := abs_le.mp (modePilot_BesselSmall (by omega : n ≤ 15))
    have h₂ := abs_le.mp (modePilot_BesselSmall (by omega : n+2 ≤ 15))
    change |(((modePilotValue n-modePilotValue (n+2))/2:ℚ):ℝ)| ≤ _
    push_cast
    exact abs_le.mpr ⟨by linarith only [h₀.1,h₂.2],by linarith only [h₀.2,h₂.1]⟩

theorem modePilot_tailEnvelope :
    ((modePilot:ℝ)/2)^14/(14:ℕ).factorial ≤ 1/10^18 := by
  have hc : (((modePilot/2)^14/(Nat.factorial 14:ℕ):ℚ):ℝ) ≤ ((1/10^18:ℚ):ℝ) :=
    Rat.cast_le.mpr modePilotTail_check
  push_cast at hc
  exact hc

theorem modePilot_sum_error (F : ℕ → ℚ) (G : ℕ → ℝ)
    (hclose : ∀ n ≤ 14, |G n-(F n:ℝ)| ≤ 1/10^18)
    (hsmall : ∀ n ≤ 14, |(F n:ℝ)| ≤ 1)
    (htail : ∀ n > 14, |G n| ≤ 1/10^18)
    (hG : Summable (fun j : ℤ => w j*G (j-1).natAbs)) :
    |(∑' j : ℤ, w j*G (j-1).natAbs)-(modePilotSum F:ℝ)| ≤ 1/10^16 := by
  let E : ℝ := 1/10^18
  let f (j : ℤ) := if j ∈ modePilotRows then (weightLower j:ℝ)*(F (j-1).natAbs:ℝ) else 0
  let i (j : ℤ) : ℝ := if j ∈ modePilotRows then 1 else 0
  have hf : Summable f := summable_of_ne_finset_zero (s:=modePilotRows) (fun j hj => if_neg hj)
  have hi : Summable i := summable_of_ne_finset_zero (s:=modePilotRows) (fun j hj => if_neg hj)
  have htotal : (∑' j, i j) ≤ 29 := by
    rw [tsum_eq_sum (s:=modePilotRows) (fun j hj => show i j = 0 from if_neg hj)]
    have he : (∑ j ∈ modePilotRows, i j) = (modePilotRows.card:ℝ) := by
      simp [i]
    rw [he]
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range 29) :
      ((Finset.range 29).image modePilotIndex).card ≤ 29)
  have hsum : (∑' j, f j) = (modePilotSum F:ℝ) := by
    rw [tsum_eq_sum (s:=modePilotRows) (fun j hj => show f j = 0 from if_neg hj)]
    unfold modePilotSum
    rw [modeTally_eq,Rat.cast_sum]
    unfold modePilotRows
    rw [Finset.sum_image (fun a _ b _ hab => by unfold modePilotIndex at hab; omega)]
    apply Finset.sum_congr rfl
    intro j hj
    have hm : modePilotIndex j ∈ modePilotRows := Finset.mem_image_of_mem _ hj
    simp [f,hm]
  have hterm (j : ℤ) : |w j*G (j-1).natAbs-f j| ≤ (w j+i j)*E := by
    by_cases hj : j ∈ modePilotRows
    · have hn := (modePilotRows_iff j).mp hj
      have hw := modePilot_weight_error hj
      simp only [f,i,if_pos hj]
      rw [show w j*G (j-1).natAbs-(weightLower j:ℝ)*(F (j-1).natAbs:ℝ) =
        w j*(G (j-1).natAbs-(F (j-1).natAbs:ℝ))+
          (w j-(weightLower j:ℝ))*(F (j-1).natAbs:ℝ) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (weight_nonneg _),abs_of_nonneg hw.1,add_mul,one_mul]
      have hv := mul_le_mul_of_nonneg_left (hclose _ hn) (weight_nonneg j)
      have hu := mul_le_mul hw.2 (hsmall _ hn) (abs_nonneg _) (by positivity : (0:ℝ) ≤ 1/10^18)
      exact add_le_add hv (hu.trans_eq (mul_one _))
    · have hn : 14 < (j-1).natAbs := lt_of_not_ge (fun hn => hj ((modePilotRows_iff j).mpr hn))
      simp only [f,i,if_neg hj,sub_zero,add_zero,abs_mul,abs_of_nonneg (weight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (htail _ hn) (weight_nonneg j)
  have he := modeFiniteError hG hf (weight_summable.add hi) hterm
  rw [hsum,Summable.tsum_add weight_summable hi] at he
  change |_ - _| ≤ (mass+∑' j, i j)*E at he
  refine he.trans ?_
  have hsum' : mass+(∑' j, i j) ≤ 41 := by linarith only [htotal,mass_lt_1137]
  exact (mul_le_mul_of_nonneg_right hsum' (by positivity)).trans (by norm_num [E])

theorem modePilot_value_error :
    |harmonicScore 0 modePilot-(modePilotSum modePilotValue:ℝ)| ≤ 1/10^16 := by
  unfold harmonicScore
  simp_rw [modeHarmonicTerm_value]
  apply modePilot_sum_error modePilotValue (fun n => besselJ n modePilot)
  · intro n hn
    have he := (modePilot_Bessel_error (by omega : n ≤ 15)).2
    exact (abs_of_nonneg he.1).trans_le he.2
  · intro n hn
    exact modePilot_BesselSmall (by omega : n ≤ 15)
  · intro n hn
    have h := modeBessel_head modePilot_pos (modePilot_le_one.trans (by norm_num)) n
    rw [abs_of_nonneg h.1]
    have htail := modeBesselEnvelope_mono modePilot_pos (modePilot_le_one.trans (by norm_num)) hn.le
    exact h.2.trans (htail.trans modePilot_tailEnvelope)
  · apply weight_summable.of_nonneg_of_le
    · exact fun j => mul_nonneg (weight_nonneg _) (modeBessel_head modePilot_pos
        (modePilot_le_one.trans (by norm_num)) _).1
    · intro j
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (modeBessel_head_one modePilot_pos modePilot_le_one _) (weight_nonneg j)

theorem modePilot_derivative_error :
    |harmonicScore 1 modePilot-(modePilotSum modePilotSlope:ℝ)| ≤ 1/10^16 := by
  have hs := Summable.of_norm_bounded weight_summable (fun j => harmonicScoreTerm_norm 1 j modePilot)
  simp_rw [modeHarmonicTerm_slope] at hs
  unfold harmonicScore
  simp_rw [modeHarmonicTerm_slope]
  exact modePilot_sum_error _ _ (fun _ => modePilot_slope_error) (fun _ => modePilot_slope_small)
    (fun n hn => (modeSlopeRow_tail modePilot_pos (modePilot_le_one.trans (by norm_num)) 14 n hn).trans
      modePilot_tailEnvelope) hs

theorem single_mode_interval : (7.2149766763653:ℝ) < Zd 1 ∧ Zd 1 < 7.2149766763654 := by
  have hv := abs_le.mp modePilot_value_error
  have hlo : ((7214976676365344/10^15:ℚ):ℝ) ≤ (modePilotSum modePilotValue:ℝ) :=
    Rat.cast_le.mpr modePilotSumValue_checks.1
  have hhi : (modePilotSum modePilotValue:ℝ) ≤ ((7214976676365345/10^15:ℚ):ℝ) :=
    Rat.cast_le.mpr modePilotSumValue_checks.2
  norm_num at hlo hhi
  have hder : |harmonicScore 1 modePilot| ≤ 2/10^9 := by
    have hd : ((|modePilotSum modePilotSlope|:ℚ):ℝ) ≤ ((1/10^9:ℚ):ℝ) :=
      Rat.cast_le.mpr modePilotSumSlope_checks
    push_cast at hd
    have he := abs_sub_abs_le_abs_sub (harmonicScore 1 modePilot) (modePilotSum modePilotSlope:ℝ)
    linarith only [hd,he,modePilot_derivative_error]
  have hz₀ : (modePilot:ℝ) ∈ Icc 0 1 := ⟨modePilot_pos,modePilot_le_one⟩
  have hl : harmonicScore 0 modePilot ≤ Zd 1 :=
    (harmonicScore_zero _ hz₀.1 hz₀.2).le.trans (B_le_Zd (degree_cosinePhase _) 1)
  have hd2 : (harmonicScore 1 modePilot)^2 ≤ (2/10^9:ℝ)^2 := by
    rw [← sq_abs (harmonicScore 1 modePilot)]
    exact pow_le_pow_left₀ (abs_nonneg _) hder 2
  constructor
  · norm_num at hv ⊢
    linarith only [hlo,hv.1,hl]
  · have hu : Zd 1 ≤ 721497667636535/10^14 := by
      rw [Zd_one_eq_iSup_cosine]
      apply ciSup_le
      intro z
      rw [← harmonicScore_zero _ z.property.1 z.property.2]
      have ht := modeHarmonicScore_tangent hz₀ z.property
      norm_num at ht hv hd2 ⊢
      linarith only [ht,hv.2,hhi,hd2]
    linarith only [hu]

end KAM.Supplement
