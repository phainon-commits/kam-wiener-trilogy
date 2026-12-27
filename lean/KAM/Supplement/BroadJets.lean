import KAM.Supplement.BroadSlope
import KAM.Supplement.PastBandRecords
import KAM.III.SharpJets
import KAM.III.SharpWidth
import KAM.III.SharpTotal
import KAM.III.SharpPacket
import KAM.III.SharpSource
import KAM.III.SharpWave
import KAM.III.SharpSpare
import KAM.III.SharpRetain

/-! Second and third jets, source mass and off-profile tails for arbitrary histories. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem wide_recordR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hL : L ≤ h.Q j) {d : ℕ} {e : ℝ} (hd : d ≤ 4)
    (hb : ∀ S : ℝ, Bands.BudgetR (h.P j) S d e) :
    Mem (wide L) (Slow.jet d (axis ω r 0 f)) ∧
      size (wide L) (Slow.jet d (axis ω r 0 f)) ≤ Bands.D d*(h.P j:ℝ)^e := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ L) :=
    Bands.all_prefixR h j (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hL)) (hb _)
  have hh := wide_prefix h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [he,← mul_assoc (512^d * Slow.cost r)] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_of_le_one_right (mul_nonneg (Bands.D_pos d).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ((norm_exposure h f).trans ht))⟩

theorem wide_thirdR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f) (hL : L ≤ h.Q j) :
    Mem (wide L) (second (D (axis ω r 0 f))) ∧
      size (wide L) (second (D (axis ω r 0 f))) ≤ Bands.D 3*(h.P j:ℝ)^(1.43:ℝ) := by
  rw [← jet_three]
  exact wide_recordR (e := 1.43) h reg hf ht he hL (by decide : 3 ≤ 4)
    (fun _ => by rw [show ((3:ℕ):ℝ) = 3 by norm_num]; exact Bands.third_budgetR)

theorem wide_secondR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f) (hL : L ≤ h.Q j) :
    Mem (wide L) (D (D (axis ω r 0 f))) ∧
      size (wide L) (D (D (axis ω r 0 f))) ≤ Bands.D 2*(h.P j:ℝ)^(0.495:ℝ) := by
  rw [← jet_two]
  exact wide_recordR (e := 0.495) h reg hf ht he hL (by decide : 2 ≤ 4)
    (fun _ => by rw [show ((2:ℕ):ℝ) = 2 by norm_num]; exact Bands.curvature_budgetR)

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem narrow_slopeR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L) :
    size 0 (D (axis ω r 0 f)) ≤ widthCost P (exposure h f)/4 := by
  obtain ⟨ha,hb⟩ := wide_slopeR h reg hf ht he hp hP hN
  have h₁ := Bands.D_pos 1
  have hc := (ha.restrict (by unfold wide; positivity : 0 ≤ wide L)).2.trans hb
  apply hc.trans
  have hd := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp : 1 ≤ (P:ℝ))
    (by norm_num : (-0.01:ℝ) ≤ -0.0005)
  unfold debt widthCost spanFactor
  linarith only [mul_le_mul_of_nonneg_left hd h₁.le,exposure_nn h f,
    Real.rpow_nonneg (Nat.cast_nonneg P) (-0.0005:ℝ)]

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem wide_small_totalR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hL : L ≤ h.Q j)
    {R : ℝ} (hR : (h.P j:ℝ)^(0.9:ℝ) ≤ R) :
    Total (thin L) R (price (h.P j) (exposure h f)) (D (axis ω r 0 f)) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hr : 0 < R := (Real.rpow_pos_of_pos hp' _).trans_le hR
  have hm : 0 < h.P j := ReadyPairs.den_pos hw _
  have hw : thin L ≤ wide L := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ha,ha'⟩ := wide_slopeR h reg hf ht he hm hP hN
  obtain ⟨hb,hb'⟩ := wide_thirdR h reg hf ht he hL
  obtain ⟨ha₀,ha₁⟩ := ha.restrict hw
  obtain ⟨hb₀,hb₁⟩ := hb.restrict hw
  have h₁ := Bands.D_pos 1
  have h₃ := Bands.D_pos 3
  have hscale : p^(1.43:ℝ) ≤ R^2*debt (h.P j) (exposure h f) := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hR 2)
      (le_add_of_nonneg_left (exposure_nn h f)) (Real.rpow_nonneg hp'.le (-0.01)) (sq_nonneg R))
    change p^(1.43:ℝ) ≤ (p^(0.9:ℝ))^2*p^(-0.01:ℝ)
    rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hb₂ : 2/R^2*size (thin L) (second (D (axis ω r 0 f))) ≤
      2*Bands.D 3*debt (h.P j) (exposure h f) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hb₁.trans (hb'.trans (mul_le_mul_of_nonneg_left
      hscale h₃.le))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  apply (from_second ha₀ hb₀ R).mono
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha₁.trans ha') (by norm_num : (0:ℝ) ≤ 2)) hb₂).trans ?_
  unfold price pay
  linarith only [debt_pos hm (exposure_nn h f)]

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem exact_packetR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hl : 0 < L) (hL : L ≤ h.Q j) :
    let F := carrier (L:ℤ) (axis ω r 0 f)
    ResidueBound (h.P j) F (rowBudget (h.P j) L) ∧
      projectedMass (h.P j) L F ≤ rowBudget (h.P j) L := by
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hv := shrink_solution hu (by positivity : 0 ≤ (1/32:ℝ)/L)
  have hd := wide_secondR h reg hf ht he hL
  obtain ⟨hd₁,hd₂⟩ := hd.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hres := residue_of_solution (n := L) (p := h.P j) (ReadyPairs.den_pos hw _) hv
    (Jet.unpack_real _ _).2 hd₁ (hd₂.trans hd.2)
  exact ⟨hres,SparsePairs.projected_residue (mem_carrier hv.mem le_rfl _) hres⟩

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem sharp_sourceR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hL : L ≤ h.Q j)
    (hs : price (h.P j) (exposure h f) ≤ 1/40) :
    SmallTail (h.P j) L (source L (axis ω r 0 f)) (price (h.P j) (exposure h f)) := by
  have hl : 0 < L := Nat.zero_lt_of_lt hN
  have hl' : 0 < (L:ℝ) := by positivity
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hv : thin L < (1/32:ℝ)/L := div_lt_div_of_pos_right (by norm_num) hl'
  have hx : 0 ≤ thin L := by unfold thin; positivity
  have hw : thin L * L ≤ 1 := by unfold thin; rw [div_mul_cancel₀ _ hl'.ne']; norm_num
  have hd := wide_small_totalR h reg hf ht he hP hN hL le_rfl
  have hh := source_tail hx hv hu.mem hu.deriv (Jet.unpack_real _ _).2 hl hw hd hs
    (Real.rpow_pos_of_pos hp' _)
  intro i hi
  apply ((hh i).2 hi).trans
  rw [mul_assoc sourceCost]
  exact mul_le_mul_of_nonneg_left ((smaller_square hp).trans
    (mul_le_mul_of_nonneg_left (decay_le_price _ (exposure_nn h f)) (sq_nonneg _)))
    sourceCost_pos.le

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem actual_waveR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hl : 0 < L) (i : ℤ) :
    mass (wide L) (carrier (L:ℤ) (axis ω r 0 f)) i ≤ ceiling := by
  have hu := shrink_solution (finite_prefix reg hw h.data.out hl hf he).1
    (show wide L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact carrier_mass hu (Jet.unpack_real _ _).2 (by unfold wide; positivity) hl (wide_height L) i

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem outer_massR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L)
    (i : ℤ) (hi : widthCost P (exposure h f)*L ≤ |(i:ℝ)-L|) :
    mass (2*tiny L) (carrier (L:ℤ) (axis ω r 0 f)) i ≤ spare*(P:ℝ)^(-0.0045:ℝ) := by
  have hl := Nat.zero_lt_of_lt hN
  have hρ : 0 < (1/32:ℝ)/L := by positivity
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have ha := narrow_slopeR h reg hf ht he hp hP hN
  have hb := wide_roughR h reg hf he (by decide : 2 ≤ 4) (by norm_num : (0:ℝ) ≤ 0.99) (by norm_num)
  obtain ⟨hc,hc'⟩ := hb.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hδ := width_pos hp (exposure_nn h f)
  have hd := Bands.D_pos 2
  have he' := (hc'.trans hb.2).trans (mul_le_of_le_one_right (by positivity) ht)
  have hv := outside_row hl hδ hρ hu.mem hu.deriv (Jet.unpack_real _ _).2 ha hc he' i hi
  rw [spare,mul_assoc]
  exact geometric_mass (actual_waveR h reg hf he hl i) (by positivity)
    (hv.trans (outer_power hp (exposure_nn h f) (hP.trans hN)))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem retain_sumR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L) (hm : PrefixMajorant ω L M r)
    {G : ℝ} (hg : Retain ω L (carrier (L:ℤ) (axis ω r 0 f)) (widthCost P (exposure h f)) G) :
    Bound (fun _ => 1) (flat ω (carrier (L:ℤ) (axis ω r 0 f)))
      (G/(4*Real.pi^2*(L:ℝ)^(-r))+M^2*decayFactor*(spare*(P:ℝ)^(-0.0045:ℝ))) := by
  classical
  intro s
  have hl := Nat.zero_lt_of_lt hN
  let p := InBand L (widthCost P (exposure h f))
  let F := carrier (L:ℤ) (axis ω r 0 f)
  simp only [one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  apply add_le_add
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm,Finset.mul_sum]
    exact hg _ (fun _ hi => (Finset.mem_filter.mp hi).2)
  have := spare_pos
  apply damped_mass hl hm _ (by positivity)
  intro i hi
  exact outer_massR h reg hf ht he hp hP hN i
    (le_of_not_ge (Finset.mem_filter.mp hi).2)

end KAM.III.Sharp
