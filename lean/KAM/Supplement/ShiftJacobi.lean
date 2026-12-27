import KAM.Supplement.ShiftPullback
import KAM.III.SharpDamp
import KAM.III.SharpScaleQ

/-! Quantitative control of the actual Jacobi derivative of a composed source. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer KAM.III KAM.III.Profile
open Wiener (X proj)
open scoped ComplexConjugate

theorem shift_composed_column {ω C J : ℝ} {f H : X} {S : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω) (hS : 0 < S)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hfp : proj S f=f) (hH : proj S H=H)
    (hc : SingleCost ω ((1/512:ℝ)/S) J) :
    let u := axis ω r 0 f
    let F := Jet.unpack r H
    let R := compose F u
    let w := Sharp.wide S
    let M := size (2/S) F
    Mem w R ∧ SupBound w M R ∧ Mem 0 (flat ω R) ∧
      size 0 (Jet.unpack 0 (column ω r 0 f H)-flat ω R) ≤ 1960*J^2*M*size w (D u) := by
  let w := Sharp.wide S
  let σ := (1/512:ℝ)/S
  let u := axis ω r 0 f
  let F := Jet.unpack r H
  let R := compose F u
  have hS₀ : 0 < (S:ℝ) := Nat.cast_pos.mpr hS
  have hS₁ : 1 ≤ (S:ℝ) := Nat.one_le_cast.mpr hS
  have hw₀ : 0 < w := by unfold w Sharp.wide; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hsep : 2*σ < w := by
    unfold σ w Sharp.wide
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hS₀
  have hw₁ : w ≤ 1 := (div_le_iff₀ hS₀).mpr (by linarith)
  have h32 : w ≤ (1/32:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have h64 : w ≤ (1/64:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have hheight : 2*w ≤ 1/(S:ℝ) := by
    unfold w Sharp.wide
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have hu := (finite_prefix reg hw le_rfl hS hf hfp).1
  have hu' := shrink_solution hu h32
  have hu64 := shrink_solution hu (div_le_div_of_nonneg_right (by norm_num : (1/64:ℝ) ≤ 1/32) hS₀.le)
  have hR := source_sup hu' (Jet.unpack_real _ _).2 hw₀ hheight hS₀ (force_of_proj r hH)
  obtain ⟨b,hb,_,hbInv,hbZero,_⟩ := slope_reciprocal_small ω (hw₀.le.trans h64) hu64.deriv hu64.small
  obtain ⟨c,hcM,hcS,hcInv,hcZero,hcGap⟩ := slope_reciprocal_small ω hw₀.le hu'.deriv hu'.small
  have hEq := Sharp.same_inverse hu'.deriv hw₀.le (hb.restrict h64).1 hcM hbInv hcInv
  have hh := flat_error reg hσ hsep hw₁ hc hR.1 hR.2 hu'.deriv hu'.small hcM hcS hcZero hcGap
  have hId := column_jacobi reg hw le_rfl hS hf hfp hH hb hbInv hbZero
  have hFlat := flat_strip reg hσ hsep hw₁ hc hR.1 hR.2
  refine ⟨hR.1,hR.2,(hFlat.1.restrict (by linarith)).1,?_⟩
  rw [hId,hEq]
  exact ((hh.1.restrict (by linarith : 0 ≤ w-σ-σ)).2.trans hh.2)

theorem shift_geometric_coeff {S : ℕ} (hS : 0 < S) {F : Strip.Seq} {B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : Mem (Sharp.wide S) F) (hSup : SupBound (Sharp.wide S) B F)
    (hErr : ∀ i, ‖F i‖ ≤ E) (i : ℤ) : Strip.mass (2*tiny S) F i ≤ Real.sqrt (2*B*E) := by
  have hw : 0 < Sharp.wide S := by unfold Sharp.wide; positivity
  have hParseval := parseval hw hF hSup
  have hrow := (hParseval.1.le_tsum i (fun k _ => sq_nonneg _)).trans hParseval.2
  have hwgt : 2*tiny S+2*tiny S ≤ Sharp.wide S := by
    unfold tiny Sharp.wide
    rw [← add_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg S)
  have hb : Strip.mass (Sharp.wide S) F i ≤ 2*B := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hrow,sq_nonneg B]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),Strip.mass,mul_pow,sq (weight _ _),← weight_split]
  have hh := mul_le_mul_of_nonneg_right (weight_mono hwgt i) (sq_nonneg ‖F i‖)
  refine hh.trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul hb (hErr i) (norm_nonneg _) (by positivity)

def shiftDampConstant : ℝ := Sharp.peakFactor*Sharp.decayFactor

theorem shift_flat_residual {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {S : ℕ} (hS : 0 < S) (hSQ : S ≤ h.Q j) {F : Strip.Seq} {B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : Mem (Sharp.wide S) F) (hSup : SupBound (Sharp.wide S) B F)
    (hErr : ∀ i, ‖F i‖ ≤ E) :
    Mem 0 (flat ω F) ∧ size 0 (flat ω F) ≤ shiftDampConstant*(h.Q j:ℝ)^2*Real.sqrt (2*B*E) := by
  obtain ⟨m,_,hp,hm⟩ := Sharp.early_prefix h j hS hSQ
  have hh (V : Finset ℤ) : ∑ i ∈ V, ‖flat ω F i‖ ≤ m^2*Sharp.decayFactor*Real.sqrt (2*B*E) :=
    Sharp.damped_mass hS hp V (Real.sqrt_nonneg _) (fun i _ => shift_geometric_coeff hS hB hE hF hSup hErr i)
  have hN := summable_of_sum_le (fun i => norm_nonneg (flat ω F i)) hh
  have hF₀ : Mem 0 (flat ω F) := by
    unfold Mem Strip.mass
    simpa only [weight_real,one_mul] using hN
  refine ⟨hF₀,?_⟩
  unfold size Strip.mass
  simp only [weight_real,one_mul]
  calc
    _ ≤ m^2*Sharp.decayFactor*Real.sqrt (2*B*E) := hN.tsum_le_of_sum_le hh
    _ ≤ shiftDampConstant*(h.Q j:ℝ)^2*Real.sqrt (2*B*E) := by
      unfold shiftDampConstant
      nlinarith only [mul_le_mul_of_nonneg_right hm
        (mul_nonneg Sharp.decayFactor_pos.le (Real.sqrt_nonneg (2*B*E)))]

theorem shift_flat_sub (ω : ℝ) (f g : Strip.Seq) : flat ω (f-g)=flat ω f-flat ω g := by
  simp [flat,inverse,solvePlus,solveMinus,sub_eq_add_neg,add_comm]

end KAM.Supplement
