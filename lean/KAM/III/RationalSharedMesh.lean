import KAM.III.RationalScaledClip

noncomputable section
namespace KAM.III
open Classical MeasureTheory Set Finset

def rationalMeshCount (F : ℝ) : ℕ := ⌊F⌋₊+1

def rationalMeshNode (F : ℝ) (k : ℕ) : ℝ := (k:ℝ)/rationalMeshCount F

theorem rational_mesh_length {F : ℝ} (hF : 0 < F) (k : ℕ) :
    rationalMeshNode F (k+1)-rationalMeshNode F k ≤ 1/F := by
  have hN : 0 < (rationalMeshCount F:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have H : F ≤ (rationalMeshCount F:ℝ) := by
    simpa only [rationalMeshCount,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one F).le
  have H₀ : rationalMeshNode F (k+1)-rationalMeshNode F k=1/(rationalMeshCount F:ℝ) := by
    simp only [rationalMeshNode,Nat.cast_add,Nat.cast_one]
    ring
  rw [H₀]
  exact one_div_le_one_div_of_le hF H

theorem rational_integral_mesh {F : ℝ} (K : ℝ → ℂ) (hK : Cells.Field K) :
    (∫ z in (0:ℝ)..1, K z) =
      ∑ k ∈ range (rationalMeshCount F),
        ∫ z in rationalMeshNode F k..rationalMeshNode F (k+1), K z := by
  have hN : 0 < (rationalMeshCount F:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h₀ : rationalMeshNode F 0=0 := by simp [rationalMeshNode]
  have h₁ : rationalMeshNode F (rationalMeshCount F)=1 := div_self hN.ne'
  rw [← h₀,← h₁]
  exact (intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hK.integrate _ _)).symm

theorem rational_scaled_clip_sub {U : ℕ} (I : Cells.Arc U) (s : ℝ)
    (hU : 0 < (U:ℝ)) (F : ℝ → ℂ) {l r : ℝ} (hlr : l ≤ r) :
    let a := max l ((U:ℝ)*I.lo s)
    let b := max a (min r ((U:ℝ)*I.hi s))
    (∫ z in l..r, if z/(U:ℝ)∈I.overlap s then ((U:ℝ):ℂ)⁻¹*F z else 0) =
      ((U:ℝ):ℂ)⁻¹ * (∫ z in a..b, F z) := by
  let E := Ioc ((U:ℝ)*I.lo s) ((U:ℝ)*I.hi s)
  let a := max l ((U:ℝ)*I.lo s)
  let c := min r ((U:ℝ)*I.hi s)
  let b := max a c
  change _ = ((U:ℝ):ℂ)⁻¹ * (∫ z in a..b, F z)
  have hE : Ioc l r ∩ E = Ioc a b := by
    rw [show E=Ioc ((U:ℝ)*I.lo s) ((U:ℝ)*I.hi s) from rfl,Set.Ioc_inter_Ioc]
    change Ioc a c=Ioc a b
    rcases le_total a c with h|h
    · rw [show b=c from max_eq_right h]
    · rw [show b=a from max_eq_left h,Set.Ioc_eq_empty (not_lt.mpr h),Set.Ioc_self]
  rw [show (fun z : ℝ => if z/(U:ℝ)∈I.overlap s then ((U:ℝ):ℂ)⁻¹*F z else 0) =
    E.indicator (fun z => ((U:ℝ):ℂ)⁻¹*F z) from by
      funext z
      rw [rational_scale_overlap I s hU]
      rfl]
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hlr,
    setIntegral_indicator measurableSet_Ioc,hE,intervalIntegral.integral_of_le (le_max_left ..)]

end KAM.III
