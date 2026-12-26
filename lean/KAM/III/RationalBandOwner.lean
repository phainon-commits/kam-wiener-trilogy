import KAM.III.RationalRegularBand

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial

def rationalBlockOwner (P : ℕ) (n : ℤ) : ℕ := n.toNat/Cells.width P

theorem rational_owner_spec {P U : ℕ} {n : ℤ} (hp : 1 ≤ (P:ℝ))
    (hn : n∈Cells.cells U) :
    rationalBlockOwner P n ∈ Cells.blocks P U ∧ n∈Cells.portion P U (rationalBlockOwner P n) := by
  obtain ⟨hn₀,hn₁⟩ := Finset.mem_Ico.mp hn
  let b := rationalBlockOwner P n
  have hl := Nat.div_mul_le_self n.toNat (Cells.width P)
  have hu := Nat.lt_mul_div_succ n.toNat (Cells.width_pos hp)
  rw [Nat.mul_comm] at hu
  have hb := Nat.div_le_div_right (c:=Cells.width P) (show n.toNat ≤ U by omega)
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le hb),Finset.mem_Ico.mpr ?_⟩
  unfold Cells.stop rationalBlockOwner
  omega

theorem rational_portion_Icc (P U b : ℕ) :
    Cells.portion P U b=Finset.Icc (Cells.stop P U b:ℤ) ((Cells.stop P U (b+1):ℤ)-1) := by
  ext n
  simp only [Cells.portion,Finset.mem_Ico,Finset.mem_Icc]
  omega

set_option maxHeartbeats 600000 in
theorem rational_band_owner_const {P U : ℕ} {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {r : ℤ} (hp : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (part : RationalBandPartition p B t Q (rationalPlanCuts P U p) (fun i : ℤ => (i:ℝ)/U) 0 r)
    (hr : r < U)
    {q : ℚ×ℕ} (hq : q∈part.parts) {n : ℤ} (hn : n∈Finset.Icc (part.lo q) (part.hi q)) :
    rationalBlockOwner P n=rationalBlockOwner P (part.lo q) := by
  obtain ⟨hl,hm,hR⟩ := part.ends q hq
  have hN := Finset.mem_Icc.mp hn
  have hN₀ : n∈Cells.cells U := Finset.mem_Ico.mpr ⟨hl.trans hN.1,hN.2.trans_lt (hR.trans_lt hr)⟩
  have hL₀ : part.lo q∈Cells.cells U := Finset.mem_Ico.mpr ⟨hl,hm.trans_lt (hR.trans_lt hr)⟩
  have hA := rational_owner_spec hp hN₀
  have hB := rational_owner_spec hp hL₀
  refine rational_plan_block_const hU hA.2 hB.2 hA.1 hB.1 ?_
  have H := div_le_div_of_nonneg_right (Int.cast_le.mpr hN.1) hU.le
  intro x hx hx'
  rw [min_eq_right H,max_eq_left H] at hx
  exact (part.band q hq x ⟨hx.1,hx.2.trans
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hN.2) hU.le)⟩).2 (mem_union_right _ hx')

end KAM.III
