import KAM.II.TransferSeries

/-! The diagonal and its restriction to the principal residue class. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def retain (fine : Bool) (P L : ℕ) (i : ℤ) : Prop :=
  |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (fine = true → (P:ℤ) ∣ i)

instance (fine : Bool) (P L : ℕ) (i : ℤ) : Decidable (retain fine P L i) := by
  unfold retain
  infer_instance

def diagonal (ω : ℝ) (P L : ℕ) (B : Strip.Seq) (fine : Bool) : Strip.Seq :=
  fun i => if retain fine P L i then shiftTerm ω B 0 i else 0

def focus (fine : Bool) (P L : ℕ) (F : Strip.Seq) (M : ℝ) :=
  if fine then projectedMass P L F else M

def spill (fine : Bool) (Q L : ℕ) (M : ℝ) := if fine then ((L:ℝ)/Q) * M else 0

theorem allowance_eq (fine : Bool) :
    allowance fine P Q L F M = focus fine P L F M + spill fine Q L M := by
  cases fine <;> simp [allowance,focus,spill]

theorem zero_shift (L : ℕ) (i : ℤ) :
    mainShift L i 0 ↔ |(i:ℝ)-L| ≤ (L:ℝ)/10 := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [add_zero]
  linarith [Nat.cast_nonneg (α := ℝ) L]

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h
theorem kept (fine : Bool) (s : Finset ℤ) (hs : ∀ i ∈ s, retain fine P L i) :
    ∑ i ∈ s, row ω (tiny L) B i 0 ≤
      front C * (centralScale P Q L)^2 * focus fine P L F M := by
  have hz (i) (hi : i ∈ s) := (zero_shift L i).mpr (hs i hi).1
  cases fine
  · exact h.central_sum s 0 hz false
  have ht (i : ℤ) (hi : i ∈ s) :
      row ω (tiny L) B i 0 ≤ front C * (centralScale P Q L)^2 * pick P L F i := by
    apply (h.central (hz i hi)).trans
    rw [pick,if_pos (show selected P L i from ⟨(hs i hi).1,(hs i hi).2 rfl⟩)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (row_product h.p h.costs i (i+0)) (norm_nonneg _)) (by positivity)).trans_eq ?_
    unfold front
    ring
  apply (Finset.sum_le_sum ht).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((pick_mem P L h.realmem).sum_le_tsum s (fun i _ => pick_nn P L F i))
    (mul_nonneg (front_pos h.hc).le (sq_nonneg _))

theorem diagonal_bound (fine : Bool) :
    Mem (tiny L) (diagonal ω P L B fine) ∧
      size (tiny L) (diagonal ω P L B fine) ≤
        front C*(centralScale P Q L)^2 * focus fine P L F M := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, mass (tiny L) (diagonal ω P L B fine) i ≤
      front C*(centralScale P Q L)^2 * focus fine P L F M := by
    apply le_trans _ (h.kept fine (s.filter (retain fine P L))
      (fun i hi => (Finset.mem_filter.mp hi).2))
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases he : retain fine P L i
    · rw [if_pos he,show mass (tiny L) (diagonal ω P L B fine) i =
        mass (tiny L) (shiftTerm ω B 0) i by rw [mass,mass,diagonal,if_pos he],
        shift_row,sub_zero]
    simp [mass,diagonal,he]
  have hh := summable_of_sum_le (mass_nonneg _ _) hb
  exact ⟨hh,hh.tsum_le_of_sum_le hb⟩

theorem discarded (fine : Bool) (s : Finset ℤ) (hs : ∀ i ∈ s, ¬ retain fine P L i)
    (ht : ∀ i ∈ s, mainShift L i 0) :
    ∑ i ∈ s, row ω (tiny L) B i 0 ≤
      front C * (centralScale P Q L)^2 * spill fine Q L M := by
  cases fine
  · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => hs i hi ⟨(ht i hi).1,by simp⟩)
    simp [he,spill]
  have he (i) (hi : i ∈ s) : otherResidue P d i = d i := by
    rw [otherResidue,if_neg (fun hx => hs i hi ⟨(ht i hi).1,fun _ => hx⟩)]
  have hb (i) (hi : i ∈ s) : row ω (tiny L) B i 0 ≤
      2*Real.exp (4*Real.pi)*(otherResidue P d i * d (i+0) * ‖F i‖) := by
    rw [he i hi]
    exact h.central (ht i hi)
  apply (Finset.sum_le_sum hb).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (nonzero_cost h.p h.q h.l h.costs h.realmem h.res s 0)
    (by positivity : 0 ≤ 2*Real.exp (4*Real.pi))).trans_eq
  have hl := h.l
  have hq := h.q
  simp only [front,centralScale,spill,if_true]
  field_simp

end Frame
end KAM.II.Transfer
