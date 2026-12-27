import KAM.Supplement.BandInverse
import KAM.Supplement.BandStrip

/-! Multiplication by the low physical slope or its reciprocal on the
retained lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_keep_mem {ρ : ℝ} {a : Strip.Seq} (ha : Mem ρ a) (P : ℕ) :
    Mem ρ (Lattice.keep P a) ∧ size ρ (Lattice.keep P a) ≤ size ρ a := by
  have ht := ha.bound (C := 1) (σ := ρ) (g := Lattice.keep P a) (fun i => ?_)
  · exact ⟨ht.1,by simpa only [one_mul] using ht.2⟩
  · by_cases hi : i ∈ Lattice.multiples P
    · rw [mass,Lattice.keep,Set.indicator_of_mem hi,one_mul]; rfl
    · rw [mass,Lattice.keep,Set.indicator_of_notMem hi,norm_zero,mul_zero,one_mul]
      exact mass_nonneg _ _ _

theorem band_keep_product (P : ℕ) (a z : Strip.Seq)
    (hz : ∀ i : ℤ, ¬(P:ℤ) ∣ i → z i = 0) :
    Lattice.keep P (conv a z) = conv (Lattice.keep P a) z := by
  funext i
  by_cases hi : (P:ℤ) ∣ i
  · rw [Lattice.keep,Set.indicator_of_mem (show i ∈ Lattice.multiples P from hi)]
    unfold conv
    apply tsum_congr
    intro j
    by_cases hj : (P:ℤ) ∣ j
    · rw [Lattice.keep,Set.indicator_of_mem (show j ∈ Lattice.multiples P from hj)]
    · have hj' : ¬(P:ℤ) ∣ i-j := fun h => hj (by simpa only [sub_sub_cancel] using dvd_sub hi h)
      rw [hz _ hj',mul_zero,mul_zero]
  · rw [Lattice.keep,Set.indicator_of_notMem (show i ∉ Lattice.multiples P from hi)]
    unfold conv
    symm
    have he (j : ℤ) : Lattice.keep P a j*z (i-j)=0 := by
      by_cases hj : (P:ℤ) ∣ j
      · have hj' : ¬(P:ℤ) ∣ i-j := fun h => hi (by simpa only [sub_add_cancel] using dvd_add h hj)
        rw [hz _ hj',mul_zero]
      · rw [Lattice.keep,Set.indicator_of_notMem (show j ∉ Lattice.multiples P from hj),zero_mul]
    simp only [he,tsum_zero]

theorem band_keep_constant_tail {P : ℕ} (hP : 0 < P) {ρ ρ' : ℝ} {b : Strip.Seq}
    (hb : Mem ρ b) (hρ : ρ' ≤ ρ) :
    Mem ρ' (Lattice.keep P b-(b 0) • unit) ∧ size ρ' (Lattice.keep P b-(b 0) • unit) ≤
      Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b := by
  -- Only the first row `P` is on the boundary of the cutoff. Use the exact
  -- pointwise threshold rather than excluding that row.
  apply hb.bound
  intro i
  by_cases hi : i = 0
  · subst i
    simp [Lattice.keep,Lattice.multiples,Set.indicator,unit_at_zero,mass]
    positivity
  by_cases hdiv : (P:ℤ) ∣ i
  · have hsize : (P:ℝ) ≤ |(i:ℝ)| := by
      obtain ⟨n,rfl⟩ := hdiv
      have hn : n ≠ 0 := by rintro rfl; simp at hi
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_right (Nat.cast_pos.mpr hP).le
        (show (1:ℝ) ≤ |(n:ℝ)| by exact_mod_cast Int.one_le_abs hn)
    have hval : (Lattice.keep P b-(b 0) • unit) i = b i := by
      simp [Lattice.keep,Lattice.multiples,Set.indicator,hdiv,hi,unit,spike]
    rw [mass,hval,mass,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [weight,weight,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sub_nonneg.mpr hρ))
      (sub_nonneg.mpr hsize)]
  · have hval : (Lattice.keep P b-(b 0) • unit) i = 0 := by
      simp [Lattice.keep,Lattice.multiples,Set.indicator,hdiv,hi,unit,spike]
    rw [mass,hval,norm_zero,mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _ _)

theorem band_keep_product_error {P : ℕ} (hP : 0 < P) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ')
    (hρ' : ρ' ≤ ρ) {b z : Strip.Seq} (hb : Mem ρ b) (hz : Mem ρ' z)
    (hzs : ∀ i : ℤ, ¬(P:ℤ) ∣ i → z i=0) :
    let Y := Lattice.keep P (conv b z)-(b 0) • z
    Mem ρ' Y ∧ size ρ' Y ≤ Real.exp (-2*Real.pi*(ρ-ρ')*P)*size ρ b*size ρ' z := by
  have hb' := band_keep_mem (hb.restrict hρ').1 P
  have ht := band_keep_constant_tail hP hb hρ'
  have he : Lattice.keep P (conv b z)-(b 0) • z = conv (Lattice.keep P b-(b 0) • unit) z := by
    rw [band_keep_product P b z hzs,hb'.1.sub_conv ((unit_mem _).scale _).1 hz hρ]
    congr 1
    funext i
    simp only [conv,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]
    rw [show (∑' j : ℤ, unit j * z (i-j)) = z i from congrFun (unit_conv z) i]
  rw [he]
  have hh := ht.1.product hz hρ
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right ht.2 (size_nonneg _ _))⟩

end KAM.Supplement
