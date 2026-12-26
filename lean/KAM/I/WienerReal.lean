import KAM.I.WienerProject

/-! The norm-one projection to real, zero-mean coefficients commutes
with every symmetric Fourier cutoff. -/
open scoped ComplexConjugate
noncomputable section
namespace KAM.I.Wiener

def symmRow (a : L1) (k : ℤ) : ℂ := if k = 0 then 0 else (a k + conj (a (-k))) / 2

theorem symm_majorant (a : L1) (k : ℤ) :
    ‖symmRow a k‖ ≤ (‖a k‖ + ‖a (-k)‖) * (1/2:ℝ) := by
  by_cases h : k = 0
  · simp only [symmRow,if_pos h,norm_zero]
    positivity
  rw [symmRow, if_neg h,norm_div,Complex.norm_ofNat,mul_one_div]
  exact div_le_div_of_nonneg_right (by simpa using norm_add_le (a k) (conj (a (-k))))
    (by norm_num)

theorem symm_bound (a : L1) :
    Summable (fun i => ‖symmRow a i‖) ∧ (∑' i, ‖symmRow a i‖) ≤ ‖a‖ := by
  have h := summable a
  have h' : Summable (fun i => ‖a (-i)‖) := (Equiv.neg ℤ).summable_iff.mpr h
  have hh := (h.add h').mul_right (1/2:ℝ)
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (symm_majorant a) hh
  refine ⟨hs,(hs.tsum_le_tsum (symm_majorant a) hh).trans_eq ?_⟩
  rw [tsum_mul_right,h.tsum_add h',show (∑' i, ‖a (-i)‖) = ∑' i, ‖a i‖ from
    (Equiv.neg ℤ).tsum_eq (fun i => ‖a i‖),norm_eq]
  ring

def symmSeq (a : L1) : L1 := ⟨symmRow a,by apply memℓp_gen; simpa using (symm_bound a).1⟩

theorem symm_mem (a : L1) : symmSeq a ∈ X := by
  change symmRow a 0 = 0 ∧ ∀ i, symmRow a (-i) = conj (symmRow a i)
  refine ⟨by simp [symmRow],?_⟩
  intro i
  by_cases h : i = 0
  · simp [h,symmRow]
  simp [symmRow,h,add_comm,map_ofNat]

def symmLinear : L1 →ₗ[ℝ] X where
  toFun a := ⟨symmSeq a,symm_mem a⟩
  map_add' a b := by
    apply Subtype.ext
    apply lp.ext
    funext k
    change symmRow (a+b) k = symmRow a k + symmRow b k
    simp only [symmRow,lp.coeFn_add,Pi.add_apply,map_add]
    split <;> ring
  map_smul' c a := by
    apply Subtype.ext
    apply lp.ext
    funext k
    change symmRow (c • a) k = c • symmRow a k
    simp only [symmRow,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    split <;> ring

def realProj : L1 →L[ℝ] X :=
  symmLinear.mkContinuous 1 fun a => by
    change ‖symmSeq a‖ ≤ _
    rw [one_mul,norm_eq (symmSeq a)]
    exact (symm_bound a).2

theorem realProj_apply (a : L1) (k : ℤ) : (realProj a).val k = symmRow a k := rfl

theorem realProj_norm (a : L1) : ‖realProj a‖ ≤ ‖a‖ := by
  change ‖symmSeq a‖ ≤ _
  rw [norm_eq (symmSeq a)]
  exact (symm_bound a).2

theorem realProj_embed (x : X) : realProj x.val = x := by
  apply Subtype.ext
  apply lp.ext
  funext k
  change (realProj x.val).val k = x.val k
  by_cases h : k = 0
  · simp [realProj_apply,symmRow,h,x.property.1]
  rw [realProj_apply,symmRow,if_neg h,x.property.2]
  simp only [starRingEnd_self_apply]
  ring

theorem realProj_clip (N : ℕ) (a : L1) : realProj (clip N a) = proj N (realProj a) := by
  apply Subtype.ext
  apply lp.ext
  funext k
  change (realProj _).val k = (proj _ _).val k
  rw [realProj_apply,proj_apply,realProj_apply]
  by_cases hk : k.natAbs ≤ N <;> simp [symmRow,clip_apply,hk]

end KAM.I.Wiener
