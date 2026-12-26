import KAM.III.PairEnvelopeBlock

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.I.Strip KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
include h

theorem rho_envelope (N : ℕ) :
    rho ω r N ≤ 2^r * envelope hw ((N:ℝ)+1) 0 ∧
      envelope hw ((N:ℝ)+1) 0 ≤ CF.tailCost r * rho ω r N := by
  let k := (N:ℝ)+1
  have hk : 0 < k := first_pos N
  have hr : 0 ≤ r := by norm_num [r]
  have hb : BddAbove (Set.range (K ω r)) := by simpa using h.data.bdd
  have hterm (i : ℕ) : term hw k 0 i = CF.tailTerm r k (CF.pair hw i) := by simp [term]
  have hm : CF.tailTerm r k (CF.pair hw 0) ≤ CF.tailTerm r k (CF.pair hw 1) := by
    have h₁ : (CF.pair hw 0).q = (CF.pair hw 1).q := by
      change CF.den hw 0 = CF.den hw 1
      rw [CF.den_zero,h.initial]
    have hq : (CF.pair hw 0).Q ≤ (CF.pair hw 1).Q :=
      KAM.II.den_mono hw (by decide : (1:ℕ)≤2)
    unfold CF.tailTerm CF.Pair.W
    rw [h₁]
    gcongr
  have hall (i : ℕ) : term hw k 0 i ≤ CF.tailCost r * rho ω r N := by
    rw [hterm]
    have hpos (i : ℕ) (hi : 0 < i) :
        CF.tailTerm r k (CF.pair hw i) ≤ CF.tailCost r * rho ω r N := by
      obtain ⟨l,hl,hlo⟩ := CF.tail_lower hw hr hk ⟨i,Fixed.strict hw hi⟩
      exact hlo.trans (mul_le_mul_of_nonneg_left (le_phi hb hl) (CF.tailCost_pos r).le)
    cases i with
    | zero => exact hm.trans (hpos 1 (by decide))
    | succ i => exact hpos (i+1) (Nat.succ_pos _)
  have hbd : BddAbove (Set.range (term hw k 0)) := ⟨_,fun _ ⟨i,hi⟩ => hi ▸ hall i⟩
  refine ⟨?_,ciSup_le hall⟩
  unfold rho phi
  apply ciSup_le
  intro l
  split
  next hl =>
    obtain ⟨i,hi⟩ := CF.tail_upper hw hr hk hl
    exact hi.trans (mul_le_mul_of_nonneg_left
      ((hterm i.val).ge.trans (le_ciSup hbd i.val)) (by positivity))
  · have he := le_ciSup hbd 0
    rw [hterm] at he
    exact mul_nonneg (by positivity) ((CF.tailTerm_nonneg r hk (CF.pair hw 0)).trans he)

end KAM.III.SparsePairs
