import KAM.III.ProfileCertificateMatrix
import KAM.III.ProfileCertificateRoot

/-! Enumerate the rational matrix entries using structural recursion. -/
namespace KAM.III.Profile.Certificate

def tally : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n+1, f => tally n f+f n

theorem tally_eq (n : ℕ) (f : ℕ → ℚ) :
    tally n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,Finset.sum_range_succ,ih]

def edgeTerm (a b : ℕ) (i j : ℕ) : ℚ :=
  let v := ((a:ℤ)-15,(b:ℤ)-15)
  if a < b ∧ b-a ≤ 12 ∧ (a,b) ≠ (15,16) then
    if incidence v i = 0 ∨ incidence v j = 0 then 0
    else edge v.1 v.2 * incidence v i * incidence v j
  else 0

def formLoop (i j : ℕ) : ℚ := tally 32 (fun a => tally 32 (fun b => edgeTerm a b i j))

theorem formLoop_eq (i j : ℕ) : formLoop i j = form i j := by
  unfold formLoop form pairs
  simp_rw [tally_eq]
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    rw [show (Finset.range 32).product (Finset.range 32) =
      (Finset.range 32) ×ˢ (Finset.range 32) from rfl, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold edgeTerm
    dsimp
    split_ifs with h h'
    · rcases h' with h'|h' <;> rw [h',mul_zero]; simp
    · rfl
    · rfl
  · intro v _ w _ h
    apply Prod.ext
    · have he := congrArg Prod.fst h; dsimp at he; omega
    · have he := congrArg Prod.snd h; dsimp at he; omega

theorem first_form_pivot : pivotFloor < formLoop 0 0 := by
  decide +kernel

theorem first_two_form_pivots : passes 2 (tabulate 2 formLoop) = true := by
  decide +kernel

end KAM.III.Profile.Certificate


