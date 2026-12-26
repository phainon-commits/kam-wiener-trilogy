import KAM.III.PairLoudFastProfile
import Mathlib.Data.Int.ModEq

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset

theorem permuted_residue {B D : ℤ} (hD : 0 < D) (hBD : Int.gcd B D = 1)
    {s : Finset ℤ} (hs : ∀ x ∈ s, 0 ≤ x ∧ x < D) :
    ∃ S : Finset ℤ, S.card = s.card ∧ ∀ x ∈ S, 0 ≤ x ∧ x < D ∧ (B*x)%D ∈ s := by
  classical
  let A := Int.gcdA B D
  let C := Int.gcdB B D
  let f (r : ℤ) := (A*r)%D
  have hbez : A*B+C*D=1 := by
    have he := Int.gcd_eq_gcd_ab B D
    rw [hBD] at he
    simpa only [A,C,mul_comm,Int.natCast_one] using he.symm
  have hrecover {x : ℤ} (h₀ : 0 ≤ x) (h₁ : x < D) : (B*f x)%D=x := by
    unfold f
    rw [Int.mul_emod B,Int.emod_emod,← Int.mul_emod B]
    have he : B*(A*x)=x+((-C)*x)*D := by linear_combination x*hbez
    rw [he,Int.add_emod,Int.mul_emod_left,add_zero,Int.emod_emod,Int.emod_eq_of_lt h₀ h₁]
  refine ⟨s.image f,card_image_iff.mpr ?_,?_⟩
  · intro a ha b hb hab
    rw [← hrecover (hs a ha).1 (hs a ha).2,← hrecover (hs b hb).1 (hs b hb).2,hab]
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD,by rwa [hrecover (hs a ha).1 (hs a ha).2]⟩

/-- A complete block of consecutive integers realizes a prescribed residue
using a representative strictly below the block length. -/
theorem residue_in_block {m r a : ℤ} (hm : 0 < m) (hr : 0 ≤ r ∧ r < m) :
    ∃ n : ℤ, a ≤ n ∧ n < a+m ∧ n%m=r := by
  refine ⟨a+(r-a)%m,?_,?_,?_⟩
  · linarith only [Int.emod_nonneg (r-a) hm.ne']
  · linarith only [Int.emod_lt_of_pos (r-a) hm]
  · rw [Int.add_emod,Int.emod_emod,← Int.add_emod,show a+(r-a)=r by ring]
    exact Int.emod_eq_of_lt hr.1 hr.2

end KAM.III.History.LoudPhase
