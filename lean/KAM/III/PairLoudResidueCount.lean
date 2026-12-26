import KAM.III.PairLoudPlateau
import KAM.III.PairLoudRows

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset Set

def chosenResidueRows (m r : ℤ) (a b : ℝ) : Finset ℤ :=
  (intervalRows ((a-r)/(m:ℝ)) ((b-r)/(m:ℝ))).image (fun k => m*k+r)

theorem chosenResidueRows_mem {m r : ℤ} {a b : ℝ} (hm : 0 < m) (hr : r ∈ Set.Ico (0:ℤ) m)
    {n : ℤ} (hn : n ∈ chosenResidueRows m r a b) :
    (n:ℝ) ∈ Set.Icc a b ∧ n%m=r := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨ha,hb⟩ := intervalRows_mem.mp hk
  have h₁ := (div_le_iff₀ hm').mp ha
  have h₂ := (le_div_iff₀ hm').mp hb
  change ((m*k+r:ℤ):ℝ) ∈ Set.Icc a b ∧ (m*k+r)%m=r
  push_cast
  refine ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,?_⟩
  rw [Int.add_emod,Int.mul_emod_right,zero_add,Int.emod_emod,Int.emod_eq_of_lt hr.1 hr.2]

theorem chosenResidueRows_card {m r : ℤ} {a b : ℝ} (hm : 0 < m) (hwide : 2*(m:ℝ) ≤ b-a) :
    (b-a)/(2*m) ≤ ((chosenResidueRows m r a b).card:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : 2 ≤ (b-(r:ℝ))/(m:ℝ)-(a-(r:ℝ))/(m:ℝ) := by
    rw [← sub_div,show b-(r:ℝ)-(a-r)=b-a by ring]
    exact (le_div_iff₀ hm').mpr hwide
  have H := intervalRows_card hh
  unfold chosenResidueRows
  rw [card_image_of_injective _ (fun i j hij => mul_left_cancel₀ hm.ne' (add_right_cancel hij))]
  refine (le_of_eq ?_).trans H
  rw [← sub_div,show b-(r:ℝ)-(a-r)=b-a by ring]
  ring

theorem manyResidueRows {m : ℤ} {a b : ℝ} (hm : 0 < m) (hwide : 2*(m:ℝ) ≤ b-a)
    (R : Finset ℤ) (hR : ∀ r ∈ R, r ∈ Set.Ico (0:ℤ) m) :
    ∃ S : Finset ℤ, (R.card:ℝ)*(b-a)/(2*m) ≤ (S.card:ℝ) ∧
      ∀ n ∈ S, (n:ℝ) ∈ Set.Icc a b ∧ n%m ∈ R := by
  let F := fun r => chosenResidueRows m r a b
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i≠j → Disjoint (F i) (F j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hij ((chosenResidueRows_mem hm (hR i hi) hx).2.symm.trans
      (chosenResidueRows_mem hm (hR j hj) hx').2)
  refine ⟨R.biUnion F,?_,?_⟩
  · rw [card_biUnion (fun i hi j hj hne => hdis i hi j hj hne),Nat.cast_sum]
    calc
      _ = ∑ _i ∈ R, (b-a)/(2*m) := by simp [div_eq_mul_inv,mul_assoc]
      _ ≤ _ := sum_le_sum fun i _ => chosenResidueRows_card (r:=i) hm hwide
  · intro n hn
    obtain ⟨r,hr,hn⟩ := mem_biUnion.mp hn
    have H := chosenResidueRows_mem hm (hR r hr) hn
    exact ⟨H.1,H.2.symm ▸ hr⟩

end KAM.III.History.LoudPhase
