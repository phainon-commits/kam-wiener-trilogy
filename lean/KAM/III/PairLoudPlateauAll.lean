import KAM.III.PairLoudPlateauCount

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset

theorem plateau_cells {B D U m mp : ℤ} (hD : 100 ≤ D) (hm : 100 ≤ m)
    (hwide : 40*(m:ℝ) ≤ (U:ℝ)/D) (hBD : Int.gcd B D=1) :
    ∃ S : Finset ℤ, (U:ℝ)/8000 ≤ (S.card:ℝ) ∧ ∀ n ∈ S,
      0 ≤ n ∧ n < U ∧ ∃ ell : ℤ, 0 ≤ ell ∧ ell < D ∧
        ((B*ell)%D:ℤ) ∈ intervalRows ((D:ℝ)*0.4) ((D:ℝ)*0.5) ∧
        (D:ℝ)*n/U-ell ∈ Set.Icc (0.4:ℝ) 0.5 ∧
        (n-mp*ell)%m ∈ intervalRows ((m:ℝ)*0.4) ((m:ℝ)*0.5) := by
  classical
  have hD' : 0 < D := by omega
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast hD'
  have hm₀ : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hU : 0 < (U:ℝ) := (div_pos_iff_of_pos_right hD₀).mp (by linarith only [hwide,hm₀])
  obtain ⟨E,hE,hEp⟩ := plateau_ell hD hBD
  have hAvail (ell : ℤ) (he : ell ∈ E) := plateau_n (U:=U) (mp:=mp) hD' hm hwide ⟨(hEp ell he).1,(hEp ell he).2.1⟩
  let S (ell : ℤ) : Finset ℤ := if he : ell ∈ E then Classical.choose (hAvail ell he) else ∅
  have hS (ell : ℤ) (he : ell ∈ E) :
      (U:ℝ)/(400*D) ≤ ((S ell).card:ℝ) ∧ ∀ n ∈ S ell,
        0 ≤ n ∧ n < U ∧ (D:ℝ)*n/U-ell ∈ Set.Icc (0.4:ℝ) 0.5 ∧
          (n-mp*ell)%m ∈ intervalRows ((m:ℝ)*0.4) ((m:ℝ)*0.5) := by
    simpa only [S,dif_pos he] using Classical.choose_spec (hAvail ell he)
  have hdis : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (S i) (S j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hi' := ((hS i hi).2 x hx).2.2.1
    have hj' := ((hS j hj).2 x hx').2.2.1
    rcases lt_or_gt_of_ne hij with H | H
    · have hh : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [hi'.2,hj'.1,hh]
    · have hh : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith only [hi'.1,hj'.2,hh]
  refine ⟨E.biUnion S,?_,?_⟩
  · rw [card_biUnion (fun i hi j hj hne => hdis i hi j hj hne),Nat.cast_sum]
    calc
      _ = (D:ℝ)/20*((U:ℝ)/(400*D)) := by field_simp; ring
      _ ≤ (E.card:ℝ)*((U:ℝ)/(400*D)) := mul_le_mul_of_nonneg_right hE (by positivity)
      _ = ∑ _i ∈ E, (U:ℝ)/(400*D) := by simp
      _ ≤ _ := sum_le_sum fun i hi => (hS i hi).1
  · intro n hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hn₀,hn₁,hDcell,hmcell⟩ := (hS i hi).2 n hn
    exact ⟨hn₀,hn₁,i,(hEp i hi).1,(hEp i hi).2.1,(hEp i hi).2.2,hDcell,hmcell⟩

end KAM.III.History.LoudPhase
