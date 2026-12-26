import KAM.III.PairLoudResidueCount
import KAM.III.PairLoudCellCharts

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset

theorem plateau_ell {B D : ℤ} (hD : 100 ≤ D) (hBD : Int.gcd B D=1) :
    ∃ S : Finset ℤ, (D:ℝ)/20 ≤ (S.card:ℝ) ∧ ∀ ell ∈ S, 0 ≤ ell ∧ ell < D ∧
      ((B*ell)%D:ℤ) ∈ intervalRows ((D:ℝ)*0.4) ((D:ℝ)*0.5) := by
  let R := intervalRows ((D:ℝ)*0.4) ((D:ℝ)*0.5)
  have hD' : 0 < D := by omega
  have hD₀ : (100:ℝ) ≤ D := by exact_mod_cast hD
  have hR (i : ℤ) (hi : i ∈ R) : 0 ≤ i ∧ i < D := by
    obtain ⟨ha,hb⟩ := intervalRows_mem.mp hi
    constructor
    · exact_mod_cast (show 0 ≤ (i:ℝ) by linarith only [ha,hD₀])
    · exact_mod_cast (show (i:ℝ) < D by linarith only [hb,hD₀])
  obtain ⟨S,hS,hA⟩ := permuted_residue hD' hBD hR
  refine ⟨S,?_,hA⟩
  rw [hS]
  have H := intervalRows_card (A:=(D:ℝ)*0.4) (B:=(D:ℝ)*0.5) (by linarith only [hD₀])
  change _ ≤ (R.card:ℝ) at H
  linarith only [H]

theorem plateau_n {U D m mp ell : ℤ} (hD : 0 < D) (hm : 100 ≤ m) (hwide : 40*(m:ℝ) ≤ (U:ℝ)/D)
    (hEll : 0 ≤ ell ∧ ell < D) :
    ∃ S : Finset ℤ, (U:ℝ)/(400*D) ≤ (S.card:ℝ) ∧ ∀ n ∈ S,
      0 ≤ n ∧ n < U ∧ (D:ℝ)*n/U-ell ∈ Set.Icc (0.4:ℝ) 0.5 ∧
        (n-mp*ell)%m ∈ intervalRows ((m:ℝ)*0.4) ((m:ℝ)*0.5) := by
  let a : ℝ := ((ell:ℝ)+0.4)*(U:ℝ)/D-(mp*ell:ℤ)
  let b : ℝ := ((ell:ℝ)+0.5)*(U:ℝ)/D-(mp*ell:ℤ)
  let R := intervalRows ((m:ℝ)*0.4) ((m:ℝ)*0.5)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hm' : 0 < m := by omega
  have hm₀ : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hU : 0 < (U:ℝ) := (div_pos_iff_of_pos_right hD').mp (by linarith only [hwide,hm₀])
  have hR (i : ℤ) (hi : i ∈ R) : i ∈ Set.Ico (0:ℤ) m := by
    obtain ⟨ha,hb⟩ := intervalRows_mem.mp hi
    constructor
    · exact_mod_cast (show 0 ≤ (i:ℝ) by linarith only [ha,hm₀])
    · exact_mod_cast (show (i:ℝ) < m by linarith only [hb,hm₀])
  have hwidth : b-a=(U:ℝ)/D/10 := by unfold a b; ring
  obtain ⟨S,hS,hSat⟩ := manyResidueRows hm' (by rw [hwidth]; linarith only [hwide,hm₀]) R hR
  let e : ℤ ↪ ℤ := ⟨fun n => n+mp*ell, fun _ _ => add_right_cancel⟩
  refine ⟨S.map e,?_ ,?_⟩
  · rw [card_map]
    have hRC : (m:ℝ)/20 ≤ (R.card:ℝ) := by
      have H := intervalRows_card (A:=(m:ℝ)*0.4) (B:=(m:ℝ)*0.5) (by linarith only [hm₀])
      change _ ≤ (R.card:ℝ) at H
      linarith only [H]
    have hmR : 0 < (m:ℝ) := by exact_mod_cast hm'
    refine le_trans ?_ hS
    rw [hwidth,← mul_div_assoc]
    have H := mul_le_mul_of_nonneg_right hRC (show 0 ≤ (U:ℝ)/D/10 by positivity)
    apply (le_div_iff₀ (show 0 < 2*(m:ℝ) by positivity)).mpr
    ring_nf at H ⊢
    exact H
  · intro n hn
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hn
    have H := (hSat r hr).1
    have H' := (hSat r hr).2
    change ((r:ℝ) ∈ Set.Icc a b) at H
    have hlo : ((ell:ℝ)+0.4)*(U:ℝ)/D ≤ ((e r:ℤ):ℝ) := by
      unfold a at H
      change _ ≤ ((r+mp*ell:ℤ):ℝ)
      push_cast at H ⊢
      linarith only [H.1]
    have hhi : ((e r:ℤ):ℝ) ≤ ((ell:ℝ)+0.5)*(U:ℝ)/D := by
      unfold b at H
      change ((r+mp*ell:ℤ):ℝ) ≤ _
      push_cast at H ⊢
      linarith only [H.2]
    have he₀ : (0:ℝ) ≤ ell := by exact_mod_cast hEll.1
    have he₁ : (ell:ℝ)+1 ≤ D := by exact_mod_cast (show ell+1≤D by omega)
    have h₀ : (0:ℝ) ≤ e r := (by positivity : 0 ≤ ((ell:ℝ)+0.4)*(U:ℝ)/D).trans hlo
    have h₁ : ((e r:ℤ):ℝ) < U := hhi.trans_lt ((div_lt_iff₀ hD').mpr (by
      have H := mul_lt_mul_of_pos_right (show (ell:ℝ)+0.5<D by linarith only [he₁]) hU
      linarith only [H]))
    refine ⟨by exact_mod_cast h₀,by exact_mod_cast h₁,⟨?_,?_⟩,?_⟩
    · have hh := (div_le_iff₀ hD').mp hlo
      apply (le_sub_iff_add_le).mpr
      apply (le_div_iff₀ hU).mpr
      linarith only [hh]
    · have hh := (le_div_iff₀ hD').mp hhi
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hU).mpr
      linarith only [hh]
    · change (r+mp*ell-mp*ell)%m ∈ R
      rwa [add_sub_cancel_right]

end KAM.III.History.LoudPhase
