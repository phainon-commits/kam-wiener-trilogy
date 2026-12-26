import KAM.I.JetExpand
import KAM.I.StripLoss

/-! Finite truncations and exact bounded quotients in a fixed strip. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def horner : ℕ → Coeffs → Family
  | 0, _ => 0
  | n+1, a => fun z => a 0 + (z:ℂ) • horner n (shift a) z

variable {ρ : ℝ} {F : Family} {a : Coeffs} {n : ℕ}

theorem mem_zero (ρ : ℝ) : Mem ρ 0 := by
  unfold Mem mass
  simp

theorem zero_bounded (ρ : ℝ) : Bounded ρ 0 :=
  ⟨0, fun _ _ _ => ⟨mem_zero ρ,(size_zero _).le⟩⟩

theorem expansion_zero (ρ : ℝ) (n : ℕ) : Expansion ρ n 0 0 := by
  induction n with
  | zero => exact .zero (zero_bounded ρ)
  | succ n ih =>
    exact .step (mem_zero _) ih (by intro z _ _; simp)

theorem horner_expansion (ha : ∀ j, j < n → Mem ρ (a j)) :
    Expansion ρ n (horner n a) a := by
  induction n generalizing a with
  | zero => exact .zero (zero_bounded ρ)
  | succ n ih =>
    exact .step (ha 0 (by omega)) (ih (a := shift a) (fun j hj => ha (j+1) (by omega)))
      (fun _ _ _ => rfl)

theorem horner_succ_zero (hz : a 0 = 0) (n : ℕ) (z : ℝ) :
    horner (n+1) a z = (z:ℂ) • horner n (shift a) z := by
  simp only [horner,hz,zero_add]

theorem horner_sum (n : ℕ) (a : Coeffs) (z : ℝ) :
    horner n a z = ∑ j ∈ Finset.range n, (z:ℂ)^j • a j := by
  induction n generalizing a with
  | zero => simp [horner]
  | succ n ih =>
    simp only [horner,ih]
    rw [Finset.sum_range_succ',Finset.smul_sum,add_comm]
    simp only [shift,pow_succ',pow_zero,one_smul,mul_smul]

theorem Expansion.remainder (h : Expansion ρ n F a) :
    ∃ G : Family, Bounded ρ G ∧ ∀ z, 0 < z → z ≤ 1 →
      F z = horner n a z + (z:ℂ)^n • G z := by
  induction h with
  | @zero F _ h => exact ⟨F,h,by intro z _ _; simp [horner]⟩
  | @step n F D a _ _ e ih =>
    obtain ⟨G,hG,h⟩ := ih
    refine ⟨G,hG,?_⟩
    intro z hz h1
    rw [e z hz h1,h z hz h1,horner,smul_add,← mul_smul,← pow_succ',add_assoc]

theorem Expansion.head (h : Expansion ρ (n+1) F a) (ha : a 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, 0 < z → z ≤ 1 → size ρ (F z) ≤ z*C := by
  cases h with
  | step _ hg he =>
    obtain ⟨B,hB⟩ := hg.bounded
    refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
    intro z hz h1
    obtain ⟨hm,hb⟩ := hB z hz h1
    rw [he z hz h1,ha,zero_add,(hm.scale _).2,norm_z hz]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_max_right _ _)) hz.le

theorem Expansion.congr {G : Family} (hf : Expansion ρ n F a) (he : G = F) :
    Expansion ρ n G a := he.symm ▸ hf

theorem expansion_sum {ι : Type*} (s : Finset ι) (U : ι → Family) (b : ι → Coeffs)
    (h : ∀ i, Expansion ρ n (U i) (b i)) :
    Expansion ρ n (∑ i ∈ s, U i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using expansion_zero ρ n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

end KAM.I.Jet
