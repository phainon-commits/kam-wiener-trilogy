import KAM.III.SharpTestBand
import KAM.III.SharpStages

/-! The two even tests for the retained progression and its exact complement. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {n i : ℤ}

def rows (P : ℕ) := (resonantBand (depth P)).image (fun n => n*(P:ℤ))

theorem rows_iff : i ∈ rows P ↔ ∃ n ∈ resonantBand (depth P), n*(P:ℤ)=i :=
  Finset.mem_image

theorem rows_neg : -i ∈ rows P ↔ i ∈ rows P := by
  have hh (k : ℤ) (hk : k ∈ rows P) : -k ∈ rows P := by
    obtain ⟨n,hn,rfl⟩ := rows_iff.mp hk
    refine rows_iff.mpr ⟨-n,?_,neg_mul _ _⟩
    simpa only [mem_resonantBand,Int.natAbs_neg] using hn
  exact ⟨fun hv => by simpa using hh _ hv,hh i⟩

theorem lattice_row (hp : 0 < P) (hi : i ≠ 0) (hl : i.natAbs ≤ stop P) (ha : (P:ℤ) ∣ i) :
    i ∈ rows P := by
  obtain ⟨k,rfl⟩ := ha
  rw [stop,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hl
  have hk : k ≠ 0 := right_ne_zero_of_mul hi
  exact rows_iff.mpr ⟨k,(mem_resonantBand _ _).mpr
    ⟨Int.natAbs_pos.mpr hk,le_of_mul_le_mul_right hl hp⟩,mul_comm _ _⟩

theorem inj_rows (hp : 0 < P) : Function.Injective (fun n : ℤ => n*(P:ℤ)) :=
  fun _ _ h => mul_right_cancel₀ (by exact_mod_cast hp.ne' : (P:ℤ) ≠ 0) h

def away (P : ℕ) (i : ℤ) : ℝ := if i ∈ rows P then 0 else 1

theorem away_nn (P : ℕ) (i : ℤ) : 0 ≤ away P i := by unfold away; split <;> norm_num
theorem away_le (P : ℕ) (i : ℤ) : away P i ≤ 1 := by unfold away; split <;> norm_num
theorem away_neg (P : ℕ) (i : ℤ) : away P (-i) = away P i := by simp only [away,rows_neg]

def priced (P : ℕ) (i : ℤ) : ℝ :=
  if i ∈ rows P then (max 1 |(i:ℝ)/P|)^Profile.s else 0

theorem priced_nn (P : ℕ) (i : ℤ) : 0 ≤ priced P i := by unfold priced; split <;> positivity
theorem priced_neg (P : ℕ) (i : ℤ) : priced P (-i) = priced P i := by
  simp only [priced,rows_neg,Int.cast_neg,neg_div,abs_neg]

theorem priced_eq (hp : 0 < P) (hn : n ∈ resonantBand (depth P)) :
    priced P (n*(P:ℤ)) = Wiener.weight Profile.s n := by
  rw [priced,if_pos (rows_iff.mpr ⟨n,hn,rfl⟩),Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_right₀ _ (by positivity)]
  rfl

theorem resonance_size (P : ℕ) (hn : n ∈ resonantBand (depth P)) :
    |(n:ℝ)| ≤ (depth P:ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr ((mem_resonantBand _ _).mp hn).2

theorem priced_le (hp : 0 < P) (i : ℤ) : priced P i ≤ (P:ℝ)^(0.00701:ℝ) := by
  by_cases hi : i ∈ rows P
  · obtain ⟨n,hn,rfl⟩ := rows_iff.mp hi
    rw [priced_eq hp hn,Wiener.weight]
    have h₁ : 1 ≤ (depth P:ℝ) := Nat.one_le_cast.mpr (depth_pos hp)
    have he := (max_le h₁ (resonance_size P hn)).trans (depth_bounds hp).2
    exact (Real.rpow_le_rpow (by positivity) he (by norm_num [Profile.s,r] : 0 ≤ Profile.s)).trans_eq
      (by rw [← Real.rpow_mul (Nat.cast_nonneg _)];norm_num [Profile.s,r])
  rw [priced,if_neg hi]
  positivity

end KAM.III.Sharp
