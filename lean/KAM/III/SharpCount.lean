import KAM.III.SharpPaidRow

/-! Sum exactly on the one residue class and pay the pointwise error on at most three times L over P rows. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def sample (P L : ℕ) : Finset ℤ :=
  (Finset.range (2*L/P+1)).image (fun j : ℕ => (P:ℤ)*j)

theorem sample_count (hp : 0 < P) (hl : P ≤ L) :
    ((sample P L).card:ℝ) ≤ 3*(L:ℝ)/P := by
  have hs : (sample P L).card ≤ 2*L/P+1 := Finset.card_image_le.trans (by rw [Finset.card_range])
  have he : (sample P L).card*P ≤ 3*L :=
    (Nat.mul_le_mul_right P hs).trans (by
      rw [Nat.add_mul,one_mul]
      have hh := Nat.div_mul_le_self (2*L) P
      omega)
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast he)

theorem diagonal_sum (hp : 0 < P) (B : Strip.Seq) (L : ℕ) (ω : ℝ) :
    charge r 0 L (diagonal ω P L B true) =
      (L:ℝ)^(-r)*∑ i ∈ sample P L, ‖diagonal ω P L B true i‖ := by
  unfold charge Wiener.size
  simp only [Wiener.weight,Real.rpow_zero,one_mul]
  rw [tsum_eq_sum (s := sample P L)]
  intro i hi
  have ht : ¬retain true P L i := fun hh => hi (selected_image hp ⟨hh.1,hh.2 rfl⟩)
  rw [diagonal_formula,if_neg ht,norm_zero]

theorem pick_sum (hp : 0 < P) (F : Strip.Seq) (L : ℕ) :
    ∑ i ∈ sample P L, pick P L F i = projectedMass P L F := by
  change _ = ∑' i, pick P L F i
  exact (tsum_eq_sum (fun i hi => if_neg (fun ht => hi (selected_image hp ht)))).symm

theorem paid_sum {E δ Z : ℝ} (hp : 0 < P) (hl : P ≤ L) (he : 0 ≤ E) (hz : 0 ≤ Z)
    (ha : ∀ i, 4*Real.pi^2*‖diagonal ω P L B true i‖ ≤
      Z*((1+2*δ)*pick P L F i+2*E)) :
    4*Real.pi^2*charge r 0 L (diagonal ω P L B true) ≤
      (L:ℝ)^(-r)*Z*((1+2*δ)*projectedMass P L F+(3*(L:ℝ)/P)*(2*E)) := by
  rw [diagonal_sum hp,mul_left_comm,Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum (fun i _ => ha i)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,pick_sum hp,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sample_count hp hl) (by positivity))) hz

end KAM.III.Sharp
