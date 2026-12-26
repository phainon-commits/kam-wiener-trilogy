import KAM.II.Abel

/-! Finite weighted comparisons. A profile bounded by b and decaying
like D divided by distance costs R b plus an error linear in D. -/
noncomputable section
namespace KAM.II.Abel
variable {ι : Type*} {S : Finset ι} {d : ι → ℕ} {w v : ι → ℝ}
variable {b D R C : ℝ} {L : ℕ}

theorem capped_sum (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, d i ≤ L)
    (h : ∀ n, mass S d w n ≤ R+C*((n:ℝ)+1)^2)
    (hv : ∀ i ∈ S, v i ≤ b) (hd : ∀ i ∈ S, ((d i:ℝ)+1)*v i ≤ D) :
    (∑ i ∈ S, w i*v i) ≤ R*b+C*(2*(L:ℝ)+1)*D := by
  have he : (∑ i ∈ S, w i * cap b D (d i)) =
      excess S d w b D L + mass S d w L * cap b D L := by
    rw [excess,mass,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [min_eq_left (hl i hi),if_pos (hl i hi)]
    ring
  have hu : (∑ i ∈ S, w i*v i) ≤ ∑ i ∈ S, w i * cap b D (d i) := by
    refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
    exact le_min (hv i hi) ((le_div_iff₀' (by positivity)).mpr (hd i hi))
  rw [he] at hu
  have hp : 0 ≤ cap b D L := le_min hb (by positivity)
  have hq : ((L:ℝ)+1)*cap b D L ≤ D :=
    (le_div_iff₀' (by positivity)).mp (min_le_right b _)
  apply hu.trans
  refine (add_le_add (excess_bound hD hC h L)
    (mul_le_mul_of_nonneg_right (h L) hp)).trans ?_
  have hg : cap b D 0 ≤ b := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_left hg hR,
    mul_le_mul_of_nonneg_left hq (mul_nonneg hC (by positivity : 0 ≤ (L:ℝ)+1))]

theorem by_distance (hL : 0 < L) (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, 0 < d i ∧ d i ≤ L)
    (h : ∀ m : ℕ, 0 < m → (∑ i ∈ S, if d i ≤ m then w i else 0) ≤ R+C*(m:ℝ)^2)
    (hv : ∀ i ∈ S, v i ≤ b) (hd : ∀ i ∈ S, (d i:ℝ)*v i ≤ D) :
    (∑ i ∈ S, w i*v i) ≤ R*b+2*C*L*D := by
  let d' := fun i => d i-1
  have hlo : ∀ i ∈ S, d' i ≤ L-1 := fun i hi => Nat.sub_le_sub_right (hl i hi).2 1
  have hm (n : ℕ) : mass S d' w n ≤ R+C*((n:ℝ)+1)^2 := by
    have hu := h (n+1) (Nat.succ_pos _)
    rw [Nat.cast_add,Nat.cast_one] at hu
    simpa only [mass,d',Nat.sub_le_iff_le_add] using hu
  have hd' (i) (hi : i ∈ S) : ((d' i:ℝ)+1)*v i ≤ D := by
    rw [← Nat.cast_succ,show (d' i).succ = d i from Nat.sub_add_cancel (hl i hi).1]
    exact hd i hi
  apply (capped_sum hR hC hb hD hw hlo hm hv hd').trans
  rw [Nat.cast_sub hL,Nat.cast_one]
  linarith only [mul_nonneg hC hD]

end KAM.II.Abel
