import KAM.III.SharpStretch

/-! Centered spacing estimate at the narrow width of a high column. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i a : ℤ}

theorem narrow_prefix (h : SparsePairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, |(i:ℝ)| ≤ (2*δ)*L) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ spacingConstant*(8*volume (h.Q j) L*δ) := by
  let B := ⌊2*δ*L⌋₊
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hv := volume_pos hq hl
  have hu : s ⊆ Wiener.indices B := by
    intro i hi
    rw [Wiener.mem_indices]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hb _ hi
  refine (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
    (prefix_sum hw (by positivity) ?_)
  intro i hi hi'
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr hi').trans (Nat.floor_le (by positivity : 0 ≤ 2*δ*L))
  have hh : max (h.Q j:ℝ) i ≤ 2*δ*L := max_le (by linarith [Nat.cast_nonneg (α:=ℝ) (h.Q j)]) ht
  have hm := Real.rpow_le_rpow (by positivity) hh (by norm_num [r] : 0 ≤ r)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hm
  have hk : (2*δ)^r ≤ 2*δ := Real.rpow_le_self_of_le_one (by positivity)
    (by linarith) (by norm_num [r])
  refine (future_prefix h j i hi).trans ?_
  have hx := hm.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by unfold volume; ring)

theorem centered (h : SparsePairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, InBand L δ i) (ha : a ∈ s)
    (hc : ∀ i ∈ s, chord ω a ≤ chord ω i) :
    ∑ i ∈ s.erase a, (chord ω i)⁻¹^2 ≤ 4*(spacingConstant*(8*volume (h.Q j) L*δ)) := by
  have hv := narrow_prefix h j hl hd he hs ((s.erase a).image (fun i => i-a)) (by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact (hb i (Finset.mem_erase.mp hi).2).close (hb a ha))
  rw [Finset.sum_image (by intro i _ k _ heq;exact sub_left_injective.eq_iff.mp heq)] at hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
  have hp : 0 < (i:ℝ) := (hb i hi').pos hl he
  exact cheap_shift hw (by exact_mod_cast hp.ne') hne (hc _ hi')

end KAM.III.Sharp
