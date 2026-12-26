import KAM.III.SignedGridCount
import Mathlib.Data.Rat.Cast.Lemmas

noncomputable section
namespace KAM.III
open Finset

theorem rational_separation {r s : ℚ} (hne : r ≠ s) :
    1/((r.den:ℝ)*(s.den:ℝ)) ≤ |(r:ℝ)-(s:ℝ)| := by
  have hr : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hs : 0 < (s.den:ℝ) := Nat.cast_pos.mpr s.den_pos
  have hneR : (r:ℝ) ≠ (s:ℝ) := by exact_mod_cast hne
  have hR (r : ℚ) : (r:ℝ)=(r.num:ℝ)/(r.den:ℝ) := by
    nth_rw 1 [← Rat.num_div_den r]
    push_cast
    rfl
  have hcalc : (r:ℝ)-(s:ℝ)=
      ((r.num*(s.den:ℤ)-s.num*(r.den:ℤ):ℤ):ℝ)/((r.den:ℝ)*(s.den:ℝ)) := by
    rw [hR r,hR s]
    push_cast
    field_simp [hr.ne',hs.ne']
  have hn : r.num*(s.den:ℤ)-s.num*(r.den:ℤ) ≠ 0 := by
    intro H
    rw [H,Int.cast_zero,zero_div] at hcalc
    exact hneR (sub_eq_zero.mp hcalc)
  have hz : 1 ≤ |r.num*(s.den:ℤ)-s.num*(r.den:ℤ)| := by have := abs_pos.mpr hn; omega
  rw [hcalc,abs_div,abs_of_pos (mul_pos hr hs),div_le_div_iff_of_pos_right (mul_pos hr hs)]
  exact_mod_cast hz

theorem separated_interval_card {ι : Type*} {s : Finset ι} {g : ι → ℝ} {c ρ d : ℝ}
    (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hs : ∀ i ∈ s, |g i-c| ≤ ρ) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |g i-g j|) :
    (s.card:ℝ) ≤ 2*ρ/d+2 := by
  classical
  let k := fun i => ⌊g i/d⌋
  have hclose (i : ι) : (k i:ℝ) ≤ g i/d ∧ g i/d < (k i:ℝ)+1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hk : ∀ i ∈ s, ∀ j ∈ s, k i=k j → i=j := by
    intro i hi j hj h
    by_contra! hne
    have hnear : |g i/d-g j/d| < 1 := by
      have h₁ := hclose i
      have h₂ := hclose j
      rw [h] at h₁
      exact abs_lt.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
    rw [← sub_div,abs_div,abs_of_pos hd,div_lt_one hd] at hnear
    exact (not_le_of_gt hnear) (hsep i hi j hj hne)
  have hD : 0 ≤ 2*ρ/d+1 := by linarith [show 0 ≤ 2*ρ/d by positivity]
  rw [← card_image_of_injOn hk]
  refine (integer_grid_card hD (fun i hi j hj => ?_)).trans_eq (by ring)
  obtain ⟨i',hi',hie⟩ := mem_image.mp hi
  obtain ⟨j',hj',hje⟩ := mem_image.mp hj
  subst i
  subst j
  have hdiff : |g i'/d-g j'/d| ≤ 2*ρ/d := by
    rw [← sub_div,abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hs i' hi')).1,(abs_le.mp (hs j' hj')).2],
      by linarith [(abs_le.mp (hs i' hi')).2,(abs_le.mp (hs j' hj')).1]⟩
  exact abs_le.mpr ⟨by linarith [(hclose i').2,(hclose j').1,(abs_le.mp hdiff).1],
    by linarith [(hclose i').1,(hclose j').2,(abs_le.mp hdiff).2]⟩

theorem rational_labels_count {s : Finset ℚ} {R ρ c : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hden : ∀ q ∈ s, (q.den:ℝ) ≤ 2*R)
    (hnear : ∀ q ∈ s, |(q:ℝ)-c| ≤ ρ) :
    (s.card:ℝ) ≤ 8*R^2*ρ+2 := by
  have d : 0 < 4*R^2 := by positivity
  have H := separated_interval_card (d := 1/(4*R^2)) hρ (one_div_pos.mpr d) hnear
    (fun q hq t ht hne => ?_)
  · rw [div_div_eq_mul_div,div_one] at H
    exact H.trans_eq (by ring)
  have hq' : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have ht' : 0 < (t.den:ℝ) := Nat.cast_pos.mpr t.den_pos
  refine (one_div_le_one_div_of_le (mul_pos hq' ht') ?_).trans (rational_separation hne)
  exact (mul_le_mul (hden q hq) (hden t ht) ht'.le (by positivity)).trans_eq (by ring)

theorem label_den_dvd_lag {q : ℚ} {j : ℤ} {ν : ℕ} (h : q=(j:ℚ)/ν) : q.den ∣ ν := by
  have H : q = Rat.divInt j (ν:ℤ) := by rw [Rat.divInt_eq_div]; push_cast; exact h
  rw [H]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd j (ν:ℤ))

theorem lag_multiple_count {s : Finset ℕ} {q D : ℕ} (hq : 0 < q)
    (hs : ∀ ν ∈ s, 1 ≤ ν ∧ ν ≤ D ∧ q ∣ ν) :
    (s.card:ℝ) ≤ (D:ℝ)/q := by
  have hi : ∀ i ∈ s, ∀ j ∈ s, i/q=j/q → i=j := by
    intro i hi j hj H
    have he₁ := Nat.div_mul_cancel (hs i hi).2.2
    have he₂ := Nat.div_mul_cancel (hs j hj).2.2
    rw [H,he₂] at he₁
    exact he₁.symm
  rw [← card_image_of_injOn hi]
  have hsub : s.image (·/q) ⊆ Icc 1 (D/q) := by
    intro i hi'
    obtain ⟨ν,hν,rfl⟩ := mem_image.mp hi'
    have hν' := hs ν hν
    apply mem_Icc.mpr
    refine ⟨?_,Nat.div_le_div_right hν'.2.1⟩
    have H := Nat.div_mul_cancel hν'.2.2
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    rw [he,zero_mul] at H
    exact (Nat.ne_of_gt hν'.1) H.symm
  have hc' : (s.image (·/q)).card ≤ D/q := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
  apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).2
  exact_mod_cast (Nat.mul_le_mul_right q hc').trans (Nat.div_mul_le_self D q)

end KAM.III
