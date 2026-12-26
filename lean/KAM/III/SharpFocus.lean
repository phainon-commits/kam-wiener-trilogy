import KAM.III.SharpHigherBand

/-! Isolation of the leading label and its actual physical carrier. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

variable {δ : ℝ} {a : ℤ → ℕ} {l : ℤ → ℤ} {s : Finset ℤ}

def Focus (Q L : ℕ) (δ : ℝ) := |(L:ℝ)-Q| ≤ 4*δ*Q

theorem focus_of_first (hd : 0 < δ) (he : δ ≤ 1/16)
    {i k : ℤ} (h : Label ω P Q L δ F i 1 k) :
    Focus Q L δ := by
  have h₀ := h.near
  rw [Nat.cast_one,one_mul] at h₀
  obtain ⟨hu,hv⟩ := abs_le.mp h₀
  obtain ⟨ha,hb⟩ := h.band.bounds
  have hx : (L:ℝ) ≤ 2*Q := by
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg Q),Nat.cast_nonneg (α:=ℝ) Q]
  have hh := mul_le_mul_of_nonneg_left hx hd.le
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg hd.le (Nat.cast_nonneg Q)]

theorem first_of_focus (hq : 0 < Q) (he : δ ≤ 1/16) (hf : Focus Q L δ)
    {i k : ℤ} {b : ℕ} (h : Label ω P Q L δ F i b k) : b = 1 := by
  have hp := h.pos
  by_contra ha
  have hx : (2:ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have ht := mul_le_mul_of_nonneg_right hx hq'.le
  linarith only [ht,hq',h.band.bounds.2,(abs_le.mp h.near).1,(abs_le.mp hf).2,
    mul_le_mul_of_nonneg_right he hq'.le,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)]

theorem cluster_band (h : SparsePairs hw) (j : ℕ) (s : Finset ℤ)
    (hF : Energy F) {δ : ℝ}
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hQ : h.Q j ≤ 8*L) (hl : (L:ℝ) ≤ (h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ))
    (hb : ∀ i ∈ s, InBand L δ i)
    (hc : ∀ i ∈ s, h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ))
    (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L δ → ∀ b : Finset ℤ,
      ∑ k ∈ b, w k*‖F ((h.Q j:ℤ)+k*(h.P j:ℤ))‖ ≤ A) :
    ∑ i ∈ s, ticket ω L F i ≤ (h.Q j:ℝ)^(2-r)*(1+2000*δ)*A := by
  have hd := (scale_room h j hs).pos.trans_le hδ
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hz (i : ℤ) (hi : i ∈ s) := label_exists h j F hs hδ he hQ hl i (hb i hi) (hc i hi)
  choose! a l ha using hz
  by_cases hf : Focus (h.Q j) L δ
  · exact first_band hd ha (fun i hi => first_of_focus hq he hf (ha i hi)) (hg hf)
  have hh : ∀ i ∈ s, 2 ≤ a i := by
    intro i hi
    have hu := ha i hi
    have hv := hu.pos
    by_contra! hx
    rw [show a i = 1 by omega] at hu
    exact hf (focus_of_first hd he hu)
  exact (higher_band hd hF ha hh).trans (mul_le_mul_of_nonneg_left hA (by positivity))

end KAM.III.Sharp
