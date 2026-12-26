import KAM.I.BlockLoss
import KAM.I.Energy

/-! From pointwise control on differences to estimates on a restricted inverse. -/
noncomputable section
namespace KAM.I.Strip

def blockFactor (a c : ℝ) : ℝ := 4 * (2 * Real.pi) * Real.sqrt (decayCost a c)

def Separated (ω a L D : ℝ) (S : Set ℤ) : Prop :=
  ∀ (j : ℕ) (i : ℤ), i ∈ S → |(i:ℝ)| ≤ ((j:ℝ)+1)*L →
    ∀ (k : ℤ), k ≠ 0 → |(k:ℝ)| ≤ 2 * (((j:ℝ)+1)*L) →
      1 ≤ D * (((j:ℝ)+1) ^ (a/2)) * chord ω k

variable {a c L D ω σ ρ M : ℝ} {S : Set ℤ} {f : Seq}

theorem blockFactor_pos (ha : 0 ≤ a) (hc : 0 < c) : 0 < blockFactor a c :=
  mul_pos (by positivity) (Real.sqrt_pos_of_pos (decayCost_pos ha hc))

theorem Separated.blocks (h : Separated ω a L D S) (hD : 0 < D)
    (hS : ∀ k ∈ S, k ≠ 0) :
    BlockBound ω a L ((2 * (2 * Real.pi) * D)^2) S := by
  intro j t ht hr
  rcases t.eq_empty_or_nonempty with he|he
  · rw [he, Finset.sum_empty]
    positivity
  obtain ⟨i,hi⟩ := he
  have hh := h j i (ht i hi) (hr i hi)
  have hp : 0 < D * ((j:ℝ)+1)^(a/2) := by positivity
  have hz (k : ℤ) (hk : k ∈ t) : 1 ≤ D * ((j:ℝ)+1)^(a/2) * chord ω k := by
    apply hh k (hS _ (ht k hk))
    linarith [hr k hk, abs_nonneg (k:ℝ)]
  have hd (k : ℤ) (hk : k ∈ t) (l : ℤ) (hl : l ∈ t) (hne : k ≠ l) :
      1 ≤ D * ((j:ℝ)+1)^(a/2) * chord ω (k-l) := by
    apply hh (k-l) (sub_ne_zero.mpr hne)
    rw [Int.cast_sub, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hr k hk) (hr l hl))
  apply (spaced_chords ω t hp hz hd).trans_eq
  have hpow : (((j:ℝ)+1)^(a/2))^2 = ((j:ℝ)+1)^a := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [mul_pow, mul_pow, hpow]
  ring

theorem Separated.damped (h : Separated ω a L D S) (ha : 0 ≤ a) (hc : 0 < c)
    (hL : 0 < L) (hD : 0 < D) (hs : c/L ≤ σ) (hS : ∀ k ∈ S, k ≠ 0)
    (t : Finset ℤ) (ht : ∀ k ∈ t, k ∈ S) :
    ∑ k ∈ t, ((chord ω k)⁻¹ * weight (-σ) k)^2 ≤ (blockFactor a c * D / 2)^2 := by
  apply ((h.blocks hD hS).damped ha hc hL (sq_nonneg _) hs t ht).trans_eq
  unfold blockFactor
  rw [div_pow, mul_pow (_ * Real.sqrt _) D, mul_pow _ (Real.sqrt _),
    Real.sq_sqrt (decayCost_pos ha hc).le]
  ring

theorem Separated.inverse_all (h : Separated ω a L D {k | k ≠ 0})
    (ha : 0 ≤ a) (hc : 0 < c) (hL : 0 < L) (hD : 0 < D) (hs : c/L ≤ σ)
    (hf : Energy ρ f M) (back : Bool) :
    Mem (ρ-σ) (inverse back ω f) ∧
    size (ρ-σ) (inverse back ω f) ≤ blockFactor a c * D * M := by
  have hp := blockFactor_pos ha hc
  have h₁ := hf.inverse_all (show 0 ≤ blockFactor a c * D / 2 by positivity)
    (h.damped ha hc hL hD hs (fun _ hk => hk)) back
  rw [show 2 * (blockFactor a c * D / 2) = blockFactor a c * D by ring] at h₁
  exact h₁

theorem Separated.inverse_band (h : Separated ω a L D S) (ha : 0 ≤ a) (hc : 0 < c)
    (hL : 0 < L) (hD : 0 < D) (hs : c/L ≤ σ) (hS : ∀ k ∈ S, k ≠ 0)
    (hf : Energy ρ f M) (back : Bool) :
    let v := S.indicator (inverse back ω f)
    Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ blockFactor a c * D * M := by
  have hp := blockFactor_pos ha hc
  have h₁ := hf.inverse_band (show 0 ≤ blockFactor a c * D / 2 by positivity)
    hS (h.damped ha hc hL hD hs hS) back
  rw [show 2 * (blockFactor a c * D / 2) = blockFactor a c * D by ring] at h₁
  exact h₁

end KAM.I.Strip
