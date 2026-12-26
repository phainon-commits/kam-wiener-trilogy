import KAM.III.SharpDiscard

/-! Price of the discarded set on a whole band. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def discardCost := 4*Real.pi^2*(prefactor*3^r+8^r)

theorem discardCost_pos : 0 < discardCost := by
  have := prefactor_pos
  unfold discardCost
  positivity

theorem discard_sum (h : SparsePairs hw) (j : ℕ) (hp : 0 < P)
    {δ : ℝ} (he : δ ≤ 1/16) (hQ : h.Q j ≤ 8*L) (s : Finset ℤ)
    (hb : ∀ i ∈ s, InBand L δ i) (hF : Energy F)
    (hc : ∀ i ∈ s, (P:ℝ)^(0.04:ℝ) ≤ h.Q j*chord ω i) :
    ∑ i ∈ s, ticket ω L F i ≤ discardCost*(h.Q j:ℝ)^(2-r)*(P:ℝ)^(-0.04:ℝ) := by
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hl : 0 < L := by omega
  obtain ⟨M,_,hm,hu⟩ := high_prefix h hQ
  have hh := band_prefix hl he hm s hb
  rw [hu] at hh
  have hx := (mul_le_of_le_one_right (sq_nonneg (h.Q j:ℝ)) (hF s)).trans (qvolume hq hQ)
  have hv := Finset.sum_le_sum (fun i hi => cheap_discard hp F (hc i hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum] at hv
  have hz := hv.trans (mul_le_mul_of_nonneg_left (add_le_add hh hx) (by positivity))
  unfold ticket
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
  rw [← volume_cancel (Q:=h.Q j) hl,discardCost]
  ring

end KAM.III.Sharp
