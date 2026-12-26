import KAM.I.WaveCost

/-! The common index in the diagonal double inversion retains the small
factor i/p even on the low rows. -/
noncomputable section
namespace KAM.I.Strip

def packetCost (B M : ℝ) : ℝ := (4+8*B)*M

variable {ω A ν L d ρ M B C : ℝ} {f g : Seq} {p : ℤ}

theorem Transport.low_input (ht : Transport p f g) (hf : Mem ρ f)
    (hL : 0 < L) (hp : L/2 ≤ |(p:ℝ)|) (hv : 0 < ν) (hc : 0 ≤ C)
    (hs : size ρ f ≤ C/2 * (L/ν)) : LowSum ν ρ g (C/ν) := by
  intro s h
  have hp' : 0 < |(p:ℝ)| := by linarith
  apply le_of_mul_le_mul_left _ hp'
  rw [Finset.mul_sum]
  have he (i : ℤ) (hi : i ∈ s) :
      |(p:ℝ)| * (mass ρ g i / |(i:ℝ)|) = mass ρ f i := by
    have hi' : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast (h i hi).1)
    rw [← mul_div_assoc,ht.main_row,mul_div_cancel_left₀ _ hi'.ne']
  rw [Finset.sum_congr rfl he]
  refine (hf.partial_le s).trans (hs.trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hp (div_nonneg hc hv.le))

theorem packetCost_pos (hB : 0 < B) (hm : 0 < M) : 0 < packetCost B M := by
  unfold packetCost
  positivity

namespace Band

variable (h : Band ω A ν L d)
include h

theorem twice (ht : Transport p f g) (hp : L/2 ≤ |(p:ℝ)|)
    (hg : Mem ρ g) (he : Energy ρ g M) (hm : M ≤ C)
    (hb : size ρ g ≤ C * (L/ν)) (hf : LowSum ν ρ f (C/ν)) (hs : LowSum ν ρ g (C/ν)) :
    let z := solveMinus ω g
    Mem (ρ-d/L) z ∧ size (ρ-d/L) z ≤ waveCost A d * C * Z ω A ν L ∧
    Mem (ρ-d/L-d/L) (solvePlus ω z) ∧
      size (ρ-d/L-d/L) (solvePlus ω z) ≤ (waveCost A d)^2 * C * (Z ω A ν L)^2 := by
  intro z
  have hz : Mem (ρ-d/L) z ∧ size (ρ-d/L) z ≤ waveCost A d * C * Z ω A ν L :=
    h.apply_bound hg he hm hb hs true
  have hc := (size_nonneg _ _).trans hz.2
  have hr := h.apply_bound hz.1 hz.1.energy hz.2
    (hz.2.trans (le_mul_of_one_le_right hc h.factor)) (h.low_first ht hp hf) false
  exact ⟨hz.1,hz.2,hr.1,hr.2.trans_eq (by ring)⟩

theorem packet (ht : Transport p f g) (hp : L/2 ≤ |(p:ℝ)|) (hp' : |(p:ℝ)| ≤ L)
    (hB : 0 < B) (hf : Mem ρ f) (hg : Mem ρ g)
    (hf' : Energy ρ f M) (hd : Energy ρ (g-f) (B/ν*M)) (hg' : Energy ρ g (2*M))
    (hg₁ : size ρ g ≤ 2 * size ρ f) :
    let z := solveMinus ω g
    let C := packetCost B M
    Mem (ρ-d/L) z ∧ size (ρ-d/L) z ≤ waveCost A d * C * Z ω A ν L ∧
    Mem (ρ-d/L-d/L) (solvePlus ω z) ∧
      size (ρ-d/L-d/L) (solvePlus ω z) ≤ (waveCost A d)^2 * C * (Z ω A ν L)^2 := by
  have hv := h.pos
  have hM := hf'.1
  have hC : 0 ≤ packetCost B M := by unfold packetCost; positivity
  have hs : size ρ f ≤ packetCost B M/2 * (L/ν) := by
    refine (ht.total hf' hd).trans ?_
    have hh := le_mul_of_one_le_right (show 0 ≤ 2*M by positivity) h.factor
    calc
      _ ≤ 2*M*(L/ν) + L*(4*(B/ν*M)) := add_le_add hh (by gcongr)
      _ = _ := by unfold packetCost; ring
  refine h.twice ht hp hg hg' ?_ ?_ ?_ (ht.low_input hf h.Lpos hp hv hC hs)
  · unfold packetCost
    nlinarith
  · linarith
  intro s hh
  refine (ht.low hd hp h.vl s hh).trans ?_
  unfold packetCost
  exact le_trans (show 8 * (B/ν*M) ≤ (8*B*M)/ν from le_of_eq (by ring))
    (div_le_div_of_nonneg_right (by linarith) hv.le)

end Band
end KAM.I.Strip
