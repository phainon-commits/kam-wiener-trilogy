import KAM.Supplement.CountEdges

/-! The logarithmic window and the wider strip where no budget can suffice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {z : ℝ} {d : ℕ}

def bandLaw (ω : ℝ) (p q : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ) ≤ ((d:ℝ)+1)*(p j:ℝ) - C*rad (p j)*(p j:ℝ) →
      sampleCap ω (p j) (q j) (band m) (Zd d+ε)

def logTransition (ω : ℝ) (p q : ℕ → ℕ) (d : ℕ) (z : ℝ) : Prop :=
  ∃ c C B : ℝ, 0 < c ∧ c < C ∧ 0 < B ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
    ((m:ℝ) ≤ (d:ℝ)*(p j:ℝ) - C*rad (p j)*(p j:ℝ) →
      ∀ (l : Loss) (a : CountRange), nu l a ω (p j) (q j) m z = ⊤) ∧
    ((d:ℝ)*(p j:ℝ)-c*rad (p j)*(p j:ℝ) ≤ (m:ℝ) →
      ∀ (l : Loss) (a : CountRange),
        logBounds (p j) (nu l a ω (p j) (q j) m z) countSlope B)

theorem too_narrow (hu : transferLaw ω p q (fun _ => 0)) (hb : bandLaw ω p q)
    (hd : 0 < d) (hz : Zd (d-1) < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ) ≤ (d:ℝ)*(p j:ℝ) - C*rad (p j)*(p j:ℝ) →
      ∀ (l : Loss) (a : CountRange), nu l a ω (p j) (q j) m z = ⊤ := by
  obtain ⟨ε,hε,ht⟩ := transfer_below hu (W_le_Zd _) hz
  obtain ⟨C,hC,h⟩ := hb (d-1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h ε hε,ht] with j hj ht'
  intro m hm l a
  have hd' : ((d-1:ℕ):ℝ)+1 = (d:ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  rw [hd'] at hj
  exact countMin_infinite.mpr fun n =>
    ht' (counted a (p j) m n) (counted_zero ..) ((hj m hm).filter fun _ hg => hg.1.1) l

theorem log_transition (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (ht : transferLaw ω p q (fun _ => 0)) (hl : lowerLaw ω p q)
    (hs : shiftLaw ω p q) (hc : caps ω p q (fun j => few (p j) 0) W)
    (hb : bandLaw ω p q) (hd : 0 < d) (hz : Zd (d-1) < z) (hz' : z < Zd d) :
    logTransition ω p q d z := by
  obtain ⟨C,hC,h₁⟩ := too_narrow ht hb hd hz
  have hW := (W_le_Zd _).trans_lt hz
  obtain ⟨c,B,hc',hB,h₂⟩ := shifted_count_bound hp hs hl (log_obstruction ht hc hW) hd hz'
  refine ⟨c,C+c,B,hc',by linarith,hB,?_⟩
  filter_upwards [h₁,h₂,hp.eventually_gt_atTop 0] with j hj hk hp'
  intro m
  constructor
  · intro hm
    refine hj m (hm.trans (sub_le_sub_left ?_ _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+c)
        (rad_pos (Nat.cast_pos.mp hp')).le) hp'.le
  · intro hm
    exact hk m (by linarith only [hm])

end KAM.Supplement
