import KAM.Supplement.CountThin

/-! A uniform logarithmic upper and lower budget in the shifted window. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {z : ℝ} {d : ℕ}

def shiftLaw (ω : ℝ) (p q : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ z : ℝ, z < Zd d →
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
    (d:ℝ)*(p j:ℝ)-(m:ℝ) ≤ c*rad (p j)*(p j:ℝ) →
    ∀ ok : X → Prop, (∀ G : X, early (p j) m G → Sparse ⌈K*log (p j)⌉₊ G → ok G) →
    pairGap ω (p j) (q j) ok z

theorem shifted_budget_lower (hs : shiftLaw ω p q) (hl : lowerLaw ω p q)
    (hd : 0 < d) (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ (m n : ℕ),
      (d:ℝ)*(p j:ℝ)-(m:ℝ) ≤ c*rad (p j)*(p j:ℝ) →
      ⌈K*log (p j)⌉₊ ≤ n → ∀ (l : Loss) (a : CountRange),
      z ≤ countedError l a ω (p j) (q j) m n := by
  obtain ⟨c,K,hc,hK,h⟩ := hs d hd z hz
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [h,hl] with j hj hl'
  intro m n hm hn l a
  have hh := hj m hm (counted a (p j) m n) (fun _ he hg => counted.of_sparse a he hg hn)
  exact (hl' _ _ (counted_zero ..) hh).bound l

def logarithmic (ω : ℝ) (p q m : ℕ → ℕ) (z : ℝ) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ j in atTop, ∀ (l : Loss) (a : CountRange),
    logBounds (p j) (nu l a ω (p j) (q j) (m j) z) b B

theorem shifted_count_bound (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hl : lowerLaw ω p q) (ho : obstruction ω p q z)
    (hd : 0 < d) (hz : z < Zd d) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(p j:ℝ)-(m:ℝ) ≤ c*rad (p j)*(p j:ℝ) →
      ∀ (l : Loss) (a : CountRange),
        logBounds (p j) (nu l a ω (p j) (q j) m z) countSlope B := by
  obtain ⟨c,K,hc,hK,h⟩ := shifted_budget_lower hs hl hd hz
  refine ⟨c,K+1,hc,by positivity,?_⟩
  filter_upwards [h,ho,(log_top_of_P hp).eventually (eventually_ge_atTop 1)]
    with j hj ho' hp'
  intro m hm l a
  exact countMin_log hp' (fun n hn => ho' m n hn l a)
    (hj m _ hm le_rfl l a) hK.le

end KAM.Supplement
