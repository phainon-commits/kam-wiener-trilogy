import KAM.Supplement.CapFull

/-! Too few low observed frequencies obstruct every admissible bandwidth. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {z : ℝ}

def countSlope : ℝ := 0.000001

theorem countSlope_pos : 0 < countSlope := by norm_num [countSlope]

theorem countSlope_eq : countSlope = (10⁻¹ : ℝ)^6 := by norm_num [countSlope]

theorem log_top_of_P (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => log (p j)) atTop atTop :=
  tendsto_log_atTop.comp hp

theorem fixed_count_eventually (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) (s : ℕ) :
    ∀ᶠ j in atTop, s ≤ ⌊(10⁻¹ : ℝ)^6 * log (p j)⌋₊ := by
  have h := (log_top_of_P hp).const_mul_atTop countSlope_pos
  rw [countSlope_eq] at h
  exact (h.eventually (eventually_ge_atTop (s:ℝ))).mono fun _ hs => Nat.le_floor hs

theorem transfer_below (hu : transferLaw ω p q (fun _ => 0))
    {y : ℝ} (hy : W ≤ y) (hz : y < z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ ok : X → Prop, ok 0 →
      sampleCap ω (p j) (q j) ok (y+ε) → ∀ l : Loss, measureError l ω (p j) (q j) ok < z := by
  have he : 0 < (z-y)/2 := by linarith
  refine ⟨(z-y)/2/4,by positivity,?_⟩
  filter_upwards [hu hy he] with j hj
  intro ok ho hs l
  have hn : 0 ≤ y := le_trans (by norm_num : (0:ℝ) ≤ 6.85) (peak_lower.trans hy)
  have h := (hj ok ho hs).bound l
  rw [max_eq_left hn] at h
  linarith only [h,hz]

def obstruction (ω : ℝ) (p q : ℕ → ℕ) (z : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ (m n : ℕ), n ≤ ⌊countSlope*log (p j)⌋₊ →
    ∀ (l : Loss) (a : CountRange), countedError l a ω (p j) (q j) m n < z

theorem log_obstruction (hu : transferLaw ω p q (fun _ => 0))
    (hc : caps ω p q (fun j => few (p j) 0) W) (hz : W < z) :
    obstruction ω p q z := by
  obtain ⟨ε,he,h⟩ := transfer_below hu le_rfl hz
  filter_upwards [h,hc ε he] with j hj hc'
  intro m n hn l a
  rw [countSlope_eq] at hn
  exact hj (counted a (p j) m n) (counted_zero ..)
    (hc'.filter fun _ hg => hg.few_zero hn) l

theorem single_avoiding_caps (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hc : caps ω p q (fun j => few (p j) 0) W) :
    caps ω p q (fun j G => Sparse 1 G ∧ early (p j) (cut (p j)) G) W := by
  apply hc.mono
  filter_upwards [fixed_count_eventually hp 1] with j hj
  intro G hg
  exact (counted.of_sparse CountRange.all hg.2 hg.1 le_rfl).few_zero hj

end KAM.Supplement
