import KAM.Supplement.CountGrowth

/-! Two-sided bandwidth laws with an arbitrary bounded outer sequence. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q m : ℕ → ℕ} {d : ℕ} {a : ℕ → ℝ}

/-- Deficit divided by t P.  The positive part permits any overshoot. -/
def edgeDeficit (P m d : ℕ) : ℝ :=
  max ((d:ℝ)*P-(m:ℝ)) 0/(rad P*(P:ℝ))

structure inBand (p m : ℕ → ℕ) (d : ℕ) (C : ℝ) : Prop where
  deficit : Tendsto (fun j => edgeDeficit (p j) (m j) d) atTop (𝓝 0)
  right : ∀ᶠ j in atTop, (m j:ℝ) ≤ ((d:ℝ)+1)*(p j:ℝ) - C*rad (p j)*(p j:ℝ)

theorem deficit_small (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hm : Tendsto (fun j => edgeDeficit (p j) (m j) d) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, (d:ℝ)*(p j:ℝ)-(m j:ℝ) ≤ c*rad (p j)*(p j:ℝ) := by
  filter_upwards [hp.eventually_gt_atTop 0,hm.eventually (eventually_le_nhds hc)] with j hj hh
  rw [mul_assoc]
  exact (le_max_left _ _).trans ((div_le_iff₀ (mul_pos (rad_pos (Nat.cast_pos.mp hj)) hj)).mp hh)

theorem early_tests_of_deficit (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hw : ∀ ok, (∀ j, ok j 0) → testsBelow ω p q ok W)
    (hm : Tendsto (fun j => edgeDeficit (p j) (m j) d) atTop (𝓝 0)) :
    testsBelow ω p q (fun j => early (p j) (m j)) (Zd d) := by
  by_cases h : 0 < d
  · intro x hx
    obtain ⟨c,_,hc,_,hr⟩ := hs d h x hx
    filter_upwards [hr,deficit_small hp hm hc] with j hj hj'
    exact hj _ hj' _ (fun _ he _ => he)
  rw [Nat.eq_zero_of_not_pos h,Zd_zero]
  exact hw _ (fun _ => early_zero _ _)

theorem recovery_in_bands (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (ht : transferLaw ω p q a) (hl : lowerLaw ω p q) (hd : delayTests ω p q a)
    (hs : shiftLaw ω p q) (hw : ∀ ok, (∀ j, ok j 0) → testsBelow ω p q ok W)
    (hb : bandLaw ω p q) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, inBand p m d C →
      asymptoticRisk ω p q (fun j => band (m j)) (fun j => max (Zd d) (a j)) ∧
      asymptoticRisk ω p q (fun j => early (p j) (m j)) (fun j => max (Zd d) (a j)) := by
  obtain ⟨C,hC,hB⟩ := hb d
  refine ⟨C,hC,?_⟩
  intro m hm
  have hc : caps ω p q (fun j => band (m j)) (Zd d) := by
    intro ε he
    filter_upwards [hB ε he,hm.right] with j hj he'
    exact hj _ he'
  have hr := early_tests_of_deficit hp hs hw hm.deficit
  have hs' : testsBelow ω p q (fun j => band (m j)) (Zd d) := by
    intro x hx
    exact (hr x hx).mono (fun _ hh => hh.mono fun _ hg => hg.1)
  exact ⟨recover_max ht hl hd (W_le_Zd _) (fun _ => band_zero _) hc hs',
    recover_max ht hl hd (W_le_Zd _) (fun _ => early_zero _ _)
      (hc.mono (Eventually.of_forall fun _ _ h => h.1)) hr⟩

end KAM.Supplement
