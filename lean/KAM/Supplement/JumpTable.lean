import KAM.Supplement.JumpCases
import KAM.Supplement.JumpOffset
import KAM.Supplement.WideLower

/-! Observation classes in the table of leading constants. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} {p q : ℕ → ℕ} {a : ℕ → ℝ}

/-- Exactly the allowed positive sites P,2P,...,dP, with any subset active. -/
def initialMultiples (P d : ℕ) (G : X) : Prop :=
  band (d*P) G ∧ ∀ k : ℤ, ¬(P:ℤ) ∣ k → G.val k = 0

theorem initial_multiples_zero (P d : ℕ) : initialMultiples P d 0 :=
  ⟨band_zero _,by simp⟩

theorem multiples_tests (h : WidePairs hw) (d : ℕ) :
    testsBelow ω h.P h.Q (fun j => initialMultiples (h.P j) d) (Zd d) := by
  obtain ⟨n,k,hk⟩ := h.exists_ready_aligned
  have ht := lattice_band_testsR k (d:=d) (fun j => initialMultiples (k.P j) d)
    (Eventually.of_forall fun _ _ hb hh => ⟨hb,hh⟩)
  intro x hx
  refine (WidePairs.drop_eventually_iff n _).mp ?_
  filter_upwards [ht x hx] with j hj
  obtain ⟨_,_,_,hp,hq⟩ := hk j
  rw [← hp,← hq]
  exact hj

theorem multiples_caps (h : JumpInputs ω p q a) (d : ℕ) :
    caps ω p q (fun j => initialMultiples (p j) d) (Zd d) := by
  obtain ⟨C,_,hb⟩ := h.bands d
  have hr := (radius_zero h.top).const_mul C
  rw [mul_zero] at hr
  intro ε hε
  filter_upwards [hb ε hε,hr.eventually (eventually_le_nhds zero_lt_one)] with j hj hc
  have hm : ((d*p j:ℕ):ℝ) ≤ ((d:ℝ)+1)*(p j:ℝ)-C*rad (p j)*(p j:ℝ) := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (p j))]
  exact (hj _ hm).filter (fun _ hg => hg.1)

theorem JumpInputs.first_band (h : JumpInputs ω p q a) :
    asymptoticRisk ω p q (fun j => band (p j-1)) (fun j => max (Zd 1) (a j)) := by
  apply recover_max h.transfer h.lower h.delayed (W_le_Zd _) (fun _ => band_zero _)
  · obtain ⟨C,_,hb⟩ := h.bands 1
    have hr := (radius_zero h.top).const_mul C
    rw [mul_zero] at hr
    intro ε hε
    filter_upwards [hb ε hε,hr.eventually (eventually_le_nhds zero_lt_one)] with j hj hc
    apply hj
    refine (Nat.cast_le.mpr (Nat.sub_le (p j) 1)).trans ?_
    rw [Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (p j))]
  · intro x hx
    obtain ⟨c,_,hc,_,ht⟩ := h.shift 1 (by decide) x hx
    filter_upwards [ht,first_offset h.top hc] with j hj hm
    exact hj _ hm _ (fun _ hg _ => hg.1)

theorem JumpInputs.first_single (h : JumpInputs ω p q a) :
    asymptoticRisk ω p q (fun j G => Sparse 1 G ∧ band (p j-1) G)
      (fun j => max W (a j)) := by
  have h₀ (j : ℕ) : Sparse 1 (0:X) ∧ band (p j-1) 0 :=
    ⟨KAM.II.sparse_zero _,band_zero _⟩
  apply recover_max h.transfer h.lower h.delayed le_rfl h₀ _ (h.flat _ h₀)
  apply h.thin.mono
  filter_upwards [fixed_count_eventually h.top 1,h.top.eventually_gt_atTop 0] with j hj hp
  intro G hg
  have he : early (p j) (p j-1) G := ⟨hg.2,count_before (Nat.cast_pos.mp hp) hg.2⟩
  exact (counted.of_sparse CountRange.all he hg.1 le_rfl).few_zero hj

theorem JumpInputs.without_multiples (h : JumpInputs ω p q a) :
    asymptoticRisk ω p q (fun j => early (p j) (cut (p j)))
      (fun j => max Profile.K (a j)) := by
  apply recover_max h.transfer h.lower h.delayed ((W_le_Zd 1).trans (Zd_le_K _))
    (fun _ => early_zero _ _) (h.full _)
  intro x hx
  obtain ⟨d,hd,hz⟩ := degree_past hx
  obtain ⟨c,_,hc,_,ht⟩ := h.shift d hd x hz
  filter_upwards [ht,outer_offset h.top d hc] with j hj ho
  exact hj (cut (p j)) ho _ (fun _ he _ => he)

theorem JumpInputs.far_below (h : JumpInputs ω p q a) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ j in atTop, (m j:ℝ) ≤ (p j:ℝ)-C*rad (p j)*(p j:ℝ)) →
      asymptoticRisk ω p q (fun j => band (m j)) (fun j => max W (a j)) := by
  obtain ⟨C,hC,hb⟩ := h.both_bands 0
  refine ⟨C,hC,fun m hm => ?_⟩
  have hh : inBand p m 0 C := by
    constructor
    · have hz : (fun j => edgeDeficit (p j) (m j) 0) = fun _ => 0 := by
        funext j
        simp [edgeDeficit]
      rw [hz]
      exact tendsto_const_nhds
    · simpa only [Nat.cast_zero,zero_add,one_mul] using hm
  simpa only [Zd_zero] using (hb m hh).1

theorem fixed_max_limit {ok : ℕ → X → Prop} {z : ℝ}
    (hd : ∀ᶠ j in atTop, a j ≤ W) (hz : W ≤ z)
    (hr : asymptoticRisk ω p q ok (fun j => max z (a j))) :
    riskLimit ω p q ok z := by
  apply asymptoticRisk.const
  constructor
  · refine hr.1.congr' ?_
    filter_upwards [hd] with j hj
    rw [max_eq_left (hj.trans hz)]
  · refine hr.2.congr' ?_
    filter_upwards [hd] with j hj
    rw [max_eq_left (hj.trans hz)]

end KAM.Supplement
