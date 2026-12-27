import KAM.Supplement.CountBand

/-! Shifted tests for superlogarithmic budgets and unrestricted recovery. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q m n : ℕ → ℕ} {d : ℕ}

theorem dominates_log (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hn : Tendsto (fun j => (n j:ℝ)/log (p j)) atTop atTop) (K : ℝ) :
    ∀ᶠ j in atTop, ⌈K*log (p j)⌉₊ ≤ n j := by
  filter_upwards [hn.eventually (eventually_ge_atTop K),(log_top_of_P hp).eventually_gt_atTop 0]
    with j hj hlog
  exact Nat.ceil_le.mpr ((le_div_iff₀ hlog).mp hj)

theorem growing_tests (a : CountRange)
    (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hn : Tendsto (fun j => (n j:ℝ)/log (p j)) atTop atTop)
    (hd : 0 < d) (hm : ∀ c : ℝ, 0 < c → ∀ᶠ j in atTop,
      (d:ℝ)*(p j:ℝ)-(m j:ℝ) ≤ c*rad (p j)*(p j:ℝ)) :
    testsBelow ω p q (fun j => counted a (p j) (m j) (n j)) (Zd d) := by
  intro x hx
  obtain ⟨c,K,hc,_,h⟩ := hs d hd x hx
  filter_upwards [dominates_log hp hn K,hm c hc,h] with j hK hm' hj
  exact hj (m j) hm' _ (fun _ he hS => counted.of_sparse a he hS hK)

theorem growing_last_tests (a : CountRange)
    (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) (hn : Tendsto (fun j => (n j:ℝ)/log (p j)) atTop atTop) :
    testsBelow ω p q (fun j => counted a (p j) (cut (p j)) (n j)) Profile.K := by
  intro x hx
  obtain ⟨d,hd,hz⟩ := degree_past hx
  exact growing_tests (m:=fun j => cut (p j)) a hp hs hn hd (fun _ hc => outer_offset hp d hc)
    x hz

theorem unrestricted_tests (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hs : shiftLaw ω p q) : testsBelow ω p q (fun _ _ => True) Profile.K := by
  intro x hx
  obtain ⟨d,hd,hz⟩ := degree_past hx
  obtain ⟨c,_,hc,_,h⟩ := hs d hd x hz
  filter_upwards [h,outer_offset hp d hc] with j hj ho
  exact hj (cut (p j)) ho _ (fun _ _ _ => trivial)

theorem first_counted_caps (a : CountRange) (n : ℕ → ℕ)
    (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hb : bandLaw ω p q) :
    caps ω p q (fun j => counted a (p j) (p j-1) (n j)) (Zd 1) := by
  obtain ⟨C,_,hC⟩ := hb 1
  have hr := (radius_zero hp).const_mul C
  rw [mul_zero] at hr
  intro ε hε
  filter_upwards [hC ε hε,hr.eventually (eventually_le_nhds zero_lt_one)] with j hj hc
  have hm : ((p j-1:ℕ):ℝ) ≤ ((↑(1:ℕ):ℝ)+1)*(p j:ℝ) - C*rad (p j)*(p j:ℝ) := by
    refine (Nat.cast_le.mpr (Nat.sub_le (p j) 1)).trans ?_
    rw [Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (p j))]
  exact (hj _ hm).filter fun _ hg => hg.1.1

theorem growing_limits (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (ht : transferLaw ω p q (fun _ => 0)) (hl : lowerLaw ω p q)
    (hs : shiftLaw ω p q) (hb : bandLaw ω p q)
    (hk : ∀ ok, caps ω p q ok Profile.K)
    (hn : Tendsto (fun j => (n j:ℝ)/log (p j)) atTop atTop)
    (a : CountRange) :
    riskLimit ω p q (fun j => counted a (p j) (p j-1) (n j)) (Zd 1) ∧
    riskLimit ω p q (fun j => counted a (p j) (cut (p j)) (n j)) Profile.K := by
  have h₁ := W_le_Zd 1
  have h₂ := h₁.trans (Zd_le_K _)
  exact ⟨recover_const ht hl h₁ (fun _ => counted_zero ..) (first_counted_caps a n hp hb)
      (growing_tests (m:=fun j => p j-1) a hp hs hn (by decide : 0 < 1)
        (fun _ hc => first_offset hp hc)),
    recover_const ht hl h₂ (fun _ => counted_zero ..) (hk _) (growing_last_tests a hp hs hn)⟩

end KAM.Supplement
