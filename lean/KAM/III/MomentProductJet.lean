import KAM.III.MomentJets

/-! Finite product bounds for ordinary real jets at a prescribed frequency scale. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

open Finset

def Jets (d : ℕ) (U : ℝ) (f : Strip.Seq) (a : ℝ) :=
  ∀ n ≤ d, ∀ x : ℝ, |evalJet f n x| ≤ U^n*a

theorem Jets.weaken (h : Jets d U f a) (hu : 0 ≤ U) (hb : a ≤ b) : Jets d U f b :=
  fun n hn x => (h n hn x).trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hu _))

theorem Jets.extend (h : Jets d U f a) (ht : ∀ x, |evalJet f (d+1) x| ≤ U^(d+1)*a) :
    Jets (d+1) U f a := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with h₁|h₁
  · exact h₁.symm ▸ ht
  exact h _ (Nat.le_of_lt_succ h₁)

theorem Jets.nn (h : Jets d U f a) : 0 ≤ a := by
  simpa using (abs_nonneg _).trans (h 0 (Nat.zero_le _) 0)

theorem Bound.jets (h : Control d U ρ f a) (hu : 0 < U) (hr : 0 ≤ ρ) :
    Jets d (2*Real.pi*U) f a := fun _ hn x => h.physical hu hr hn x

theorem Jets.product (h : Jets d U f a) (g₁ : Jets d U g b)
    (hU : 0 ≤ U) (hr : 0 < ρ) (hf : Mem ρ f) (hg : Mem ρ g) (hrf : RealSeq f) :
    Jets d U (conv f g) (2^d*(a*b)) := by
  have ha := h.nn
  have hb := g₁.nn
  intro n hn x
  rw [evalJet_conv hr hf hg hrf]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ) * (U^n*(a*b)) := by
      refine sum_le_sum fun k hk => ?_
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (h _ (hkn.trans hn) x) (Nat.cast_nonneg _))
        (g₁ _ (le_trans (Nat.sub_le ..) hn) x) (abs_nonneg _) (by positivity)).trans_eq ?_
      have he : U^k*U^(n-k)=U^n := by rw [← pow_add,Nat.add_sub_of_le hkn]
      calc
        _ = (n.choose k:ℝ)*(U^k*U^(n-k))*(a*b) := by ring
        _ = _ := by rw [he]; ring
    _ = (2:ℝ)^n*(U^n*(a*b)) := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by positivity)).trans_eq (by ring)

end KAM.III.Moment
