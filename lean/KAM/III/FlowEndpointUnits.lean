import KAM.III.FlowJetData

/-! Uniform constants for the fast endpoint derivatives in physical coordinates. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice


variable {V p : ℝ}

def chartCost := (2*Real.pi)^7 * seventhCost
def basicCost (k : ℕ) := 4*(2*Real.pi)^k*oscillationCost
def endpointCost := max 1 (max chartCost (max (Slow.constant 2)
  (max (4096^4*Slow.constant 3) (max (basicCost 2) (basicCost 3)))))

theorem endpointCost_ge : 1 ≤ endpointCost := le_max_left _ _

theorem endpoint_costs : chartCost ≤ endpointCost ∧ Slow.constant 2 ≤ endpointCost ∧
    4096^4*Slow.constant 3 ≤ endpointCost ∧ basicCost 2 ≤ endpointCost ∧
    basicCost 3 ≤ endpointCost := by
  have h : max chartCost (max (Slow.constant 2)
    (max (4096^4*Slow.constant 3) (max (basicCost 2) (basicCost 3)))) ≤ endpointCost :=
    le_max_right _ _
  simpa only [max_le_iff] using h

theorem fast_scale_seven (hp : 1 ≤ p) (hv : 0 < V) (hu : V^2 ≤ p)
    (ht : 0 < t) (ht' : t ≤ 1) (hn : n ≤ 5) :
    frequency V ^ (n+2) * (seventhCost*p^2*High.gamma p t) ≤
      endpointCost*V^n*p^(0.4950501:ℝ) := by
  have hc := seventhCost_pos
  have h₁ := Under.gamma hp ht.le ht'
  have h₂ := pow_le_pow_right₀ (by linarith [Real.two_le_pi] : (1:ℝ) ≤ 2*Real.pi)
    (by omega : n+2 ≤ 7)
  have hp' := zero_lt_one.trans_le hp
  calc
    _ = ((2*Real.pi)^(n+2)*seventhCost)*V^n*(V^2*p^2*High.gamma p t) := by
      rw [frequency,mul_pow,pow_add V]
      ring
    _ ≤ endpointCost*V^n*(p*p^2*p^(-2.5049499:ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_right hu (sq_nonneg p))
          h₁.le h₁.nn (by positivity)) (mul_nonneg (by positivity) h₁.nn)
            (mul_nonneg (zero_le_one.trans endpointCost_ge) (by positivity))
      exact (mul_le_mul_of_nonneg_right h₂ hc.le).trans endpoint_costs.1
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_one p, Real.rpow_one p]
      conv_lhs => rhs; lhs; lhs; rw [← Real.rpow_one p]
      rw [← Real.rpow_add hp',← Real.rpow_add hp']
      norm_num

theorem first_small (b : Threshold p) (hv : Under p V 0.5) (ht : 0 < t) (ht' : t ≤ 1) :
    frequency V ^ 1 * chartRate p t ≤ 1/2 := by
  have hn := b.fee (by positivity : (0:ℝ) ≤ 2*Real.pi) (by linarith [Real.pi_lt_four])
  have hl := (b.two.mul ((hn.mul hv).mul (b.chart ht.le ht'))).small (by norm_num [slack])
  rw [frequency,pow_one]
  linarith

end KAM.III.Flow
