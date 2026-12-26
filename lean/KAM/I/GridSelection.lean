import KAM.I.GridDisk
import KAM.I.FitPhi

/-! A two-coordinate physical test at the Phi scale need only be produced
at indices satisfying the half-supremum condition. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Wiener (L1 X)
open Strip (K phi)
open Grid Envelope

variable {m : ℕ} {ω A t u v c C : ℝ} {F : X → X} {a : X}

/-- Data on a low ray and a physical high input. The inverse radii are
u q and v min(q,1/t). The coefficient here is of the un-divided difference. -/
def PhysicalTest (m q : ℕ) (ω A t u v c C : ℝ) (F : X → X) (a : X) : Prop :=
  let p := u*q
  let w := v*min (q:ℝ) (1/t)
  ∃ b : X, ‖b‖ ≤ 1 ∧ ∃ g : ℂ → ℂ → L1, ∃ S : Set ℂ,
    Bidisk g S (C*phi ω A (min (q:ℝ) (1/t))) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 < y → p*x ≤ 1/2 → w*y ≤ 1/2 →
      g (↑(w*y)) (↑(p*x)) = w • (F (x • a+y • b) - F (x • a)).val) ∧
    c*K ω A q ≤ (m.factorial:ℝ)*‖pairCoeff g m 0‖

theorem physical_large (hω : Irrational ω) (hb : BddAbove (Set.range (K ω A)))
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (h : ∀ q : ℕ, 2*m < q → M m (K ω A) t/2 < K ω A q * cut t q^m →
      PhysicalTest m q ω A t u v c C F a) :
    LargeTests m F a (K ω A) u v c (2*C) t := by
  intro q hq hs
  have hq' : 0 < q := by omega
  have hphi := phi_half hω hb ht hq' hs
  rw [weight_eq_M m (Strip.K_weight ω A) (fun _ hi => Strip.K_pos hω A hi) hb ht] at hs
  obtain ⟨b,hb',g,S,d,hg,hl⟩ := h q hq hs
  have hd : Bidisk g S (2*C*K ω A q) :=
    { d with
      bound := fun z hz w hw => (d.bound z hz w hw).trans
        ((mul_le_mul_of_nonneg_left hphi hC.le).trans_eq (by ring)) }
  exact ⟨b,hb',grid_from_disk (by positivity) (by positivity) hd hg hl⟩

end KAM.I.Fit
