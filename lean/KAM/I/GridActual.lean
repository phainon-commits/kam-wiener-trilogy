import KAM.I.GridPhysical
import KAM.I.GridCosine

/-! The two sharp leading coefficients on normalized physical disks. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open Wiener (L1 indices)
open Fit (diskCoeff pairCoeff Bidisk)

theorem pair_supported {p : ℕ} (hp : 0 < p) (x y η : ℝ) :
    Supported (indices p) (pair p x y η) := by
  intro i hi
  rw [Wiener.mem_indices] at hi
  rw [pair,if_neg (by omega),if_neg (by omega)]

def highForce (p q : ℕ) (r u v : ℝ) := pair p (1/(2*(u*q))) ((q:ℝ)^(-r)/(2*v))

variable {ω r s u v B : ℝ} {p m : ℕ} {S : Set ℂ} {g : ℂ → ℂ → L1} {G : ℂ → L1}

theorem mixed_star (hω : Irrational ω) (hs : 0 ≤ s) (hu : 0 < u) (hv : 0 < v)
    (hp : 1 < p) (hm : m ≤ p) (h : Bidisk g S B)
    (hG : SolutionDisk ω s (highForce p (p+m) r u v 0) G)
    (hline : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ U, SolutionDisk ω s (highForce p (p+m) r u v η) U ∧
      ∀ x : ℝ, 0 < x → x ≤ 1/2 → g (↑(η*x)) x = v • (U x - G x)) :
    gridConstant ω u m * K ω (r-s) (p+m) ≤ (m.factorial:ℝ)*‖pairCoeff g m 0‖ := by
  have hq : 0 < p+m := by omega
  have hd := gap_nonneg ω 1
  have hd' := gap_nonneg ω ((p:ℤ)+m)
  have h1 : (1:ℤ) ∈ indices p := by simp; omega
  have h2 : (p:ℤ) ∈ indices p := by simp
  obtain ⟨d,hdv,_,hdt⟩ := formal_front ω (p := p) (by omega) h1 h2
    (show 0 ≤ 1/(2*(u*↑(p+m:ℕ))) by positivity)
    (show 0 ≤ (↑(p+m:ℕ):ℝ)^(-r)/(2*v) by positivity) (Nat.lt_succ_self m)
  have hval := pair_identity (f := highForce p (p+m) r u v) h hω hs hG
    (pair_supported (by omega : 0 < p) _ _) hline (m := m) hdv (↑(p+m:ℕ))
  rw [show (m:ℤ)+1+(p-1)=↑(p+m:ℕ) by omega] at hdt
  have e := hdt.amplitude (by positivity)
  have hh := read_lower s (pairCoeff g m 0) hq
  rw [hval,norm_smul,Real.norm_of_nonneg hv.le] at hh
  apply (normalized_star ω r s hu hv (m := m) (p := p) hq (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hv.le
  simpa only [Nat.cast_add,Int.cast_natCast] using e

theorem ray_star (hω : Irrational ω) (hs : 0 ≤ s) (hu : 0 < u)
    (hG : SolutionDisk ω s (pair 2 u 0 0) G) (m : ℕ) :
    diskCoeff G (m+1) ≠ 0 := by
  obtain ⟨d,_,he,_⟩ := formal_front ω (p := 2) (by decide) (T := indices 2)
    (by simp) (by simp) hu.le le_rfl (Nat.lt_succ_self m)
  have hh := hG.identify hω hs (pair_supported (p := 2) (by decide) u 0 0) (m+1)
  have hd : 0 < gap ω 1 := by
    have := chord_pos hω (show (1:ℤ) ≠ 0 by decide)
    unfold gap
    positivity
  have hd' : 0 < gap ω (m+1) := by
    have := chord_pos hω (show (m:ℤ)+1 ≠ 0 by omega)
    unfold gap
    positivity
  have hpos := lt_of_lt_of_le (by positivity) (he.amplitude (by positivity))
  intro h
  change 0 < ‖formal ω (indices 2) (pair 2 u 0 0) (m+1) (m+1) (m+1)‖ at hpos
  rw [← hh,h] at hpos
  simp [read,Wiener.coeff] at hpos

end KAM.I.Jet
