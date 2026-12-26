import KAM.I.JacobiWaveCoupling
import KAM.I.FitPhi
import KAM.I.JetTest
import KAM.I.JacobiIdentification

/-! Real finite-prefix solution and directional column, both in weighted
Wiener coordinates. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X proj)

def column (ω r s : ℝ) (f H : X) : X :=
  deriv (fun y : ℝ => Shell.actual ω r s (f + y • H)) 0

def axis (ω r s : ℝ) (f : X) : Strip.Seq :=
  Jet.unpack s (Shell.actual ω r s f)

theorem force_of_proj {L : ℕ} {f : X} (r : ℝ) (hf : proj L f = f) :
    Newton.Force (Jet.unpack r f) := by
  have hs := Jet.proj_support r L f
  rw [hf] at hs
  exact Newton.finite_force hs (Jet.unpack_real r f).1

theorem dyadic_after {L : ℕ} (hL : 0 < L) :
    ∃ n : ℕ, L ≤ Fit.size n ∧ (Fit.size n:ℝ) ≤ 2*L := by
  have hl : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  obtain ⟨n,hn,hm⟩ := Fit.choose_cutoff (t := 1) zero_lt_one hl
  rw [one_mul] at hn hm
  exact ⟨n+1,Nat.cast_le.mp hm.le,by rw [Fit.size_step]; linarith⟩

theorem proj_embed {M N : ℕ} (h : M ≤ N) (x : X) :
    proj N (proj M x) = proj M x := by
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [Wiener.proj_apply]
  split
  · rfl
  · rename_i hi
    rw [if_neg (fun hm => hi (hm.trans h))]

end KAM.II
