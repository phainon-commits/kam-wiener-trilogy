import KAM.Supplement.JumpInputs
import KAM.Supplement.ShiftApplication
import KAM.Supplement.VarOne

/-! All recoveries and counting estimates from common inputs. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile

namespace JumpInputs

variable {p q : ℕ → ℕ} {a : ℕ → ℝ} (h : JumpInputs ω p q a)
include h

theorem unrestricted :
    asymptoticRisk ω p q (fun _ _ => True) (fun j => max Profile.K (a j)) :=
  recover_max h.transfer h.lower h.delayed ((W_le_Zd 1).trans (Zd_le_K _))
    (fun _ => trivial) (h.full _) (unrestricted_tests h.top h.shift)

theorem sparseUpper (s : ℕ) : caps ω p q (fun _ => Sparse s) (Zsharp s) := by
  apply (h.upper s).mono
  filter_upwards [fixed_count_eventually h.top s,h.top.eventually_gt_atTop 0] with j hj hp
  intro G hg
  exact ⟨shift_lattice_of_sparse (Nat.cast_pos.mp hp) hg,
    count_sparse_mono (count_sparse_low (p j) hg) hj⟩

theorem both_sparse (s : ℕ) :
    asymptoticRisk ω p q (fun _ => Sparse s) (fun j => max (Zsharp s) (a j)) ∧
    asymptoticRisk ω p q (fun j => few (p j) s) (fun j => max (Zsharp s) (a j)) :=
  ⟨recover_max h.transfer h.lower h.delayed (W_le_Zsharp s)
     (fun _ => KAM.II.sparse_zero s) (h.sparseUpper s) (h.sparseLower s),
   recover_max h.transfer h.lower h.delayed (W_le_Zsharp s)
     (fun j => few_zero (p j) _) (h.upper s) (h.fewLower s)⟩

theorem both_single :
    asymptoticRisk ω p q (fun _ => Sparse 1) (fun j => max (Zd 1) (a j)) ∧
    asymptoticRisk ω p q (fun j G => Sparse 1 G ∧ early (p j) (cut (p j)) G)
      (fun j => max W (a j)) := by
  have hn (j : ℕ) : Sparse 1 (0:X) ∧ early (p j) (cut (p j)) 0 :=
    ⟨KAM.II.sparse_zero _,early_zero _ _⟩
  rw [← Zsharp_one_eq_Zd_one]
  exact ⟨(h.both_sparse 1).1,recover_max h.transfer h.lower h.delayed le_rfl hn
    (single_avoiding_caps h.top h.thin) (h.flat _ hn)⟩

theorem both_bands (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, inBand p m d C →
      asymptoticRisk ω p q (fun j => band (m j)) (fun j => max (Zd d) (a j)) ∧
      asymptoticRisk ω p q (fun j => early (p j) (m j)) (fun j => max (Zd d) (a j)) :=
  recovery_in_bands h.top h.transfer h.lower h.delayed h.shift h.flat h.bands d

theorem unrestricted_limit (hd : ∀ᶠ j in atTop, a j ≤ W) :
    riskLimit ω p q (fun _ _ => True) Profile.K :=
  recover_const (h.transfer_below_floor hd) h.lower ((W_le_Zd 1).trans (Zd_le_K _))
    (fun _ => trivial) (h.full _) (unrestricted_tests h.top h.shift)

theorem both_logs (hd : ∀ᶠ j in atTop, a j ≤ W) :
    (∀ z : ℝ, W < z → z < Zd 1 → logarithmic ω p q (fun j => p j-1) z) ∧
    (∀ z : ℝ, W < z → z < Profile.K → logarithmic ω p q (fun j => cut (p j)) z) :=
  ⟨fun _ hz => log_first h.top h.shift h.lower
      (log_obstruction (h.transfer_below_floor hd) h.thin hz),
    fun _ hz => log_last h.top h.shift h.lower
      (log_obstruction (h.transfer_below_floor hd) h.thin hz)⟩

theorem transitions (hd : ∀ᶠ j in atTop, a j ≤ W) {d : ℕ} {z : ℝ}
    (hp : 0 < d) (hz : Zd (d-1) < z) (hz' : z < Zd d) : logTransition ω p q d z :=
  log_transition h.top (h.transfer_below_floor hd) h.lower h.shift h.thin h.bands hp hz hz'

theorem superlog (hd : ∀ᶠ j in atTop, a j ≤ W) {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (n j:ℝ)/log (p j)) atTop atTop) (b : CountRange) :
    riskLimit ω p q (fun j => counted b (p j) (p j-1) (n j)) (Zd 1) ∧
    riskLimit ω p q (fun j => counted b (p j) (cut (p j)) (n j)) Profile.K :=
  growing_limits h.top (h.transfer_below_floor hd) h.lower h.shift h.bands h.full hn b

end JumpInputs

end KAM.Supplement
