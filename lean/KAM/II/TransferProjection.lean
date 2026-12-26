import KAM.II.TransferCount
import KAM.II.EnvelopeProjection

/-! Bounds on the supremum in the projected recovery formula. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)

variable {ok : X → Prop} {t B : ℝ}

def projectedScores (r s : ℝ) (ok : X → Prop) (t : ℝ) : Set ℝ :=
  insert (rho ω (r-s) N) {z : ℝ | ∃ g : X, ∃ L : ℕ,
    Recovery.observed (proj N) ok t g ∧ N < L ∧ L ≤ w.Q ∧
    z = (1-‖g‖/t) * gain (r-s) w.P w.Q L *
      projectedMass w.P L (carrier (L:ℤ) (axis ω r s g))}

theorem projection_le (hb : rho ω (r-s) N ≤ B)
    (he : ∀ (g : X) (L : ℕ), Recovery.observed (proj N) ok t g → N < L → L ≤ w.Q →
      (1-‖g‖/t) * gain (r-s) w.P w.Q L *
        projectedMass w.P L (carrier (L:ℤ) (axis ω r s g)) ≤ B) :
    w.projection r s ok t ≤ B := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro z hz
  rcases hz with rfl | ⟨g,L,hg,hL,hq,rfl⟩
  · exact hb
  exact he g L hg hL hq

theorem projected_count (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : t ≤ Shell.small τ C r) (hf : ‖f‖ ≤ t) (hp : proj N f = f)
    (hL : N < L) :
    projectedMass w.P L (carrier (L:ℤ) (axis ω r s f)) ≤ 2*(L:ℝ)/w.P+1 := by
  have hl := Nat.zero_lt_of_lt hL
  have he : proj L f = f :=
    (congrArg (proj L) hp.symm).trans ((proj_embed hL.le f).trans hp)
  have hu := (finite_prefix h a.irr a.out hl (hf.trans ht) he).1
  exact Transfer.projected_count w.u.hq L
    (Transfer.carrier_row hu.mem (Jet.unpack_real _ _).2 (by positivity) L)

theorem projected_bdd (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) (ok : X → Prop) :
    BddAbove (w.projectedScores r s ok t) := by
  let b (j : Fin (w.Q+1)) :=
    gain (r-s) w.P w.Q j.val * (2*(j.val:ℝ)/w.P+1)
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max (rho ω (r-s) N) B,?_⟩
  intro z hz
  rcases hz with rfl | ⟨g,L,hg,hL,hq,rfl⟩
  · exact le_max_left _ _
  apply le_max_of_le_right
  apply le_trans _ (hB (Set.mem_range_self (f := b) ⟨L,Nat.lt_succ_of_le hq⟩))
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hL)
  have hp := (gain_pos w.Ppos w.Qpos hl (r-s)).le
  exact mul_le_mul (mul_le_of_le_one_left hp
    (sub_le_self _ (div_nonneg (norm_nonneg g) ht.le)))
    (w.projected_count a h hs hg.1 hg.2.2 hL) (Transfer.proj_nn _ _ _) hp

theorem le_projection (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r)
    (hg : Recovery.observed (proj N) ok t g) (hL : N < L) (hq : L ≤ w.Q) :
    (1-‖g‖/t) * gain (r-s) w.P w.Q L *
      projectedMass w.P L (carrier (L:ℤ) (axis ω r s g)) ≤ w.projection r s ok t :=
  le_csSup (w.projected_bdd a h ht hs ok) (Or.inr ⟨g,L,hg,hL,hq,rfl⟩)

theorem rho_projection (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) (ok : X → Prop) :
    rho ω (r-s) N ≤ w.projection r s ok t :=
  le_csSup (w.projected_bdd a h ht hs ok) (Or.inl rfl)

end Window
end KAM.II
