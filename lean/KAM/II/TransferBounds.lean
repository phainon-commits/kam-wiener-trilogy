import KAM.II.TransferActual

noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

variable {M T A E D₀ : ℝ} {u V U : Strip.Seq}

theorem Approximation.bounds
    (g : Approximation ω r s w.P w.Q L u V M T A E D₀)
    (h : Factors A D₀ E T B) (p : Polar ω r s f L V U) (hm : 0 ≤ M)
    (hg : 0 ≤ gain (r-s) w.P w.Q L) :
    Bounds ω r s f L (gain (r-s) w.P w.Q L)
      (projectedMass w.P L (carrier (L:ℤ) u)) M ((L:ℝ)/w.Q) T B := by
  let F := carrier (L:ℤ) u
  let G := gain (r-s) w.P w.Q L
  let S := projectedMass w.P L F
  have hh (j : Bool) : charge r s L V ≤
      B*G*(focus j w.P L F M+1+spill j w.Q L M) := by
    refine h.upper hg (focus_nn hm j _ _ _) (spill_nn hm j _ _) ?_
    exact (g.error j).2.1.trans (add_le_add (g.main j).1 (g.error j).1)
  have hy : 0 ≤ pairSize ω r s f L := by unfold pairSize; positivity
  have hw (j : Bool) : G*S ≤ D₀*(pairSize ω r s f L +
      E*remainder T j w.P w.Q L F M*G) :=
    (g.main j).2.trans (mul_le_mul_of_nonneg_left ((g.error j).2.2.trans
      (add_le_add (p.lower g.member) (g.error j).1)) h.d)
  refine ⟨fun z hz => (p.upper g.member z hz).trans ?_,fun z hz =>
    (p.upper g.member z hz).trans (hh true),?_,?_⟩
  · have hb : charge r s L V ≤ B*G*(M+1+0) := hh false
    rw [add_zero,add_comm M] at hb
    exact hb
  · apply h.rough hg hm hy
    have hb : G*S ≤ D₀*(pairSize ω r s f L + E*(1+T*M+0)*G) := hw false
    rw [add_zero] at hb
    exact hb
  · exact h.lower hg (proj_nn _ _ _) (by positivity) hy (hw true)

end Transfer
end KAM.II
