import KAM.II.TransferLower
import KAM.II.TransferPolar
import KAM.II.TransferAbsorb

/-! Two explicit diagonal approximants for the normalized complex column. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

variable {M T : ℝ} {u b : Strip.Seq} {d : ℤ → ℝ}

def response (ω : ℝ) (L : ℕ) (u b : Strip.Seq) :=
  JacobiResponse ω u b (carrier (L:ℤ) u)

structure Approximation (ω r s : ℝ) (P Q L : ℕ) (u V : Strip.Seq)
    (M T A E D : ℝ) : Prop where
  member : Wiener.Mem (Wiener.weight s) V
  main : ∀ fine,
    let f := carrier (L:ℤ) u
    let x := diagonal ω P L (source L u) fine
    charge r s L x ≤ A*focus fine P L f M*gain (r-s) P Q L ∧
    gain (r-s) P Q L * projectedMass P L f ≤ D*charge r s L x
  error : ∀ fine,
    let f := carrier (L:ℤ) u
    let x := diagonal ω P L (source L u) fine
    charge r s L (V-x) ≤ E*remainder T fine P Q L f M*gain (r-s) P Q L ∧
    charge r s L V ≤ charge r s L x + charge r s L (V-x) ∧
    charge r s L x ≤ charge r s L V + charge r s L (V-x)

theorem approximation (hs : 0 ≤ s)
    (g : Frame ω w.P w.Q L (dampCost (r-s) γ) M Window.residueConstant
      (carrier (L:ℤ) u) (source L u) d)
    (hb : Total (thin L) w.P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) w.P (16*T) (b-unit))
    (hg : Mem (thin L) (source L u)) (hd : Total (thin L) w.P T (D u)) (ht : T ≤ 1/40) :
    Approximation ω r s w.P w.Q L u (response ω L u b) M T
      (mainCost s) (errorCost γ r s) (lowerCost s Window.residueConstant) := by
  let V := response ω L u b
  let X := diagonal ω w.P L (source L u)
  have hh := tiny_pos g.l
  obtain ⟨hd₀,hd₁⟩ := hd.strip
  obtain ⟨hz,hz'⟩ := hd₀.restrict (show tiny L ≤ thin L by rw [thin_eq]; linarith)
  have herr (j : Bool) : Wiener.Mem (Wiener.weight s) (V-X j) ∧
      charge r s L (V-X j) ≤ errorCost γ r s *
        remainder T j w.P w.Q L (carrier (L:ℤ) u) M * gain (r-s) w.P w.Q L := by
    have hc := g.centered_error hd.nn (by linarith) hb hn he hg j hz
      (by linarith) (hz'.trans hd₁)
    have hn₀ : (V-X j) 0 = 0 := by
      rw [Pi.sub_apply,show V 0 = 0 from JacobiResponse_zero _ _ _ _,
        show X j 0 = 0 from diagonal_zero _ _ _ _ _,sub_zero]
    obtain ⟨hm,hq⟩ := charge_bound r hs g.l hc.1 hn₀ hc.2
    exact ⟨hm,hq.trans_eq (by unfold errorCost; ring)⟩
  have hadd (j : Bool) := charge_sum (r := r) (z := V) L
    (g.diagonal_charge r hs j).1 (herr j).1 (fun i => by
      change ‖V i‖ ≤ ‖X j i‖ + ‖(V-X j) i‖
      rw [Pi.sub_apply]
      exact (le_of_eq (congrArg norm (show V i = X j i + (V i-X j i) by abel))).trans
        (norm_add_le _ _))
  refine ⟨(hadd false).1, fun j => ⟨?_,g.diagonal_lower r hs j⟩,
    fun j => ⟨(herr j).2,(hadd j).2,?_⟩⟩
  · exact (g.diagonal_charge r hs j).2.trans_eq (by unfold mainCost; ring)
  · apply (charge_sum (r := r) (z := X j) L (hadd j).1 (herr j).1 ?_).2
    intro i
    rw [Pi.sub_apply]
    exact (le_of_eq (congrArg norm (show X j i = V i - (V i-X j i) by abel))).trans
      (norm_sub_le _ _)

end Transfer
end KAM.II
