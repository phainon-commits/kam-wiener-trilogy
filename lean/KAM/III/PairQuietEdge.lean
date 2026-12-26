import KAM.III.PairQuietBootstrap

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux KAM.II KAM.III.Flow
open Wiener (X proj)

theorem Realization.edge_apriori {ω ρ R M N G D : ℝ} {hw : Irrational ω}
    (h : Realization hw) (j : ℕ) {F u ξ v : Seq} {H : ℂ → ℂ}
    (hρ : 0 < ρ) (hg : Flow.Guard (blocks j).P.curr ρ)
    (p : Flow.Path ω F u ξ v ρ R H) (a : Flow.Anchor ω F u R M N)
    (hx : Mem (ρ+ρ) ξ) (hb : size (ρ+ρ) ξ ≤ D)
    (hH : ∀ z ∈ tube ρ, ‖H z‖ ≤ G) :
    let E := size ρ (Flow.edge ω ξ)
    let P := ((blocks j).P.curr:ℝ)
    E ≤ Flow.invCost*P*(2*G+4*M*E^2)+E/4+P⁻¹*(2*D) := by
  let E := size ρ (Flow.edge ω ξ)
  let P := ((blocks j).P.curr:ℝ)
  have hP : 0 < P := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hx' := Flow.edge_mem ω hx
  have he := Flow.edge_mem ω p.box.mem
  have hCur := a.current_mem p.box
  have hs := a.source_mem p.box
  have hSub : Flow.current ω u ξ - Flow.edge ω ξ =
      conv (Flow.pair ω u ξ-unit) (Flow.edge ω ξ) := by
    rw [(a.pair_bound p.box).1.sub_conv (unit_mem ρ) he.1 hρ.le,
      show conv unit (Flow.edge ω ξ) = Flow.edge ω ξ by exact unit_conv _]
    rfl
  have hCE : size ρ (Flow.current ω u ξ-Flow.edge ω ξ) ≤ E/4 := by
    rw [hSub]
    have hh := (a.pair_bound p.box)
    exact (((hh.1.sub (unit_mem ρ)).1.product he.1 hρ.le).2.trans
      (mul_le_mul_of_nonneg_right hh.2.1 (size_nonneg ..))).trans_eq (by unfold E; ring)
  have hsB (z : ℂ) (hz : z ∈ tube ρ) : ‖eval (Flow.source ω u ξ) z‖ ≤ 2*G+4*M*E^2 := by
    obtain ⟨h₁,h₂⟩ := a.rem_cost p.box (show size ρ (Flow.edge ω ξ) ≤ E from le_rfl) hz
    have hsa := a.slope_bound p.box
    have hs₀ := (hsa.1.eval_bound hz).trans hsa.2.1
    rw [p.identity a hz,norm_mul]
    calc
      _ ≤ 2*(G+M*E^2+M*E^2) :=
        mul_le_mul hs₀ ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
          (add_le_add (hH z hz) h₁)) h₂)) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have ht := Flow.restrict_tail hx'.1 hP hg
  have htail := ht.2.trans (mul_le_mul_of_nonneg_left
    (hx'.2.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) (inv_nonneg.mpr hP.le))
  have hjoin := Flow.join_bound (P := (blocks j).P.curr) (Flow.edge_mean ω ξ)
    hCur (he.1.sub hCur).1 ht.1
  rw [Flow.size_rev ρ (Flow.edge ω ξ) (Flow.current ω u ξ)] at hjoin
  exact hjoin.trans (add_le_add (add_le_add (h.prefix_inverse j hρ rfl hs hsB) hCE) htail)

end KAM.III.History
