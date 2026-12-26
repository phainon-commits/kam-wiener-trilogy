import KAM.III.CellFarSum

/-! Cost of dropping the far shifts while keeping every sign among the near shifts. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem Chunk.drop_far (J : Chunk U) (s : Scale P U L l w) (hv : J.valid P l w G D)
    (h : Signal P H G B) (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hC : 1 ≤ C)
    (hf : Away J P D G B C w) (hν : ν ∈ range D) :
    J.charge A H P ν ≤ (P:ℝ)^(-0.119:ℝ) +
      ‖∑ j ∈ nearby P U ν C w, ∑ n ∈ pairs J.members ν, J.arc.integral A H P ν j n‖ := by
  have hp := s.toLarge
  have hk := (Nat.cast_le (α:=ℝ)).mpr (card_le_card
    (show pairs J.members ν ⊆ J.members from filter_subset ..))
  rw [charge,J.arc.grid A H s.pos s.mesh hv.1 ha.cont h.cont ha.bound,
    ← sum_sdiff (nearby_subset (P:=P) (U:=U) (ν:=ν) (C:=C) (w:=w))]
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  rw [sum_comm]
  refine (norm_sum_le ..).trans ?_
  refine (hp.sum (hk.trans hv.2.2.2.1) (b:=-0.55) ?_).trans (hp.raise (by norm_num))
  intro n hn
  exact (norm_sum_le ..).trans (far_sum s h ha hm hC
    (fun j hj => hf ν hν j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2 n hn))

theorem drop_far (s : Scale P U L l w) (hv : Valid T J P l w G D)
    (h : Signal P H G B) (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hC : 1 ≤ C)
    (hf : ∀ i ∈ T, Away (J i) P D G B C w) (hν : ν ∈ range D) :
    (∑ i ∈ T, (J i).charge A H P ν) ≤ (P:ℝ)^(-0.04:ℝ) + nearSum T J A H P ν C w := by
  refine (sum_le_sum (fun i hi => (J i).drop_far s (hv.2 i hi) h ha hm hC (hf i hi) hν)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  have hp := s.toLarge
  exact (hp.sum hv.1 (b:=-0.119) (fun i _ => le_rfl)).trans (hp.raise (by norm_num))

end KAM.III.Cells
