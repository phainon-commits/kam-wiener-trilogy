import KAM.III.CellWave
import KAM.III.CellRowCount

/-! A masked cell block and one arc, with uniform power bounds for summation. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}


structure Chunk (U : ℕ) where
  arc : Arc U
  members : Finset ℤ
  cover : Finset ℤ

namespace Chunk

def valid (J : Chunk U) (p l w : ℝ) (G : ℝ → ℝ) (D : ℕ) :=
  J.members ⊆ cells U ∧
  (∀ k ∈ range D, J.members.map (shiftEmbedding k) ⊆ J.cover) ∧
  (J.cover.card:ℝ) ≤ p^(0.430001:ℝ) ∧ (J.members.card:ℝ) ≤ p^(0.430001:ℝ) ∧
  Span J.arc p l w G J.members

variable (J : Chunk U)

def kept (p : ℝ) (G : ℝ → ℝ) (R : Finset ℤ) := J.arc.rowsOn p G J.members R
def valueAt (A H : ℝ → ℝ) (P : ℕ) (i : ℤ) :=
  ∑ n ∈ J.members, moment (J.arc.trace A H n) ((P:ℤ)*i)
def charge (A H : ℝ → ℝ) (P : ℕ) (ν : ℕ) :=
  ‖corr P J.members (J.arc.line A H J.members) ν‖
def keptMass (A H G : ℝ → ℝ) (P : ℕ) (R : Finset ℤ) :=
  ∑ i ∈ J.kept P G R, ‖J.valueAt A H P i‖

theorem excluded (s : Scale P U L l w) (hv : J.valid P l w G D)
    (h : Signal P H G B) (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.52:ℝ))
    (hR : (R.card:ℝ) ≤ (P:ℝ)^(0.516:ℝ)) :
    (∑ i ∈ R, ‖J.valueAt A H P i‖) ≤ J.keptMass A H G P R + (P:ℝ)^(-0.16:ℝ) := by
  have hg := s.toLarge
  have hk : J.kept P G R ⊆ R := fun i hi => (J.arc.row_mem.mp hi).1
  rw [← sum_sdiff hk, add_comm]
  apply add_le_add le_rfl
  have hd := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (sdiff_subset (s:=R) (t:=J.kept P G R)))
  refine (hg.sum (hd.trans hR) (b:=0.430001+ -1.11) ?_).trans (hg.raise (by norm_num))
  intro i hi
  obtain ⟨hir,hik⟩ := mem_sdiff.mp hi
  have hn : ¬ J.arc.possible P G J.members i :=
    fun h' => hik (J.arc.row_mem.mpr ⟨hir,h'⟩)
  exact (norm_sum_le ..).trans
    (hg.sum hv.2.2.2.1 (fun n hn' => J.arc.omit_moment s h ha hm hv.1 hn' hn))

theorem mean_energy (s : Scale P U L l w) (hv : J.valid P l w G D)
    (hd : 0 < D) (h : Signal P H G B) (ha : Weight A M) (R : Finset ℤ) :
    (P:ℝ)*(J.keptMass A H G P R)^2 ≤
      (P:ℝ)^(rowExp l w+0.430002) *
        ((∑ ν ∈ range D, J.charge A H P ν)/D) := by
  have hrow := rows s.pos hd (J.arc.line_field A H J.members ha.cont h.cont ha.bound)
    (fun i hi x => if_neg hi) hv.2.1 (J.kept P G R)
  have he (i : ℤ) :
      (∑ n ∈ J.members, moment (J.arc.line A H J.members n) ((P:ℤ)*i)) = J.valueAt A H P i := by
    refine sum_congr rfl fun n hn => ?_
    unfold Arc.line
    simp only [if_pos hn]
  simp_rw [he] at hrow
  rw [← mul_assoc] at hrow
  have h₁ := J.arc.row_count s hv.2.2.2.2 R
  have h₂ := ((s.toLarge.power 0.430001).lower (Nat.cast_nonneg _) hv.2.2.1)
  have h₃ := (s.toLarge.power _).lower (Nat.cast_nonneg _) h₁
  refine hrow.trans ?_
  exact mul_le_mul_of_nonneg_right
    (h₃.mul ((s.toLarge.two.mul h₂).relax (by norm_num [fee] : fee+0.430001 ≤ 0.430002))).le
    (by positivity)

end Chunk
end KAM.III.Cells
