import KAM.I.CoeffInduction
import KAM.I.CoeffSquarefree

open scoped BigOperators
namespace KAM.I.Coeff

section
variable {ι : Type*} [DecidableEq ι]

/-- Label sets on one expanded monomial. A nonempty block comes from one
coefficient of u or u′. A constant has no blocks. -/
structure LabelPartition (S : Finset ι) where
  blocks : Finset (Finset ι)
  disjoint : (blocks : Set (Finset ι)).PairwiseDisjoint id
  cover : blocks.biUnion id = S
  nonempty_block : ∀ B ∈ blocks, B.Nonempty

def LabelPartition.empty : LabelPartition (∅ : Finset ι) where
  blocks := ∅
  disjoint := by simp [Set.PairwiseDisjoint]
  cover := by simp
  nonempty_block := by simp

def LabelPartition.atom (S : Finset ι) (hS : S.Nonempty) : LabelPartition S where
  blocks := {S}
  disjoint := by simp
  cover := by simp
  nonempty_block := by simpa using hS

theorem LabelPartition.block_subset {S : Finset ι} (P : LabelPartition S)
    {B : Finset ι} (hb : B ∈ P.blocks) : B ⊆ S := by
  intro x hx
  rw [← P.cover]
  exact Finset.mem_biUnion.mpr ⟨B,hb,hx⟩

/-- Multiplication concatenates the proper label blocks, since the two
label sets used by a square-free product are disjoint. -/
def LabelPartition.merge {S T : Finset ι} (hs : Disjoint S T)
    (P : LabelPartition S) (Q : LabelPartition T) : LabelPartition (S ∪ T) where
  blocks := P.blocks ∪ Q.blocks
  disjoint := by
    intro B hB C hC hne
    change B ∈ P.blocks ∪ Q.blocks at hB
    change C ∈ P.blocks ∪ Q.blocks at hC
    rcases Finset.mem_union.mp hB with hb | hb <;> rcases Finset.mem_union.mp hC with hc | hc
    · exact P.disjoint hb hc hne
    · exact hs.mono (P.block_subset hb) (Q.block_subset hc)
    · exact hs.symm.mono (Q.block_subset hb) (P.block_subset hc)
    · exact Q.disjoint hb hc hne
  cover := by
    rw [Finset.union_biUnion, P.cover, Q.cover]
  nonempty_block := by
    intro B hb
    rcases Finset.mem_union.mp hb with hp | hq
    · exact P.nonempty_block B hp
    · exact Q.nonempty_block B hq

/-- A split enumerated by square-free multiplication carries a valid label
partition. No partition or disjointness hypothesis remains at the product. -/
def LabelPartition.squarefreeMerge {S T : Finset ι} (hT : T ⊆ S)
    (P : LabelPartition T) (Q : LabelPartition (S \ T)) : LabelPartition S := by
  have hU : T ∪ (S \ T) = S := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hT]
  rw [← hU]
  have hd : Disjoint T (S \ T) := Finset.disjoint_left.mpr fun _ ht hx =>
    (Finset.mem_sdiff.mp hx).2 ht
  exact LabelPartition.merge hd P Q

/-- Composition and reciprocal terms on the background produce exactly the
unmarked blocks needed by the kernel induction theorem. -/
def LabelPartition.toMarked {S : Finset ι} {i : ι}
    (P : LabelPartition (S.erase i)) : MarkedPartition S i where
  blocks := P.blocks
  disjoint := P.disjoint
  cover := P.cover

end
end KAM.I.Coeff
