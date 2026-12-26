import KAM.III.RationalBands
import KAM.III.SignedTaylorGrid

noncomputable section
namespace KAM.III
open Finset Polynomial Set

def rationalBandGridCuts (p : ℝ[X]) (B t : ℝ) (boundary : Finset ℝ) : Finset ℝ :=
  rationalBandCuts p B t ∪ boundary

def rationalBandGridFiber (p : ℝ[X]) (B t : ℝ) (boundary : Finset ℝ)
    (grid : ℤ → ℝ) (S : Finset ℤ) (k : ℕ) : Finset ℤ :=
  S.filter (fun i => grid i ∉ rationalBandGridCuts p B t boundary ∧
    cutRank (rationalBandGridCuts p B t boundary) (grid i)=k ∧ |p.eval (grid i)-B| ≤ t)

theorem rationalBandGridFiber_interval {p : ℝ[X]} {B t : ℝ} {boundary : Finset ℝ}
    {grid : ℤ → ℝ} (hg : StrictMono grid) {l r : ℤ} {k : ℕ}
    {i j : ℤ}
    (hi : i ∈ rationalBandGridFiber p B t boundary grid (Finset.Icc l r) k)
    (hj : j ∈ rationalBandGridFiber p B t boundary grid (Finset.Icc l r) k)
    (hij : i ≤ j) :
    (∀ n ∈ Finset.Icc i j,
      n ∈ rationalBandGridFiber p B t boundary grid (Finset.Icc l r) k) ∧
    (∀ x ∈ Set.Icc (grid i) (grid j), |p.eval x-B| ≤ t ∧ x ∉ boundary) := by
  let C := rationalBandGridCuts p B t boundary
  obtain ⟨hiS,hiC,hiK,hiB⟩ := mem_filter.mp hi
  obtain ⟨hjS,hjC,hjK,_⟩ := mem_filter.mp hj
  have hcuts := cutRank_interval (C := C) (hg.monotone hij) (hiK.trans hjK.symm) hjC
  have hBand (x : ℝ) (hx : x ∈ Set.Icc (grid i) (grid j)) : |p.eval x-B| ≤ t :=
    (rationalBand_on_component (fun y hy hy' => hcuts y hy (mem_union_left _ hy'))
      ⟨le_rfl,hg.monotone hij⟩ hx).mp hiB
  refine ⟨?_,fun x hx => ⟨hBand x hx,fun h => hcuts x hx (mem_union_right _ h)⟩⟩
  intro n hn
  have hn₁ := (Finset.mem_Icc.mp hn).1
  have hn₂ := (Finset.mem_Icc.mp hn).2
  have hgn : grid n ∈ Set.Icc (grid i) (grid j) := ⟨hg.monotone hn₁,hg.monotone hn₂⟩
  have hK : cutRank C (grid n)=k := by
    apply le_antisymm
    · exact (cutRank_mono C hgn.2).trans hjK.le
    · exact hiK.ge.trans (cutRank_mono C hgn.1)
  exact mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hiS).1.trans hn₁,hn₂.trans (Finset.mem_Icc.mp hjS).2⟩,
      hcuts _ hgn,hK,hBand _ hgn⟩

theorem rationalBandGridFiber_card_ranks (p : ℝ[X]) (B t : ℝ) (boundary : Finset ℝ)
    (grid : ℤ → ℝ) (S : Finset ℤ) :
    let C := rationalBandGridCuts p B t boundary
    ((S.filter (fun i => grid i ∉ C ∧ |p.eval (grid i)-B| ≤ t)).image
      (fun i => cutRank C (grid i))).card ≤ 2*p.natDegree+boundary.card+1 := by
  classical
  dsimp only
  let C := rationalBandGridCuts p B t boundary
  have hC : C.card ≤ 2*p.natDegree+boundary.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (rationalBandCuts_card p B t) _)
  have H : ((S.filter (fun i => grid i ∉ C ∧ |p.eval (grid i)-B| ≤ t)).image
      (fun i => cutRank C (grid i))) ⊆ range (C.card+1) := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (cutRank_le C (grid i)))
  exact (Finset.card_le_card H).trans (by rw [card_range]; omega)

end KAM.III
