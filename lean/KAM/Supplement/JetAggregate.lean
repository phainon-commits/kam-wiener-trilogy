import KAM.Supplement.JetScaledEdge
import KAM.Supplement.JetRecurrence

/-! Sum the estimates up to each true prefix, retaining its own strip. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetFamily (ω : ℝ) (G : X) (m : Seq) (ref : X → Seq) (n : ℕ) (a : ℝ) : Seq :=
  Coeff.diagonal m (axis ω r 0 (jetPrefix G n a)) - ref (jetPrefix G n a)

def jetGood (N : ℕ) (u : ℕ → ℝ → Seq) (c B : ℝ) : Prop :=
  ∀ n a, n < N → a ∈ Set.Icc (0:ℝ) 1 →
    Mem (c/((n+1:ℕ):ℝ)) (u n a) ∧ size (c/((n+1:ℕ):ℝ)) (u n a) ≤ B

theorem jetGood_mono {N : ℕ} {u : ℕ → ℝ → Seq} {c B B' : ℝ}
    (h : B ≤ B') (hu : jetGood N u c B) : jetGood N u c B' := by
  intro n a hn ha
  exact ⟨(hu n a hn ha).1,(hu n a hn ha).2.trans h⟩

theorem jet_aggregate {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    {N : ℕ} (m : Seq) (ref : X → Seq) {c : ℝ} (hc : 0 ≤ c) {b : ℕ → ℝ}
    (hb : ∀ n < N, 0 ≤ b n) (hRef0 : ref 0 = 0)
    (hRef : ∀ (n : ℕ) (a : ℝ), ref (jetPrefix G n a) - ref (proj n G) =
      (a:ℂ) • ref (jetStep G n))
    (hcol : ∀ n < N, ∀ a ∈ Set.Icc (0:ℝ) 1,
      let Y := Coeff.diagonal m (Jet.unpack 0
        (column ω r 0 (jetPrefix G n a) (jetStep G n))) - ref (jetStep G n)
      Mem (c/((n+1:ℕ):ℝ)) Y ∧ size (c/((n+1:ℕ):ℝ)) Y ≤ b n) :
    jetGood N (jetFamily ω G m ref) c (∑ n ∈ Finset.range N, b n) := by
  let U := jetFamily ω G m ref
  have h0 : U 0 0 = 0 := by
    change jetFamily ω G m ref 0 0 = 0
    rw [jetFamily,jetPrefix_zero,jet_proj_zero,jet_axis_zero hw r,map_zero,hRef0,sub_zero]
  have hj (n : ℕ) : U (n+1) 0 = U n 1 := by simp [U,jetFamily]
  have hs (n : ℕ) (a : ℝ) (hn : n < N) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      Mem (c/((n+1:ℕ):ℝ)) (U n a-U n 0) ∧ size (c/((n+1:ℕ):ℝ)) (U n a-U n 0) ≤ b n := by
    have h := jet_diagonal_increment reg hw hG n m (ref (jetStep G n)) ha (hcol n hn)
    have he : U n a-U n 0 = Coeff.diagonal m (axis ω r 0 (jetPrefix G n a) -
        axis ω r 0 (proj n G)) - (a:ℂ) • ref (jetStep G n) := by
      unfold U jetFamily
      rw [jetPrefix_zero,map_sub,← hRef]
      abel
    rw [he]
    exact ⟨h.1,h.2.trans (mul_le_of_le_one_right (hb n hn) ha.2)⟩
  intro n a hn ha
  have h := jet_prefix_telescoping hc h0 hj hs n a hn ha
  refine ⟨h.1,h.2.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    (fun i hi _ => hb i (Finset.mem_range.mp hi))

theorem jet_linear_ref_zero (p : Seq) :
    Coeff.diagonal p (Jet.unpack r (0:X)) = 0 := by rw [map_zero,map_zero]

theorem jet_linear_ref_path (G : X) (p : Seq) (n : ℕ) (a : ℝ) :
    Coeff.diagonal p (Jet.unpack r (jetPrefix G n a)) -
      Coeff.diagonal p (Jet.unpack r (proj n G)) =
        (a:ℂ) • Coeff.diagonal p (Jet.unpack r (jetStep G n)) := by
  rw [jetPrefix,map_add,map_smul,map_add,add_sub_cancel_left]
  funext i
  simp only [Coeff.diagonal_apply,Pi.smul_apply]
  change p i*((a:ℂ)*Jet.unpack r (jetStep G n) i) = (a:ℂ)*(p i*Jet.unpack r (jetStep G n) i)
  ring

end KAM.Supplement
