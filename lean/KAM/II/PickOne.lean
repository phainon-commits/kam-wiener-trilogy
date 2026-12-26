import KAM.II.EnvelopeProjection
import KAM.II.RealPrefix

/-! The exact relation between a one-element support and a
nonnegative multiple of one of the unit cosines. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)
open scoped ComplexConjugate

variable {q N : ℕ} {t : ℝ} {g : X}

theorem OneMode.silent (h : OneMode q g) (i : ℤ) (hi : i.natAbs ≠ q) : g.val i = 0 := by
  have hz : g.val i.natAbs = 0 := by
    by_cases h₀ : i = 0
    · simpa [h₀] using g.property.1
    exact by_contra fun h' => hi (h i.natAbs (Int.natAbs_pos.mpr h₀) h')
  rw [Int.natCast_natAbs] at hz
  rcases le_total 0 i with h₁|h₁
  · rwa [abs_of_nonneg h₁] at hz
  rw [abs_of_nonpos h₁,g.property.2] at hz
  simpa using hz

theorem OneMode.pair (h : OneMode q g) (hq : 0 < q) :
    ∃ z : ℂ, ∃ hz : ‖z‖ = 1, g = ‖g‖ • cosine q z hz := by
  cases q with
  | zero => omega
  | succ j =>
    have ha : proj (j+1) g = g := by
      apply Subtype.ext
      apply lp.ext
      funext i
      rw [Wiener.proj_apply]
      split
      · rfl
      exact (h.silent i (by omega)).symm
    have hb : proj j g = 0 := by
      apply Subtype.ext
      apply lp.ext
      funext i
      change (proj j g).val i = 0
      rw [Wiener.proj_apply]
      split
      · exact h.silent i (by omega)
      rfl
    obtain ⟨z,hz,he⟩ := increment_formula j g
    rw [ha,hb,norm_zero,sub_zero,zero_add] at he
    exact ⟨z,hz,he⟩

theorem Sparse.one_cases (hs : Sparse 1 g) (hp : proj N g = g) :
    g = 0 ∨ ∃ q, 0 < q ∧ q ≤ N ∧ OneMode q g := by
  obtain ⟨S,hS,hg⟩ := hs
  by_cases he : ∃ q : ℕ, 0 < q ∧ g.val q ≠ 0
  · obtain ⟨q,hq,hne⟩ := he
    have hn : q ≤ N := by
      by_contra hh
      apply hne
      exact (congrArg (fun x : X => x.val q) hp.symm).trans
        (by rw [Wiener.proj_apply,Int.natAbs_natCast,if_neg hh])
    exact Or.inr ⟨q,hq,hn,fun j hj hj' =>
      Finset.card_le_one.mp hS j (hg j hj hj') q (hg q hq hne)⟩
  left
  have hz : OneMode 1 g := fun j hj hj' => False.elim (he ⟨j,hj,hj'⟩)
  have hz' : OneMode 2 g := fun j hj hj' => False.elim (he ⟨j,hj,hj'⟩)
  apply Subtype.ext
  apply lp.ext
  funext i
  change g.val i = 0
  by_cases h₁ : i.natAbs = 1
  · exact hz'.silent i (by omega)
  exact hz.silent i h₁

def halfInput (t : ℝ) (q : ℕ) : X := (t/2) • cosine q 1 norm_one

theorem half_norm (ht : 0 < t) (hq : 0 < q) : ‖halfInput t q‖ = t/2 := by
  rw [halfInput,norm_smul,cosine_norm hq,mul_one,Real.norm_of_nonneg (by positivity)]

theorem half_mode (t : ℝ) (hq : 0 < q) : OneMode q (halfInput t q) := by
  intro j hj hn
  by_contra hh
  apply hn
  change (t/2 : ℝ) • (cosine q 1 norm_one).val j = 0
  rw [cosine_apply hq,if_neg (by omega),if_neg (by omega),smul_zero]

theorem half_proj (t : ℝ) (hq : 0 < q) (hn : q ≤ N) :
    proj N (halfInput t q) = halfInput t q := by
  have he : proj q (halfInput t q) = halfInput t q := by
    rw [halfInput,map_smul,cosine_proj hq]
  exact (congrArg (proj N) he.symm).trans ((proj_embed hn _).trans he)

end KAM.II
