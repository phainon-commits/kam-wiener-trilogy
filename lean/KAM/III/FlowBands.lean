import KAM.III.FlowAlgebra
import KAM.I.Energy

/-! Cutting a Wiener series and estimating the discarded part on a spare strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}

variable {S : Set ℤ}

theorem restrict_set (hu : Mem ρ u) (S : Set ℤ) :
    Mem ρ (S.indicator u) ∧ size ρ (S.indicator u) ≤ size ρ u := by
  classical
  have he (k) : mass ρ (S.indicator u) k ≤ 1 * mass ρ u k := by
    rw [one_mul]
    by_cases hk : k ∈ S
    · simp [mass,hk]
    rw [mass,Set.indicator_of_notMem hk,norm_zero,mul_zero]
    exact mass_nonneg ..
  simpa only [one_mul] using hu.bound he

theorem restrict_tail {q : ℝ} (hu : Mem (ρ+R) u) (hq : 0 < q)
    (hs : ∀ k ∈ S, q ≤ weight R k) :
    Mem ρ (S.indicator u) ∧ size ρ (S.indicator u) ≤ q⁻¹ * size (ρ+R) u := by
  classical
  refine hu.bound ?_
  intro k
  by_cases hk : k ∈ S
  · rw [mass,Set.indicator_of_mem hk,mass,weight_split,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_inv_mul,le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (hs k hk) (weight_pos ..).le
  rw [mass,Set.indicator_of_notMem hk,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mass_nonneg ..)

def early (P : ℕ) : Set ℤ := {i | i ≠ 0 ∧ i.natAbs < P}
def late (P : ℕ) : Set ℤ := {i | P ≤ i.natAbs}

theorem split_zero (P : ℕ) (h : u 0 = 0) :
    (early P).indicator u + (late P).indicator u = u := by
  funext i
  by_cases hi : i = 0
  · simp [hi,Set.indicator,h]
  by_cases hp : i.natAbs < P
  · simp [Set.indicator,early,late,hp,hi,not_le.mpr hp]
  simp [Set.indicator,early,late,hp,le_of_not_gt hp]

theorem join_bound {P : ℕ} (h : u 0 = 0) (hv : Mem ρ v)
    (hh : Mem ρ (u-v)) (hl : Mem ρ ((late P).indicator u)) :
    size ρ u ≤ size ρ ((early P).indicator v)+size ρ (u-v)+
        size ρ ((late P).indicator u) := by
  have hc := restrict_set hv (early P)
  have hd := restrict_set hh (early P)
  have he : (early P).indicator v + (early P).indicator (u-v) + (late P).indicator u = u := by
    rw [← Set.indicator_add',add_sub_cancel,split_zero P h]
  have hb := ((hc.1.add hd.1).1.add hl).2
  rw [he] at hb
  exact hb.trans (add_le_add_left ((hc.1.add hd.1).2.trans (add_le_add_right hd.2 _)) _)

theorem backward_mass {k : ℤ} (hk : k ≠ 0) (hw : Irrational ω)
    (he : u-translate (-ω) u = v) :
    mass ρ u k = (chord ω k)⁻¹ * mass ρ v k := by
  have hc := chord_pos hw hk
  have hb : ‖v k‖ = chord ω k * ‖u k‖ := by
    rw [← he,Pi.sub_apply,translate,← one_sub_mul,norm_mul,norm_sub_rev]
    exact congrArg (· * ‖u k‖) (symbol_flip ω k)
  rw [mass,mass,hb,mul_left_comm,inv_mul_cancel_left₀ hc.ne']

theorem source_sub (ω : ℝ) (u ξ ζ : Strip.Seq) :
    current ω u ξ-current ω u ζ - translate (-ω) (current ω u ξ-current ω u ζ) =
      source ω u ξ-source ω u ζ := by
  funext k
  simp only [Pi.sub_apply,source,translate]
  ring

end KAM.III.Flow
