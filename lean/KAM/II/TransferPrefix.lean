import KAM.II.TransferStep
import KAM.II.PacketRange

/-! A single arithmetic majorant for each physical prefix suffices.
The absolute mass differences telescope, even at a partial final band. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

theorem prefix_moment (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj N f = f)
    (T : Strip.Seq →ₗ[ℂ] Strip.Seq) (d : ℕ)
    (hT : ∀ {j : ℕ} {v : Strip.Seq}, 0 < j → Mem ((1/64:ℝ)/j) v →
      Mem (thin j) (T v) ∧ size (thin j) (T v) ≤ (256*(j:ℝ))^d * size ((1/64:ℝ)/j) v)
    (hb : ∀ j : ℕ, 0 < j → j ≤ N → ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M (r-s+r) ∧
      M^2 * (j:ℝ)^((d:ℝ)-r) ≤ B) :
    Mem (thin L) (T (axis ω r s f)) ∧
      size (thin L) (T (axis ω r s f)) ≤ 256^d * bandCost r s * B * ‖f‖ := by
  have hp₀ : proj 0 f = 0 := by
    apply Subtype.ext
    apply lp.ext
    funext i
    rw [Wiener.proj_apply]
    split
    · rename_i hi
      rw [show i = 0 by omega,f.property.1]
      rfl
    · rfl
  have hc : 0 ≤ bandCost r s := by unfold bandCost; positivity
  have hall (j : ℕ) (hj : j ≤ N) :
      Mem (thin L) (T (axis ω r s (proj j f))) ∧
      size (thin L) (T (axis ω r s (proj j f))) ≤ 256^d * bandCost r s * B * ‖proj j f‖ := by
    induction j with
    | zero =>
      rw [hp₀,axis,Shell.actual_zero a.irr,map_zero,map_zero,norm_zero,mul_zero,size_zero]
      exact ⟨mem_zero _,le_rfl⟩
    | succ j ih =>
      obtain ⟨hi,hi'⟩ := ih (by omega)
      obtain ⟨M,hM,hm,hm'⟩ := hb (j+1) (Nat.succ_pos _) hj
      obtain ⟨z,hz,he⟩ := increment_formula j f
      have hn : 0 ≤ ‖proj (j+1) f‖ - ‖proj j f‖ := by
        have hh := Wiener.proj_norm j (proj (j+1) f)
        rw [Fit.nested (Nat.le_succ _)] at hh
        exact sub_nonneg.mpr hh
      have hy : ‖proj j f‖ + |‖proj (j+1) f‖ - ‖proj j f‖| ≤ Shell.small τ C r := by
        rw [abs_of_nonneg hn,add_sub_cancel]
        exact (Wiener.proj_norm _ _).trans hf
      have hs := segment hM hm a h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hy
      dsimp only at hs
      rw [← he,abs_of_nonneg hn] at hs
      obtain ⟨hu,hu'⟩ := hT (Nat.succ_pos _) hs.1
      have hl : thin L ≤ thin (j+1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hj.trans hL.le)
      obtain ⟨hv,hv'⟩ := hu.restrict hl
      have hd := hv'.trans (hu'.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      have hx := hv.add hi
      rw [map_sub,sub_add_cancel] at hx
      rw [map_sub] at hd
      have h₀ : (0:ℝ) < ↑(j+1:ℕ) := by positivity
      refine ⟨hx.1,(hx.2.trans (add_le_add hd hi')).trans ?_⟩
      rw [sub_eq_add_neg,Real.rpow_add h₀,Real.rpow_natCast] at hm'
      have ht := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 256^d * bandCost r s *
        (‖proj (j+1) f‖ - ‖proj j f‖) by positivity)
      rw [mul_pow]
      linarith only [ht]
  simpa only [hp] using hall N le_rfl

end Transfer
end KAM.II
