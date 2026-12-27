import KAM.Supplement.BandExponent
import KAM.Supplement.BandLinear
import KAM.II.ColumnFinite

/-! The physical force above the analytic-shell cutoff. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)

theorem band_force_tail_cost {P S N : ℕ} (hP : 0 < P) (hS : 0 < S) (hNS : N ≤ S)
    (G : X) (hG : ‖G‖ ≤ rad P) :
    let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
    let R := proj N G-proj H (proj N G)
    let F := Jet.unpack r R
    proj S R = R ∧ size (2/S) F ≤ (2*Real.exp (4*Real.pi))*bandScale P := by
  let p : ℝ := P
  let H := ⌊p^(0.98:ℝ)⌋₊
  let g := proj N G
  let R := g-proj H g
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have hpg : proj S g = g := proj_embed hNS G
  have hProj : proj S R = R := by
    dsimp [R]
    rw [map_sub,hpg]
    have hh : proj S (proj H g)=proj H (proj S g) := by
      apply Subtype.ext
      apply lp.ext
      funext i
      simp only [Wiener.proj_apply]
      split_ifs <;> rfl
    rw [hh,hpg]
  refine ⟨hProj,?_⟩
  have hWeight (i : ℤ) (hi : Jet.unpack r R i ≠ 0) : 1 ≤ p^(-0.98*r)*Wiener.weight r i := by
    have hiH : H < i.natAbs := by
      by_contra! hh
      apply hi
      change Jet.unpack r (g-proj H g) i=0
      rw [map_sub,Pi.sub_apply]
      change Wiener.coeff (Wiener.weight r) g i - Wiener.coeff (Wiener.weight r) (proj H g) i = _
      rw [Wiener.coeff_proj H g r i,if_pos hh,sub_self]
    have hiD : p^(0.98:ℝ) ≤ |(i:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      refine (Nat.lt_floor_add_one _).le.trans ?_
      change (H:ℝ)+1 ≤ _
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hiH)
    have hh := Real.rpow_le_rpow (by positivity) (hiD.trans (le_max_right 1 _)) (by norm_num [r] : r ≥ 0)
    rw [← Real.rpow_mul hp.le] at hh
    have hw := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le (-0.98*r))
    change p^(-0.98*r)*p^(0.98*r) ≤ p^(-0.98*r)*Wiener.weight r i at hw
    rwa [← Real.rpow_add hp,show -(0.98:ℝ)*r + 0.98*r = 0 by ring,Real.rpow_zero] at hw
  have h := finite_source (D := p^(-0.98*r)) hS hProj hWeight
  have hg : ‖g‖ ≤ rad P := (Wiener.proj_norm N G).trans hG
  have hg' := (Wiener.proj_norm H g).trans hg
  have hR : ‖R‖ ≤ 2*rad P := (norm_sub_le _ _).trans (by linarith only [hg,hg'])
  refine h.trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq ?_)
  change Real.exp (4*Real.pi)*p^(-0.98*r)*(2*p^(-0.004:ℝ)) = _
  unfold bandScale
  ring

end KAM.Supplement
