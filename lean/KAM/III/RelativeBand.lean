import KAM.III.Relative
import KAM.III.HighBand
import KAM.II.LiftPrefix

/-! Pull back each true prefix through one fixed slow lift. -/
noncomputable section
namespace KAM.III.Relative
open KAM.I KAM.I.Strip KAM.II KAM.III.High KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {K N : ℕ}

theorem spare {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (hs : 2 * costD 0 * t ≤ 1/512)
    (hK : 0 < K) (hk : (K:ℝ) ≤ H p) :
    2 * (costD 0 * p^2 * High.gamma p t) ≤ width K := by
  have hp' := zero_lt_one.trans_le hp
  have hD := costD_pos 0
  have hH : 0 < H p := Real.rpow_pos_of_pos hp' _
  have he : p^2 * (H p)^(-r) * H p ≤ 1 := by
    unfold H
    rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp',← Real.rpow_add hp']
    exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [r])
  unfold width High.gamma
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (costD 0 * p^2 * (t*(H p)^(-r))) * H p :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2 * costD 0 * t * (p^2 * (H p)^(-r) * H p) := by ring
    _ ≤ 1/512 := (mul_le_of_le_one_right (by positivity) he).trans hs

def prefixLift (ω : ℝ) (f : X) (n : ℕ) := axis ω r 0 (proj n f)

theorem prefix_solution (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hn : 0 < N) :
    Newton.Solution ω ((1/32:ℝ)/N) (Jet.unpack r (proj N f)) (prefixLift ω f N) :=
  (finite_prefix reg hw le_rfl hn ((Wiener.proj_norm N f).trans hf) (Wiener.proj_idem N f)).1

theorem width_pos (hn : 0 < N) : 0 < width N := by unfold width; positivity

theorem width_anti (hk : 0 < K) (hkn : K ≤ N) : width N ≤ width K :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hkn)

theorem width_spare (hk : 0 < K) (hkn : K ≤ N) :
    width N + width K ≤ (1/32:ℝ)/K := by
  refine le_trans (add_le_add_left (width_anti hk hkn) _) ?_
  unfold width
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem prefix_real (ω : ℝ) (f : X) (n : ℕ) : RealSeq (prefixLift ω f n) :=
  (Jet.unpack_real _ _).2

structure Good (ω : ℝ) (f : X) (K N : ℕ) (ξ : Strip.Seq) : Prop where
  mem : Mem (width N) ξ
  bound : size (width N) ξ ≤ width K
  real : RealSeq ξ
  eqn : IsChart (prefixLift ω f K) (prefixLift ω f N) ξ

theorem good_prefix (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2 * costD 0 * ‖f‖ ≤ 1/512)
    (hK : K = ⌊H (h.P j)⌋₊) (hKN : K ≤ N) (hN : (N:ℝ) ≤ M (h.P j)) :
    ∃ ξ, Good ω f K N ξ ∧ size (width N) ξ ≤
      2 * (costD 0 * (h.P j:ℝ)^2 * High.gamma (h.P j) ‖f‖) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have h₀ := zero_lt_one.trans_le hp
  have hk : 0 < K := hK.symm ▸ (natural_split hp).1
  have hn := hk.trans_le hKN
  have hl : H p ≤ (K:ℝ)+1 := by rw [hK]; exact (Nat.lt_floor_add_one _).le
  have hu : (K:ℝ) ≤ H p := by rw [hK]; exact Nat.floor_le (Real.rpow_nonneg h₀.le _)
  have he := (high_moment h reg j hf hl hKN hN (by decide : (0:ℕ) ≤ 5)).2
  rw [pow_zero,mul_one] at he
  have hb : 2*size (width N) (prefixLift ω f N - prefixLift ω f K) ≤
      2 * (costD 0 * p^2 * High.gamma p ‖f‖) := mul_le_mul_of_nonneg_left he (by norm_num)
  have hs₀ := prefix_solution reg hw hf hk
  have hx := prefix_solution reg hw hf hn
  have hw₁ := width_spare hk hKN
  have hw₂ : width N ≤ (1/32:ℝ)/N := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hd,hd'⟩ := hs₀.deriv.restrict hw₁
  obtain ⟨ξ,hξ,hξ',hr,ht⟩ := chart (width_pos hn).le (hs₀.mem.restrict hw₁).1 hd
    (hd'.trans (hs₀.small.trans (by norm_num))) (hx.mem.restrict hw₂).1
    (hb.trans (spare hp (norm_nonneg _) hs hk hu)) (prefix_real ω f K) (prefix_real ω f N)
  exact ⟨ξ,⟨hξ,(hξ'.trans hb).trans (spare hp (norm_nonneg _) hs hk hu),hr,ht⟩,hξ'.trans hb⟩

end KAM.III.Relative
