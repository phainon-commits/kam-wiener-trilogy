import KAM.III.RelativeIncrement

/-! Up to five scaled derivatives of the relative increment, uniformly
down to arbitrarily small mass. -/
noncomputable section
namespace KAM.III.Relative
open KAM.I KAM.I.Strip KAM.II KAM.III.High KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {K N L d : ℕ} {ξ ζ : Strip.Seq}

def relCost (d : ℕ) : ℝ := 4096^d * 2 * costD 0
theorem relCost_pos (d : ℕ) : 0 < relCost d := by
  unfold relCost
  have ht := costD_pos 0
  positivity

theorem Good.change_jet (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : K = ⌊H (h.P j)⌋₊) (hKN : K ≤ N)
    (hn : ((N+1:ℕ):ℝ) ≤ M (h.P j)) (hL : N+1 ≤ L) (hd : d ≤ 5)
    (hx : Good ω f K (N+1) ξ) (hy : Good ω f K N ζ) :
    Mem (narrow L) (jet d (ξ-ζ)) ∧
    size (narrow L) (jet d (ξ-ζ)) ≤
      relCost d * (h.P j:ℝ)^2 * (H (h.P j))^((d:ℝ)-r) * (‖proj (N+1) f‖ - ‖proj N f‖) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have h₀ := zero_lt_one.trans_le hp
  have hH : 0 < H p := Real.rpow_pos_of_pos h₀ _
  have hk : 0 < K := by rw [hK]; exact (natural_split hp).1
  obtain ⟨hv,hv'⟩ := hx.change h reg j hf hk hKN hn hy
  obtain ⟨hj,hj'⟩ := jet_on_width (Nat.succ_pos _) hv (show d ≤ 7 by omega)
  have hℓ : narrow L ≤ narrow (N+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hL)
  obtain ⟨hl,hl'⟩ := hj.restrict hℓ
  refine ⟨hl,(hl'.trans (hj'.trans (mul_le_mul_of_nonneg_left hv' (by positivity)))).trans ?_⟩
  have hnn : 0 ≤ ‖proj (N+1) f‖ - ‖proj N f‖ := by
    have hm := Wiener.proj_norm N (proj (N+1) f)
    rw [Fit.nested (Nat.le_succ _)] at hm
    exact sub_nonneg.mpr hm
  have hh : H p ≤ ((N+1:ℕ):ℝ) := by
    refine (Nat.lt_floor_add_one (H p)).le.trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr (hK ▸ hKN)) _
  have hd' : (d:ℝ) ≤ 5 := by exact_mod_cast hd
  have hem := Real.rpow_le_rpow_of_nonpos hH hh (show (d:ℝ)-r ≤ 0 by unfold r; linarith)
  have hpos : (0:ℝ) < (N+1:ℕ) := by positivity
  have ht := mul_le_mul_of_nonneg_left hem
    (show 0 ≤ relCost d * p^2 * (‖proj (N+1) f‖ - ‖proj N f‖) from
      mul_nonneg (mul_nonneg (relCost_pos _).le (sq_nonneg _)) hnn)
  rw [sub_eq_add_neg (d:ℝ) r,Real.rpow_add hpos,Real.rpow_natCast] at ht
  rw [mul_pow]
  unfold relCost p at ht
  unfold relCost
  rw [sub_eq_add_neg (d:ℝ) r]
  linarith only [ht]

theorem Good.jets (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2 * costD 0 * ‖f‖ ≤ 1/512)
    (hK : K = ⌊H (h.P j)⌋₊) (hKN : K ≤ L) (hL : (L:ℝ) ≤ M (h.P j))
    (hd : d ≤ 5) (hx : Good ω f K L ξ) :
    Mem (narrow L) (jet d ξ) ∧ size (narrow L) (jet d ξ) ≤
      relCost d * (h.P j:ℝ)^2 * H (h.P j)^d * High.gamma (h.P j) ‖f‖ := by
  let p : ℝ := h.P j
  let B := relCost d * p^2 * (H p)^((d:ℝ)-r)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hH : 0 < H p := Real.rpow_pos_of_pos hp' _
  have hk : 0 < K := by rw [hK]; exact (natural_split hp).1
  have hall (n : ℕ) (hn : K ≤ n) (hn' : n ≤ L) (v : Strip.Seq) (hv : Good ω f K n v) :
      Mem (narrow L) (jet d v) ∧
      size (narrow L) (jet d v) ≤ B * (‖proj n f‖ - ‖proj K f‖) := by
    induction n, hn using Nat.le_induction generalizing v with
    | base =>
      rw [hv.base_eq reg hw hf hk,map_zero,size_zero,sub_self,mul_zero]
      exact ⟨mem_zero _,le_rfl⟩
    | succ n hn ih =>
      have hm := (Nat.cast_le.mpr hn').trans hL
      obtain ⟨w,hw',_⟩ := good_prefix h reg j hf hs hK hn
        ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm)
      obtain ⟨h₁,h₁'⟩ := ih (by omega) w hw'
      obtain ⟨h₂,h₂'⟩ := hv.change_jet h reg j hf hK hn hm hn' hd hw'
      have hh := h₂.add h₁
      rw [← map_add,sub_add_cancel] at hh
      exact ⟨hh.1,(hh.2.trans (add_le_add h₂' h₁')).trans_eq (by unfold B p; ring)⟩
  obtain ⟨hv,hv'⟩ := hall L hKN le_rfl ξ hx
  have hn : ‖proj L f‖-‖proj K f‖ ≤ ‖f‖ :=
    (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  have hb : 0 ≤ B := by unfold B; have := relCost_pos d; positivity
  refine ⟨hv,hv'.trans ((mul_le_mul_of_nonneg_left hn hb).trans_eq ?_)⟩
  unfold B High.gamma
  rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_natCast]
  unfold p
  ring

end KAM.III.Relative
