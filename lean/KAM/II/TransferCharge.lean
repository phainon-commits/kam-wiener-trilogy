import KAM.II.TransferDiagonal

/-! Output charge for the complex unit wave before input normalization. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def charge (r s : ℝ) (L : ℕ) (x : Strip.Seq) :=
  (L:ℝ)^(-r) * Wiener.size (Wiener.weight s) x

theorem charge_nn (r s : ℝ) (L : ℕ) (x : Strip.Seq) : 0 ≤ charge r s L x :=
  mul_nonneg (by positivity) (tsum_nonneg (fun _ => mul_nonneg
    (Wiener.weight_pos _ _).le (norm_nonneg _)))

theorem gain_scale (r s : ℝ) (P Q : ℕ) (hl : 0 < L) :
    gain (r-s) P Q L = (L:ℝ)^(-r) * (L:ℝ)^s * (centralScale P Q L)^2 := by
  have hp : 0 < (L:ℝ) := by positivity
  rw [gain,centralScale,Real.rpow_sub hp,Real.rpow_two,neg_sub,
    show s-r = -r + s by ring,Real.rpow_add hp]
  ring

def outputFactor (s : ℝ) := Shell.conversion s * (64:ℝ)^s

theorem outputFactor_pos {s : ℝ} (hs : 0 ≤ s) : 0 < outputFactor s :=
  mul_pos (Shell.conversion_pos hs) (by positivity)

theorem charge_bound (r : ℝ) {s E : ℝ} (hs : 0 ≤ s) (hl : 0 < L)
    (hx : Mem (tiny L) B) (hn : B 0 = 0)
    (hb : size (tiny L) B ≤ E * (centralScale P Q L)^2) :
    Wiener.Mem (Wiener.weight s) B ∧
      charge r s L B ≤ outputFactor s * E * gain (r-s) P Q L := by
  rw [show tiny L = Shell.radius (64*L) by unfold tiny Shell.radius; ring] at hx hb
  obtain ⟨hm,hw⟩ := Shell.poly_weight hs (by positivity) hx hn
  have hc := Shell.conversion_pos hs
  refine ⟨hm, (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (by positivity : 0 ≤ (L:ℝ)^(-r))).trans_eq ?_⟩
  rw [outputFactor,gain_scale _ _ _ _ hl,Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem charge_sum {r s : ℝ} {x y z : Strip.Seq} (L : ℕ)
    (hx : Wiener.Mem (Wiener.weight s) x) (hy : Wiener.Mem (Wiener.weight s) y)
    (he : ∀ i, ‖z i‖ ≤ ‖x i‖ + ‖y i‖) :
    Wiener.Mem (Wiener.weight s) z ∧ charge r s L z ≤ charge r s L x + charge r s L y := by
  have h₁ : Summable (fun k => Wiener.weight s k * ‖x k‖) := hx
  have h₂ : Summable (fun k => Wiener.weight s k * ‖y k‖) := hy
  have hb (i) : Wiener.weight s i * ‖z i‖ ≤
      Wiener.weight s i * ‖x i‖ + Wiener.weight s i * ‖y i‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (he i) (Wiener.weight_pos _ _).le
  have hs := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos s i).le (norm_nonneg _)) hb (h₁.add h₂)
  refine ⟨hs,?_⟩
  unfold charge Wiener.size
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((hs.tsum_le_tsum hb (h₁.add h₂)).trans_eq (h₁.tsum_add h₂)) (by positivity)
end KAM.II.Transfer
